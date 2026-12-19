{-

`declareRecordIsoΣ` and `defineRecordIsoΣ`, built on `Cubical.Reflection.Term`.

Upstream's `declareRecordIsoΣ` declares the Σ-type with a metavariable for
every component and leaves the clauses to solve them.  That fails on a field
of implicit function type (agda/cubical#995), since checking `r .f` against
the metavariable inserts the hidden argument first; it makes checking the
generated definition grow much faster than the number of fields; and it
reports a mistaken `ΣFormat` as a coverage or unification failure that never
names the format.

Here the Σ-type is computed.  The record's constructor already has the
dependent telescope of the fields as its type, with later fields referring to
earlier ones by de Bruijn index, so the right-nested Σ-type is that telescope
folded, and any other `ΣFormat` is a substitution of projections out of the
Σ-binders for those indices.  The format is checked against the field list by
name before anything is generated.

Two more differences from upstream.  The record's parameters keep their
modality as hidden arguments of the isomorphism, so an irrelevant parameter
can still be inferred from the record type; and the generated clauses apply
each projection to a metavariable per parameter, so an instance parameter is
inferred rather than searched for.

`--erasure` is not supported: reflection then presents a constructor's
parameters as erased binders, and a field's type cannot be elaborated under
them.

`defineRecordIsoΣ`, originally the workaround for #995 by @cmcmA20, fills in
a definition whose type the user has written, so the Σ-type may be a named
alias, or in any definitionally equal form such as `A × B`.

The module re-exports upstream's `ΣFormat` and everything else except the
two entry points it replaces.

-}
module Cubical.Reflection.RecordEquiv.More where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool.Base
open import Cubical.Data.List.Base as List
open import Cubical.Data.List.More
open import Cubical.Data.Maybe.Base as Maybe
open import Cubical.Data.Nat.Base
open import Cubical.Data.Sigma.Base
open import Cubical.Data.Unit.Base

import Agda.Builtin.Reflection as R
open import Agda.Builtin.String using (String)
open import Cubical.Reflection.Base
open import Cubical.Reflection.Term

open import Cubical.Reflection.RecordEquiv public
  hiding (declareRecordIsoΣ; declareRecordIsoΣ')

private
  -- A record as the macro sees it: its parameters, the names of its
  -- projections, and its fields as the binders of its constructor's
  -- telescope, each in the context of the parameters and the fields before
  -- it.
  record RecordView : Type where
    constructor record-view
    field
      parameters : List Binder
      projections : List R.Name
      fields : List Binder

  open RecordView

  -- An irrelevant field cannot be stored in a Σ.
  checkFields : R.Name → RecordView → R.TC Unit
  checkFields record-name view
    with any (λ b → isIrrelevant (binderInfo b)) (view .fields)
  ... | true = R.typeError
    (R.strErr "Irrelevant fields are not supported, in "
      ∷ R.nameErr record-name ∷ [])
  ... | false = R.returnTC tt

  -- The constructor's type begins with the parameters, as hidden binders;
  -- those are entered but not recorded.
  recordView : R.Name → R.TC RecordView
  recordView record-name = R.getDefinition record-name >>= λ where
    (R.record-type c fs) →
      R.getType record-name >>= telescopeView >>= λ where
      (parameters , _) →
        R.getType c >>= telescopeView >>= λ where
        (binders , _) →
          let view = record-view parameters
                (List.map (λ { (R.arg _ f) → f }) fs)
                (dropBinders (List.length parameters) binders)
          in checkFields record-name view >> R.returnTC view
    _ → R.typeError
      (R.strErr "Not a record type name: " ∷ R.nameErr record-name ∷ [])

  defaultFormat : RecordView → ΣFormat
  defaultFormat view = List→ΣFormat (view .projections)

  --------------------------------------------------------------------------
  -- The format
  --------------------------------------------------------------------------

  leaves : ΣFormat → List R.Name
  leaves unit = []
  leaves (leaf f) = f ∷ []
  leaves (σ₁ , σ₂) = leaves σ₁ ++ leaves σ₂

  -- Each leaf with its path of projections out of the Σ-type, outermost
  -- projection first, and each `unit` with its path.
  Paths : Type
  Paths = List (Maybe R.Name × List R.Name)

  paths : List R.Name → ΣFormat → Paths
  paths prefix unit = (nothing , prefix) ∷ []
  paths prefix (leaf f) = (just f , prefix) ∷ []
  paths prefix (σ₁ , σ₂) =
    paths (quote fst ∷ prefix) σ₁ ++ paths (quote snd ∷ prefix) σ₂

  -- `πₙ (… (π₁ t))` for the path `πₙ ∷ … ∷ π₁ ∷ []`.
  projectionsTerm : List R.Name → R.Term → R.Term
  projectionsTerm [] t = t
  projectionsTerm (π ∷ πs) t = R.def π (varg (projectionsTerm πs t) ∷ [])

  -- `.π₁ … .πₙ`, the same path as copatterns.
  projectionsPatterns : List R.Name → List (R.Arg R.Pattern)
  projectionsPatterns path = List.map (λ π → varg (R.proj π)) (List.rev path)

  positionOf : R.Name → List R.Name → Maybe ℕ
  positionOf f [] = nothing
  positionOf f (g ∷ gs) =
    if R.primQNameEquality f g then just zero
    else Maybe.map-Maybe suc (positionOf f gs)

  -- A field's position and binder, once `checkFormat` has established that
  -- the name is a field.
  fieldOf : RecordView → R.Name → Maybe (ℕ × Binder)
  fieldOf view f =
    Maybe.rec nothing
      (λ i → Maybe.map-Maybe (i ,_) (lookupMaybe i (view .fields)))
      (positionOf f (view .projections))

  -- Every leaf is a field, no field is a leaf twice, and every field is a
  -- leaf.
  checkFormat : R.Name → RecordView → ΣFormat → R.TC Unit
  checkFormat record-name view σ =
    traverseTC checkLeaf (leaves σ) >>
    traverseTC checkField (view .projections) >>
    R.returnTC tt
    where
    checkLeaf : R.Name → R.TC Unit
    checkLeaf f with positionOf f (view .projections)
    ... | nothing = R.typeError
      (R.strErr "The ΣFormat mentions " ∷ R.nameErr f
        ∷ R.strErr ", which is not a field of " ∷ R.nameErr record-name
        ∷ [])
    ... | just _ with count (R.primQNameEquality f) (leaves σ)
    ... | suc (suc _) = R.typeError
      (R.strErr "The ΣFormat mentions the field " ∷ R.nameErr f
        ∷ R.strErr " more than once" ∷ [])
    ... | _ = R.returnTC tt

    checkField : R.Name → R.TC Unit
    checkField f with positionOf f (leaves σ)
    ... | just _ = R.returnTC tt
    ... | nothing = R.typeError
      (R.strErr "The ΣFormat does not mention the field " ∷ R.nameErr f
        ∷ [])

  --------------------------------------------------------------------------
  -- The Σ-type
  --
  -- Built by walking the format, inside the Σ-binders opened so far.  Each
  -- field already bound by an enclosing Σ has an image: the projections out
  -- of that Σ's variable that reach it.  A leaf's type is the field's type
  -- from the constructor telescope with the earlier fields replaced by their
  -- images, which fails, and is reported, if the format puts a field before
  -- one its type depends on.  The parameters, and the variables of an
  -- enclosing parameterized module above them, are the same in both
  -- contexts and are renamed to themselves.
  --------------------------------------------------------------------------

  Images : Type
  Images = List (Maybe R.Term)

  setAt : ℕ → Maybe R.Term → Images → Images
  setAt n t [] = []
  setAt zero t (x ∷ xs) = t ∷ xs
  setAt (suc n) t (x ∷ xs) = x ∷ setAt n t xs

  -- The images after opening a Σ-binder whose value has the format `σ`:
  -- the old ones move up past it, and its leaves are reached from it.
  bindImages : RecordView → ΣFormat → Images → Images
  bindImages view σ images =
    List.foldr bind (List.map (Maybe.map-Maybe (weaken 1)) images) (paths [] σ)
    where
    bind : Maybe R.Name × List R.Name → Images → Images
    bind (nothing , path) = λ x → x
    bind (just f , path) =
      Maybe.rec (λ x → x)
        (λ i → setAt i (just (projectionsTerm path (v zero))))
        (positionOf f (view .projections))

  -- The substitution for the type of field `i`, whose context is the
  -- ambient variables, the parameters and the `i` fields before it, into the
  -- Σ-context, where `depth` binders are open under the parameters.
  fieldSubstitution : ℕ → ℕ → Images → ℕ → List (Maybe R.Term)
  fieldSubstitution depth above images i =
    List.rev (List.take i images)
      ++ List.map (λ k → just (v (depth + k))) (range above)

  binderName : RecordView → ΣFormat → String
  binderName view (leaf f) =
    Maybe.rec "_" (λ ib → ib .snd .name) (fieldOf view f)
  binderName view _ = "_"

  formatType : R.Name → RecordView → ℕ → ℕ → Images → ΣFormat → R.TC R.Term
  formatType record-name view above = go
    where
    go : ℕ → Images → ΣFormat → R.TC R.Term
    go depth images unit = R.returnTC unitType
    go depth images (leaf f) with fieldOf view f
    ... | nothing = R.typeError
      (R.strErr "Internal error: no binder for the field " ∷ R.nameErr f
        ∷ [])
    ... | just (i , b) = Maybe.rec
      (R.typeError
        (R.strErr "The type of the field " ∷ R.nameErr f
          ∷ R.strErr " depends on a field that the ΣFormat binds after it"
          ∷ []))
      R.returnTC
      (substitute (fieldSubstitution depth above images i) (binderType b))
    go depth images (σ₁ , σ₂) =
      go depth images σ₁ >>= λ first →
      go (suc depth) (bindImages view σ₁ images) σ₂ >>= λ second →
      R.returnTC
        (R.def (quote Σ)
          (first v∷ R.lam R.visible (R.abs (binderName view σ₁) second) v∷ []))

  -- `{parameters} → Iso (R parameters) Σ`, with the parameters' modality kept.
  isoType : R.Name → RecordView → ΣFormat → R.TC R.Term
  isoType record-name view σ =
    R.getContext >>= λ ambient →
    let parameters = view .parameters
        above = List.length parameters + List.length ambient
        images = List.map (λ _ → nothing) (view .fields)
    in
    formatType record-name view above zero images σ >>= λ Σ-type →
    R.returnTC
      (hiddenPi parameters
        (R.def (quote Iso)
          (applied record-name parameters 0 v∷ Σ-type v∷ [])))

  --------------------------------------------------------------------------
  -- The clauses
  --
  -- As upstream: one copattern clause per leaf for each of the four
  -- components.  The record's parameters are not bound by the clauses, since
  -- with `defineRecordIsoΣ` the user's type need not abstract over them (it
  -- may sit inside a parameterized module); instead each projection is
  -- applied to one metavariable per parameter, which unification solves from
  -- the type of the record argument.  That covers an instance parameter too,
  -- which left out would be searched for rather than inferred.
  --------------------------------------------------------------------------

  -- A projection takes the parameters hidden, or as instances where the
  -- record does.
  projectionInfo : R.ArgInfo → R.ArgInfo
  projectionInfo info = if isInstance info then info else hideInfo info

  projectionArguments : List Binder → List (R.Arg R.Term)
  projectionArguments = List.map
    λ b → R.arg (projectionInfo (binderInfo b)) R.unknown

  -- `f {_} … r`.
  fieldTerm : List Binder → R.Name → R.Term → R.Term
  fieldTerm parameters f r =
    R.def f (projectionArguments parameters ∷ʳ varg r)

  intervalType : R.Term
  intervalType = R.def (quote I) []

  -- A single clause with no copatterns beyond the component's, for a side
  -- with nothing to project: the record with no fields.
  fixIfEmpty : R.Clause → List R.Clause → List R.Clause
  fixIfEmpty c [] = c ∷ []
  fixIfEmpty c cs = cs

  recordIsoΣClausesWith : RecordView → ΣFormat → List R.Clause
  recordIsoΣClausesWith view σ =
    funClauses ++ invClauses ++ secClauses ++ retClauses
    where
    params = view .parameters
    leafPaths = paths [] σ

    -- Telescopes and patterns for the input, and for the inverse laws an
    -- interval variable.
    inputTelescope : R.Telescope
    inputTelescope = ("_" , varg R.unknown) ∷ []

    pathTelescope : R.Telescope
    pathTelescope = inputTelescope ∷ʳ ("i" , varg intervalType)

    inputPatterns : R.Name → List (R.Arg R.Pattern)
    inputPatterns component = varg (R.proj component) ∷ varg (R.var 0) ∷ []

    pathPatterns : R.Name → List (R.Arg R.Pattern)
    pathPatterns component =
      varg (R.proj component) ∷ varg (R.var 1) ∷ varg (R.var 0) ∷ []

    -- `fun r .π… = r .f`, and `tt` at a `unit`.
    funClause : Maybe R.Name × List R.Name → R.Clause
    funClause (f , path) =
      R.clause inputTelescope
        (inputPatterns (quote Iso.fun) ++ projectionsPatterns path)
        (Maybe.rec unitTerm (λ f → fieldTerm params f (v 0)) f)

    funClauses = List.map funClause leafPaths

    -- `inv s .f = s .π…`.
    invClause : Maybe R.Name × List R.Name → Maybe R.Clause
    invClause (nothing , path) = nothing
    invClause (just f , path) = just
      (R.clause inputTelescope
        (inputPatterns (quote Iso.inv) ∷ʳ varg (R.proj f))
        (projectionsTerm path (v 0)))

    invClauses =
      fixIfEmpty
        (R.clause inputTelescope (inputPatterns (quote Iso.inv)) R.unknown)
        (List.filterMap invClause leafPaths)

    -- `sec s i .π… = s .π…`.
    secClause : Maybe R.Name × List R.Name → R.Clause
    secClause (f , path) =
      R.clause pathTelescope
        (pathPatterns (quote Iso.sec) ++ projectionsPatterns path)
        (projectionsTerm path (v 1))

    secClauses = List.map secClause leafPaths

    -- `ret r i .f = r .f`.
    retClause : Maybe R.Name × List R.Name → Maybe R.Clause
    retClause (nothing , path) = nothing
    retClause (just f , path) = just
      (R.clause pathTelescope
        (pathPatterns (quote Iso.ret) ∷ʳ varg (R.proj f))
        (fieldTerm params f (v 1)))

    retClauses =
      fixIfEmpty
        (R.clause pathTelescope (pathPatterns (quote Iso.ret)) R.unknown)
        (List.filterMap retClause leafPaths)

  defineWith : R.Name → RecordView → ΣFormat → R.Name → R.TC Unit
  defineWith idName view σ recordName =
    checkFormat recordName view σ >>
    R.defineFun idName (recordIsoΣClausesWith view σ)

  declareWith : R.Name → RecordView → ΣFormat → R.Name → R.TC Unit
  declareWith idName view σ recordName =
    checkFormat recordName view σ >>
    isoType recordName view σ >>= λ ty →
    R.declareDef (varg idName) ty >>
    R.defineFun idName (recordIsoΣClausesWith view σ)

--------------------------------------------------------------------------------
-- Main functions
--------------------------------------------------------------------------------

-- Given a name `idName`, a ΣFormat `σ` describing a correspondence between a
-- record and a nested Σ-type, and the name `recordName` of the record type,
-- declares a function with name `idName` defining an isomorphism between the
-- two types, with hidden arguments for the parameters of the record type.
declareRecordIsoΣ' : R.Name → ΣFormat → R.Name → R.TC Unit
declareRecordIsoΣ' idName σ recordName =
  recordView recordName >>= λ view → declareWith idName view σ recordName

-- The same for the right-nested Σ-type of the record's fields, in order.
--
--   unquoteDecl FooIsoΣ = declareRecordIsoΣ FooIsoΣ (quote Foo)
declareRecordIsoΣ : R.Name → R.Name → R.TC Unit
declareRecordIsoΣ idName recordName =
  recordView recordName >>= λ view →
  declareWith idName view (defaultFormat view) recordName

-- The same two, for a name whose type has already been declared by the
-- user: the Σ-type may then be named, or written in any definitionally equal
-- form.
--
--   FooIsoΣ : Iso Foo FooΣ
--   unquoteDef FooIsoΣ = defineRecordIsoΣ FooIsoΣ (quote Foo)
defineRecordIsoΣ' : R.Name → ΣFormat → R.Name → R.TC Unit
defineRecordIsoΣ' idName σ recordName =
  recordView recordName >>= λ view → defineWith idName view σ recordName

defineRecordIsoΣ : R.Name → R.Name → R.TC Unit
defineRecordIsoΣ idName recordName =
  recordView recordName >>= λ view →
  defineWith idName view (defaultFormat view) recordName
