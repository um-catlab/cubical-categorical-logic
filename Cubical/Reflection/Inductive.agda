{-

Inspection of an inductive family for reflection macros, shared by
`Cubical.Reflection.DataEquiv` and `Cubical.Reflection.DataElim`.

`inspectData` takes the name of a data type and returns its parameter and
index telescopes with their declared visibility, the level of its result
sort, and for each constructor its arguments classified as ordinary fields
or strictly positive recursive occurrences, each of the latter with the
domains it abstracts over and the indices it lands at.  The raw view
(`constructorView`) keeps every argument in the constructor's own context;
the classified view (`classifyConstructor`) moves the types into a context
in which recursive arguments are not bound, which is what a representation
by fields and positions needs.

A recursive argument may be the family itself or a visible dependent
function ending in it.  A constructor may return an element of the family
(a point constructor), a path between two elements (a path constructor,
stated with `_≡_` or `PathP`), or a truncation of the family (`isProp`,
`isSet` or `isOfHLevel n` at the family itself, after any hidden
arguments).  A recursive occurrence under another type constructor,
higher path constructors other than truncations, instance and irrelevant
binders, induction-recursion and non-uniform parameters are rejected with
an error naming the constructor.  Uniformity is checked up to conversion,
by unification.

Everything here runs inside the context of the binders it has walked past,
so that terms can be reduced, normalised and unified where they live.  Only
the results are brought back out, as data.

-}
module Cubical.Reflection.Inductive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isOfHLevel)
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

-- A constructor argument as found in the constructor's own context: an
-- ordinary field with its type as written, or a recursive occurrence
-- abstracting over `domains` and landing at `result-indices`, both in the
-- context extended by the domains bound so far.
data RawArgument : Type where
  raw-ordinary : Binder → RawArgument
  raw-recursive : Binder → List Binder → List R.Term → RawArgument

-- What a constructor returns, in the constructor's context: an element at
-- the given indices; a path between two elements, whose indices are stated
-- under the interval variable (variable 0) the path is applied to; or a
-- truncation of the family at the given level and indices.
data RawResult : Type where
  point : List R.Term → RawResult
  path : List R.Term → R.Term → R.Term → RawResult
  truncation : ℕ → List R.Term → RawResult

record RawConstructor : Type where
  constructor raw-constructor
  field
    raw-name : R.Name
    raw-arguments : List RawArgument
    raw-result : RawResult
    -- Positions, outermost first, of parameters that some recursive
    -- occurrence instantiates with something other than the parameter.
    non-uniform : List ℕ

open RawConstructor public

-- The parameter and index telescopes, taken from the data type's own type so
-- that they carry the declared visibility, together with the level of the
-- result sort.  The level is returned in the parameter context, so it must
-- be weakened wherever it is used under further binders.
dataSignature : ℕ → R.Name
  → R.TC (Σ[ parameters ∈ List Binder ]
            Σ[ index-binders ∈ List Binder ] R.Term)
dataSignature number-of-parameters data-name =
  R.getType data-name >>= telescopeView >>= finish
  where
  levelLiteral : ℕ → R.Term
  levelLiteral zero = R.def (quote ℓ-zero) []
  levelLiteral (suc n) = R.def (quote ℓ-suc) (levelLiteral n v∷ [])

  -- The result sort is read off under the indices, but every generated
  -- definition states it in the parameter context.
  dropIndexLevel : ℕ → R.Term → R.TC R.Term
  dropIndexLevel number-of-indices level = Maybe.rec
    (R.typeError
      (R.strErr "The level of the data type may not depend on its indices: "
        ∷ R.nameErr data-name ∷ []))
    R.returnTC
    (strengthen number-of-indices level)

  resultLevel : R.Term → R.TC R.Term
  resultLevel (R.agda-sort (R.set level)) = R.returnTC level
  resultLevel (R.agda-sort (R.lit level)) = R.returnTC (levelLiteral level)
  resultLevel (R.agda-sort _) = R.typeError
    (R.strErr "The data type must live in Type: " ∷ R.nameErr data-name ∷ [])
  resultLevel _ = R.typeError
    (R.strErr "Not a data type name: " ∷ R.nameErr data-name ∷ [])

  finish : Σ[ binders ∈ List Binder ] R.Term
    → R.TC (Σ[ parameters ∈ List Binder ]
              Σ[ index-binders ∈ List Binder ] R.Term)
  finish (binders , result) =
    let index-binders = dropBinders number-of-parameters binders in
    resultLevel result >>= λ indexed-level →
    dropIndexLevel (List.length index-binders) indexed-level >>= λ level →
    R.returnTC
      (takeBinders number-of-parameters binders , index-binders , level)

-- Walk a constructor's type.  `R.getType` prefixes it with the data
-- parameters, as implicit binders; those are entered but not recorded.
-- Inside a parameterized module, reflection presents the data type already
-- applied to the module telescope: its parameters are only the ones bound by
-- its own type, and the module's are free variables of the ambient context.
-- The walks recurse on the codomain of a reduced type, which the termination
-- checker cannot see is smaller; a type's spine is finite.
{-# TERMINATING #-}
constructorView : ℕ → R.Name → R.Name → R.TC RawConstructor
constructorView number-of-parameters data-name constructor-name =
  R.getType constructor-name >>= enterParameters number-of-parameters
  where
  bad-result : ∀ {ℓ} {A : Type ℓ} → R.TC A
  bad-result = R.typeError
    (R.strErr "The constructor does not return the data type, a path in "
      ∷ R.strErr "it, or a truncation of it: "
      ∷ R.nameErr constructor-name ∷ [])

  -- The indices of a type that must be the data type.
  indicesOf : String → R.Term → R.TC (List R.Term)
  indicesOf what type = R.reduce type >>= λ where
    (R.def head arguments) →
      if R.primQNameEquality data-name head
      then R.returnTC (dropTerms number-of-parameters arguments)
      else R.typeError
        (R.strErr what ∷ R.strErr " must be at the data type itself, in "
          ∷ R.nameErr constructor-name ∷ [])
    _ → R.typeError
      (R.strErr what ∷ R.strErr " must be at the data type itself, in "
        ∷ R.nameErr constructor-name ∷ [])

  -- A truncation constructor, recognised before reduction: `isProp X`,
  -- `isSet X` or `isOfHLevel n X` with `n` a literal.
  truncationLevel : R.Name → List (R.Arg R.Term) → R.TC (Maybe ℕ)
  truncationLevel f arguments with R.primQNameEquality f (quote isProp)
    | R.primQNameEquality f (quote isSet)
    | R.primQNameEquality f (quote isOfHLevel)
  ... | true | _ | _ = R.returnTC (just 1)
  ... | _ | true | _ = R.returnTC (just 2)
  ... | _ | _ | true with visibleTerms arguments
  ... | R.lit (R.nat n) ∷ _ = R.returnTC (just n)
  ... | _ = R.typeError
    (R.strErr "The level of a truncation constructor must be a literal, in "
      ∷ R.nameErr constructor-name ∷ [])
  truncationLevel f arguments | _ | _ | _ = R.returnTC nothing

  lastVisible : List R.Term → Maybe R.Term
  lastVisible [] = nothing
  lastVisible (t ∷ []) = just t
  lastVisible (t ∷ ts) = lastVisible ts

  truncationView : R.Term → R.TC (Maybe RawResult)
  truncationView (R.def f arguments) = truncationLevel f arguments >>= λ where
    (just n) → Maybe.rec bad-result
      (λ type → indicesOf "A truncation constructor" type >>= λ indices →
        R.returnTC (just (truncation n indices)))
      (lastVisible (visibleTerms arguments))
    nothing → R.returnTC nothing
  truncationView _ = R.returnTC nothing

  -- A path constructor: `PathP line lhs rhs`, which `_≡_` reduces to.  The
  -- line, applied to the interval variable, must be the data type; its
  -- indices are kept under that variable.
  pathView : List (R.Arg R.Term) → R.TC RawResult
  pathView arguments with visibleTerms arguments
  ... | line ∷ lhs ∷ rhs ∷ [] =
    R.extendContext "i" (varg (R.def (quote I) []))
      (indicesOf "A path constructor" (atInterval line)) >>= λ indices →
    R.normalise lhs >>= λ lhs →
    R.normalise rhs >>= λ rhs →
    R.returnTC (path indices lhs rhs)
    where
    -- The line applied to the interval variable, which is variable 0.
    atInterval : R.Term → R.Term
    atInterval (R.lam _ (R.abs _ body)) = body
    atInterval line = apply (weaken 1 line) (varg (v 0) ∷ [])
  ... | _ = bad-result

  -- Which of the parameters, expected at `depth` binders below the
  -- parameter telescope, an occurrence's arguments fail to be, up to
  -- conversion.
  nonUniform : ℕ → List R.Term → R.TC (List ℕ)
  nonUniform depth = go zero
    where
    go : ℕ → List R.Term → R.TC (List ℕ)
    go position [] = R.returnTC []
    go position (argument ∷ arguments) =
      let expected = (number-of-parameters ∸ suc position) + depth in
      ((R.noConstraints (R.unify (v expected) argument)
          >> R.returnTC true)
        <|> R.returnTC false) >>= λ uniform →
      go (suc position) arguments >>= λ rest →
      R.returnTC (if uniform then rest else (position ∷ rest))

  -- Whether a domain is a recursive occurrence: the data type, possibly
  -- under visible pis, up to weak head reduction at each step.  A
  -- non-visible pi hiding the data type is an error, since the position
  -- would have nothing to apply it to.
  recursiveView : ℕ → List Binder → R.Term
    → R.TC (Maybe (Σ[ domains ∈ List Binder ]
                     Σ[ result-indices ∈ List R.Term ] List ℕ))
  recursiveView depth domains type = R.reduce type >>= λ where
    (R.def head arguments) →
      if R.primQNameEquality data-name head
      then
        (nonUniform depth (takeTerms number-of-parameters arguments)
          >>= λ mismatched →
        R.returnTC
          (just (domains , dropTerms number-of-parameters arguments
            , mismatched)))
      else R.returnTC nothing
    (R.pi argument@(R.arg info domain) (R.abs name body)) →
      if isVisible info
      then R.extendContext name argument
        (recursiveView (suc depth) (domains ∷ʳ binder name argument) body)
      else
        (R.extendContext name argument (R.normalise body) >>= λ nf →
        if containsName data-name nf
        then R.typeError
          (R.strErr "Recursive positions may only abstract over visible "
            ∷ R.strErr "arguments, in "
            ∷ R.nameErr constructor-name ∷ [])
        else R.returnTC nothing)
    _ → R.returnTC nothing

  -- The normal form of a recursive occurrence, peeled the same way, so
  -- that its domains and indices can be checked for the data type.
  normalView : R.Term → Maybe (Σ[ domains ∈ List R.Term ] List R.Term)
  normalView (R.pi (R.arg info domain) (R.abs name body)) =
    Maybe.map-Maybe
      (λ { (domains , result-indices) → domain ∷ domains , result-indices })
      (normalView body)
  normalView (R.def head arguments) =
    if R.primQNameEquality data-name head
    then just ([] , dropTerms number-of-parameters arguments)
    else nothing
  normalView _ = nothing

  inspectDomain : ℕ → Binder → R.TC (Σ[ raw ∈ RawArgument ] List ℕ)
  inspectDomain depth argument@(binder name (R.arg info domain)) =
    R.normalise domain >>= λ normal-domain →
    recursiveView depth [] domain >>= λ where
    (just (domains , result-indices , mismatched)) →
      if Maybe.rec false
          (λ { (normal-domains , normal-indices) →
              any (containsName data-name) normal-domains
              or any (containsName data-name) normal-indices })
          (normalView normal-domain)
      then R.typeError
        (R.strErr "Recursive position domains may not contain the data "
          ∷ R.strErr "type, in "
          ∷ R.nameErr constructor-name ∷ [])
      else R.returnTC
        (raw-recursive argument domains result-indices , mismatched)
    nothing →
      if containsName data-name normal-domain
      then R.typeError
        (R.strErr "A recursive occurrence under another type constructor "
          ∷ R.strErr "is not supported, in "
          ∷ R.nameErr constructor-name ∷ [])
      else R.returnTC (raw-ordinary argument , [])

  walk : ℕ → R.Term → R.TC RawConstructor
  walk depth type = truncationView type >>= λ where
    (just result) →
      R.returnTC (raw-constructor constructor-name [] result [])
    nothing → R.reduce type >>= λ where
      (R.pi argument (R.abs name body)) →
        inspectDomain depth (binder name argument) >>= λ where
        (raw , mismatched) →
          R.extendContext name argument (walk (suc depth) body) >>= λ rest →
          R.returnTC
            (raw-constructor constructor-name
              (raw ∷ rest .raw-arguments)
              (rest .raw-result)
              (unionBy _≡ᵇ_ mismatched (rest .non-uniform)))
      (R.def head arguments) →
        if R.primQNameEquality data-name head
        then R.returnTC
          (raw-constructor constructor-name []
            (point (dropTerms number-of-parameters arguments)) [])
        else if R.primQNameEquality head (quote PathP)
        then (pathView arguments >>= λ result →
          R.returnTC (raw-constructor constructor-name [] result []))
        else bad-result
      _ → bad-result

  enterParameters : ℕ → R.Term → R.TC RawConstructor
  enterParameters zero type = walk zero type
  enterParameters (suc n) type = R.reduce type >>= λ where
    (R.pi argument (R.abs name body)) →
      R.extendContext name argument (enterParameters n body)
    _ → bad-result

namesAt : List ℕ → List Binder → List String
namesAt [] parameters = []
namesAt (position ∷ positions) parameters with lookupMaybe position parameters
... | just b = b .name ∷ namesAt positions parameters
... | nothing = namesAt positions parameters

-- All offending parameters, over all constructors, are reported together
-- rather than one per attempt.
checkUniformParameters : R.Name → List Binder → List RawConstructor
  → R.TC Unit
checkUniformParameters data-name parameters constructors =
  report (List.foldr (λ c → unionBy _≡ᵇ_ (c .non-uniform)) [] constructors)
    (culprits constructors)
  where
  culprits : List RawConstructor → List R.Name
  culprits [] = []
  culprits (c ∷ cs) with c .non-uniform
  ... | [] = culprits cs
  ... | _ ∷ _ = c .raw-name ∷ culprits cs

  message : List R.Name → List String → R.TC Unit
  message names (name ∷ []) = R.typeError
    (R.strErr "Non-uniform parameters are not supported: the parameter "
      ∷ R.strErr name
      ∷ R.strErr " of " ∷ R.nameErr data-name
      ∷ R.strErr " is instantiated differently in a recursive occurrence, in "
      ∷ commaConstructors names
      ++ R.strErr ". Declare it as an index, after the colon." ∷ [])
  message names parameter-names = R.typeError
    (R.strErr "Non-uniform parameters are not supported: the parameters "
      ∷ commaNames parameter-names
      ++ R.strErr " of " ∷ R.nameErr data-name
      ∷ R.strErr " are instantiated differently in a recursive "
      ∷ R.strErr "occurrence, in "
      ∷ commaConstructors names
      ++ R.strErr ". Declare them as indices, after the colon." ∷ [])

  report : List ℕ → List R.Name → R.TC Unit
  report [] names = R.returnTC tt
  report positions names = message names (namesAt positions parameters)

--------------------------------------------------------------------------
-- Classifying the arguments
--
-- The raw view is moved from the constructor's context into the *payload*
-- context: the parameters, then the shape's index argument when the
-- representation is being generated (`shape-offset` 1; 0 for the h-level,
-- where only the field types are wanted), then the ordinary fields bound
-- so far.  Recursive arguments are not in the payload, so a later argument
-- may not mention one.
--------------------------------------------------------------------------

data ArgumentKind : Type where
  ordinary : Binder → ArgumentKind
  -- A recursive argument abstracts over `domains` and lands at the data
  -- type's indices `result-indices`, in the payload context extended by
  -- those domains.
  recursive : Binder → List Binder → List R.Term → ArgumentKind

record ConstructorInfo : Type where
  constructor constructor-info
  field
    constructor-name : R.Name
    arguments : List ArgumentKind
    -- The indices this constructor returns at, in the payload context.
    output-indices : List R.Term

open ConstructorInfo public

-- Only point constructors have a classified view.
pointIndices : RawConstructor → R.TC (List R.Term)
pointIndices raw with raw .raw-result
... | point indices = R.returnTC indices
... | _ = R.typeError
  (R.strErr "Path and truncation constructors are not supported here: "
    ∷ R.nameErr (raw .raw-name) ∷ [])

classifyConstructor : List (Maybe ℕ) → RawConstructor → R.TC ConstructorInfo
classifyConstructor ρ₀ raw = go ρ₀ (raw .raw-arguments) >>= finish
  where
  Classified : Type
  Classified = Σ[ arguments ∈ List ArgumentKind ] List (Maybe ℕ)

  finish : Classified → R.TC ConstructorInfo
  finish (arguments , ρ) =
    pointIndices raw >>= λ raw-indices →
    Maybe.rec
      (R.typeError
        (R.strErr "An output index depends on a recursive argument, in "
          ∷ R.nameErr (raw .raw-name) ∷ []))
      (λ output-indices → R.returnTC
        (constructor-info (raw .raw-name) arguments output-indices))
      (traverseMaybe (rename ρ) raw-indices)

  depends : ∀ {ℓ} {A : Type ℓ} → Maybe A → (A → R.TC Classified)
    → R.TC Classified
  depends result continue = Maybe.rec
    (R.typeError
      (R.strErr "A constructor argument depends on an earlier recursive "
        ∷ R.strErr "argument, in "
        ∷ R.nameErr (raw .raw-name) ∷ []))
    continue result

  unsupported : R.ArgInfo → R.TC Unit
  unsupported info with isInstance info | isIrrelevant info
  ... | true | _ = R.typeError
    (R.strErr "Instance constructor arguments are not supported yet, in "
      ∷ R.nameErr (raw .raw-name) ∷ [])
  ... | false | true = R.typeError
    (R.strErr "Irrelevant constructor arguments are not supported, in "
      ∷ R.nameErr (raw .raw-name) ∷ [])
  ... | false | false = R.returnTC tt

  -- A domain sits under the domains before it, an index under all of them.
  renameDomains : List (Maybe ℕ) → ℕ → List Binder → Maybe (List Binder)
  renameDomains ρ depth [] = just []
  renameDomains ρ depth (binder name (R.arg info type) ∷ domains) =
    Maybe.rec nothing
      (λ type' → Maybe.map-Maybe (binder name (R.arg info type') ∷_)
        (renameDomains ρ (suc depth) domains))
      (renameAt ρ depth type)

  go : List (Maybe ℕ) → List RawArgument → R.TC Classified
  go ρ [] = R.returnTC ([] , ρ)
  go ρ (raw-ordinary (binder name (R.arg info type)) ∷ arguments) =
    unsupported info >>
    depends (rename ρ type) λ type' →
    go (just zero ∷ raiseRenaming ρ) arguments >>= λ where
    (rest , ρ') → R.returnTC
      (ordinary (binder name (R.arg info type')) ∷ rest , ρ')
  go ρ (raw-recursive (binder name (R.arg info type)) domains result-indices
      ∷ arguments) =
    unsupported info >>
    depends (rename ρ type) λ type' →
    depends (renameDomains ρ zero domains) λ domains' →
    depends
      (traverseMaybe (renameAt ρ (List.length domains)) result-indices)
      λ result-indices' →
    go (nothing ∷ ρ) arguments >>= λ where
    (rest , ρ') → R.returnTC
      (recursive (binder name (R.arg info type')) domains' result-indices'
        ∷ rest , ρ')

-- Every generated definition binds the parameters and indices as plain
-- hidden or visible, relevant binders.  A constructor's binder for an
-- instance parameter is an instance binder where every other parameter's
-- is hidden, and an irrelevant parameter can never be inferred, since
-- conversion ignores irrelevant arguments; so neither is supported.
checkBinders : R.Name → List Binder → R.TC Unit
checkBinders data-name binders
  with any (λ { (binder _ (R.arg info _)) →
                isInstance info or isIrrelevant info }) binders
... | true = R.typeError
  (R.strErr "Instance and irrelevant parameters and indices are not "
    ∷ R.strErr "supported, in "
    ∷ R.nameErr data-name ∷ [])
... | false = R.returnTC tt

-- The parameters are in scope for every constructor argument, and the
-- generated definitions abstract over them in the same order, so they are
-- renamed to themselves, above the shape's index argument; so are the
-- ambient variables of an enclosing parameterized module, which sit above
-- the parameters in both contexts.
-- The raw view of a data type, after every check: its telescopes, result
-- level and constructors, each argument in the constructor's own context.
inspectRawData : R.Name
  → R.TC (Σ[ parameters ∈ List Binder ]
            Σ[ index-binders ∈ List Binder ]
            Σ[ level ∈ R.Term ] List RawConstructor)
inspectRawData data-name = R.getDefinition data-name >>= λ where
  (R.data-type number-of-parameters constructors) →
    dataSignature number-of-parameters data-name >>= λ where
    (parameters , index-binders , level) →
      checkBinders data-name (parameters ++ index-binders) >>
      traverseTC (constructorView number-of-parameters data-name)
        constructors >>= λ raws →
      checkUniformParameters data-name parameters raws >>
      R.returnTC (parameters , index-binders , level , raws)
  _ → R.typeError
    (R.strErr "Not a data type name: " ∷ R.nameErr data-name ∷ [])

inspectDataWith : ℕ → R.Name
  → R.TC (Σ[ parameters ∈ List Binder ]
            Σ[ index-binders ∈ List Binder ]
            Σ[ level ∈ R.Term ] List ConstructorInfo)
inspectDataWith shape-offset data-name =
  R.getContext >>= λ ambient →
  inspectRawData data-name >>= λ where
  (parameters , index-binders , level , raws) →
    let number-of-parameters = List.length parameters in
    traverseTC
      (classifyConstructor
        (identityRenaming shape-offset number-of-parameters
          ++ identityRenaming (shape-offset + number-of-parameters)
               (List.length ambient)))
      raws >>= λ infos →
    R.returnTC (parameters , index-binders , level , infos)

inspectData : R.Name
  → R.TC (Σ[ parameters ∈ List Binder ]
            Σ[ index-binders ∈ List Binder ]
            Σ[ level ∈ R.Term ] List ConstructorInfo)
inspectData = inspectDataWith 1
