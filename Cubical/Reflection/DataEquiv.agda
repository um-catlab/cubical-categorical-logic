{-

Reflection-based conversion of ordinary inductive data types to indexed
W-types.  Handles parameterized and indexed data types whose constructor
arguments are visible or implicit.

The representation.  The IW type is indexed by the data type's index telescope
bundled into a right-nested Σ ending in `Unit`, so a non-indexed type is
indexed by `Unit` itself.  Its shape at `x` is a right-nested sum, ending in
`⊥`, of one payload per constructor; a payload is a right-nested Σ of the
constructor's ordinary fields ending in the *Fording* equation between the
indices the constructor returns at, bundled the same way, and `x`.  Its
positions at a shape are a right-nested sum, ending in `Lift ℓ ⊥` for `ℓ` the
level of the data type, of one `Lift ℓ (Σ domains Unit)` per recursive
argument.  So for `Vec (A : Type) : ℕ → Type` the shape at `x : Σ[ _ ∈ ℕ ] Unit`
is

    ((zero , tt) Eq.≡ x) ⊎ ((Σ[ n ∈ ℕ ] Σ[ _ ∈ A ] ((suc n , tt) Eq.≡ x)) ⊎ ⊥)

Every Σ and every sum ends in a fixed terminator, so nothing here has to tell
zero, one and several fields, constructors, indices or positions apart; the
price is the `Unit`s and `⊥`s in the generated types.

The Fording equation is the *inductive* equality of `Cubical.Data.Equality`,
not the cubical path type, and the difference is essential rather than
cosmetic.  `decode` matches the equation against `Eq.refl`, which forces the
index, so it can return the constructor directly.  A path cannot be matched
on, so it would have to `subst` along the equation instead, and the two round
trips would then hold only up to transport fillers rather than by `refl`.

The indices of the generated conversions are implicit, so that a recursive call
need not name the indices its argument lands at; those are recovered from the
generated `inX`, which reads each recursive occurrence's indices off the
payload.

An implicit constructor argument is data like any other, so it becomes a
payload field; only its visibility has to be restored where the constructor is
rebuilt.  Note that a data parameter is a constructor's first implicit
argument, so a constructor application supplying any implicit argument of its
own has to supply the parameters ahead of them.  Instance arguments are
resolved by search rather than given, and are rejected, as are irrelevant
arguments, which cannot be stored in a payload field.  Instance and irrelevant
*parameters* are rejected too: a constructor's binder for an instance
parameter is an instance binder rather than the hidden binder every other
parameter gets, and an irrelevant parameter is never inferred from the type,
since conversion ignores irrelevant arguments; each would need its own
treatment throughout.  `--erasure` is not supported either: reflection then
presents a constructor's parameters as erased binders, and a field's type
cannot be elaborated under them.

Parameters are carried through unchanged: every generated definition abstracts
over the same parameter telescope as the data type, with the visibility it was
declared with, and the generated `Iso` takes them as implicit arguments so that
it can be used directly at any instantiation.

A recursive constructor argument may be either the data type itself or a
visible dependent function ending in the data type.  Ordinary and recursive
arguments may be interleaved, provided later arguments do not depend on an
earlier recursive value.  A recursive occurrence under another type
constructor, as in `List (Rose A)`, HIT path constructors, instance arguments
and induction-recursion are all rejected, with an error naming the
constructor.

Types are inspected by weak head reduction along the spine that matters -- the
constructor's telescope, each argument's own function telescope, and the
result -- so an alias for the data type or for a function type into it is seen
through, while the types of ordinary fields are kept as the user wrote them
and appear that way in the generated h-level obligations.  Whether such a
field hides a recursive occurrence is decided on its normal form.

`declareDataIsSet` and `declareDataIsOfHLevel` derive the h-level of the data
type from the h-levels of its parts.  `isOfHLevelSuc-IW` reduces the h-level
of an IW type to that of its shape, which is assembled from sums, Σs, `Unit`,
`⊥` and Fording equations, so all that is left are the field and index types
themselves.  Those the macro cannot prove anything about, so they become
arguments of the generated definition, one per index and one per ordinary
field in constructor order.  An obligation abstracts over exactly the earlier
fields, or indices, that its type depends on, so a field whose type is closed
gives a plain `isSet A` however many fields precede it.  2 is the least level a
sum can be shown to have, so `declareDataIsOfHLevel` counts up from there.

A parameter must be instantiated with itself in every recursive occurrence.
Agda permits a declaration where it is not -- a non-uniform parameter -- but
such a parameter is really an index, and would have to be Forded into the IW
type's index to be encoded.  That is reported rather than done silently: which
binders end up in the index decides the arity of the generated shape and, with
it, the `isSet` obligations that `isOfHLevelSuc-IW` imposes on the caller, so
reclassifying a binder would make those depend on a non-local property of all
the constructors, and adding a constructor could change them.  Which binders
are parameters and which are indices is therefore exactly what the data
declaration says.  Uniformity is checked up to conversion, by unification.

-}
module Cubical.Reflection.DataEquiv where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
  using (isOfHLevel; isOfHLevelΣ; isOfHLevelSuc; isOfHLevelRetractFromIso)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool.Base
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Empty.Properties using (isProp⊥)
open import Cubical.Data.Sum.Properties using (isOfHLevel⊎)
open import Cubical.Data.Unit.Properties using (isOfHLevelUnit)
import Cubical.Data.Equality.More as Eq
open import Cubical.Data.List.Base as List
open import Cubical.Data.List.More
open import Cubical.Data.Maybe.Base as Maybe
open import Cubical.Data.Nat.Base
open import Cubical.Data.Sigma.Base
open import Cubical.Data.Sum.Base
open import Cubical.Data.Unit.Base
open import Cubical.Data.W.Indexed

import Agda.Builtin.Reflection as R
import Cubical.Data.Equality.Base as Eq
open import Agda.Builtin.String using (String; primStringAppend)
open import Cubical.Reflection.Base
open import Cubical.Reflection.Term
open import Cubical.Reflection.Inductive

private
  --------------------------------------------------------------------------
  -- Building terms
  --------------------------------------------------------------------------

  kindBinder : ArgumentKind → Binder
  kindBinder (ordinary argument) = argument
  kindBinder (recursive argument domains result-indices) = argument

  ordinaryBinders : List ArgumentKind → List Binder
  ordinaryBinders [] = []
  ordinaryBinders (ordinary argument ∷ arguments) =
    argument ∷ ordinaryBinders arguments
  ordinaryBinders (recursive argument domains result-indices ∷ arguments) =
    ordinaryBinders arguments

  recursiveCount : List ArgumentKind → ℕ
  recursiveCount [] = zero
  recursiveCount (ordinary argument ∷ arguments) = recursiveCount arguments
  recursiveCount (recursive argument domains result-indices ∷ arguments) =
    suc (recursiveCount arguments)

  -- The telescope entry for the variable an absurd pattern binds.
  impossible : R.Telescope
  impossible = ("impossible" , varg R.unknown) ∷ []

  -- The telescopes every generated definition is abstracted over.  The
  -- conversions bind the indices implicitly, so that a recursive call need not
  -- name the indices its argument lands at -- those are only available in the
  -- payload context, not here -- but the data type itself is still applied to
  -- them with their declared visibility.
  record Context : Type where
    constructor context
    field
      parameters : List Binder
      index-binders : List Binder

  open Context

  indexCount : Context → ℕ
  indexCount ctx = List.length (ctx .index-binders)

  -- For binding: telescopes, pi types and clause patterns.
  bindingBinders : Context → List Binder
  bindingBinders ctx = ctx .parameters ++ hide (ctx .index-binders)

  -- For applying the data type and the IW type, which take visible indices.
  applyArguments : Context → ℕ → List (R.Arg R.Term)
  applyArguments ctx offset =
    parameterArguments (ctx .parameters ++ ctx .index-binders) offset

  -- For applying a conversion, whose indices are implicit and inferred.
  callArguments : Context → ℕ → List (R.Arg R.Term)
  callArguments ctx offset =
    parameterArguments (ctx .parameters) (indexCount ctx + offset)

  -- `R.getType` shows a data parameter as a constructor's first implicit
  -- argument, and `R.con` is elaborated like a surface application, so
  -- `c {n} z` would read `n` as the parameter.  A constructor application that
  -- supplies any implicit argument of its own therefore has to supply the
  -- parameters ahead of them.  Constructor *patterns* do not take parameters,
  -- so this is only needed for terms.
  constructorParameters : Context → ℕ → List (R.Arg R.Term)
  constructorParameters ctx offset =
    List.map (λ index → R.arg hiddenInfo (v index))
      (parameterIndices (List.length (ctx .parameters))
        (indexCount ctx + offset))

  -- The index telescope bundled into the single index an IW type takes.
  indexType : Context → R.Term
  indexType ctx = nestedΣ (ctx .index-binders) unitType

  indexBundle : Context → ℕ → R.Term
  indexBundle ctx offset =
    tupleTerm (List.map v (parameterIndices (indexCount ctx) offset)) unitTerm

  -- The Fording equation, `output-indices Eq.≡ x`, the last payload field.
  -- It is stated in the context of the ordinary fields, where the shape's
  -- index argument sits directly above them.
  fordType : ConstructorInfo → R.Term
  fordType info =
    R.def (quote Eq._≡_)
      (tupleTerm (info .output-indices) unitTerm
        v∷ v (List.length (ordinaryBinders (info .arguments))) v∷ [])

  fordTerm : R.Term
  fordTerm = R.con (quote Eq.refl) []

  fordPattern : R.Pattern
  fordPattern = R.con (quote Eq.refl) []

  payloadType : ConstructorInfo → R.Term
  payloadType info = nestedΣ (ordinaryBinders (info .arguments)) (fordType info)

  shapeType : List ConstructorInfo → R.Term
  shapeType constructors =
    nested⊎ (List.map payloadType constructors) emptyType

  -- The context the shape lives in: the parameters, then the bundled index.
  shapeBinders : Context → List Binder
  shapeBinders ctx = ctx .parameters ∷ʳ binder "x" (varg (indexType ctx))

  -- A recursive occurrence's domains are stated in the payload context as it
  -- stood at that argument, so they move past the payload fields that follow
  -- and past the Fording field, which is bound last.
  positionBranches : R.Term → List ArgumentKind → List R.Term
  positionBranches level [] = []
  positionBranches level (ordinary argument ∷ arguments) =
    positionBranches level arguments
  positionBranches level
    (recursive argument domains result-indices ∷ arguments) =
    liftType level
      (weaken (suc (List.length (ordinaryBinders arguments)))
        (nestedΣ domains unitType))
      ∷ positionBranches level arguments

  positionType : R.Term → ConstructorInfo → R.Term
  positionType level info =
    nested⊎ (positionBranches level (info .arguments))
      (liftType level emptyType)

  -- Clauses over the shape: one per constructor, binding the ordinary fields
  -- and the Fording equation by variables, followed by the absurd clause for
  -- the sum's terminator.  `body` receives the number of payload variables.
  shapeClauses : Context → List ConstructorInfo
    → (ℕ → ConstructorInfo → R.Term) → List R.Clause
  shapeClauses ctx constructors body = go zero constructors
    where
    binders = shapeBinders ctx
    number-of-constructors = List.length constructors

    go : ℕ → List ConstructorInfo → List R.Clause
    go i [] =
      R.absurd-clause (unknownTelescope binders ++ impossible)
        (parameterPatterns binders 1
          ++ varg (endPattern number-of-constructors (R.absurd zero)) ∷ [])
      ∷ []
    go i (info ∷ infos) =
      let fields = ordinaryBinders (info .arguments)
          number-of-fields = List.length fields
          payload = fields ∷ʳ binder "ford" (varg (fordType info))
      in
      R.clause (unknownTelescope binders ++ visibleTelescope payload)
        (parameterPatterns binders (suc number-of-fields)
          ++ varg
              (tagPattern i
                (tuplePattern
                  (List.map R.var
                    (List.map suc (List.rev (range number-of-fields))))
                  (R.var zero)))
          ∷ [])
        (body (suc number-of-fields) info)
      ∷ go (suc i) infos

  positionClauses : Context → R.Term → List ConstructorInfo → List R.Clause
  positionClauses ctx level constructors =
    shapeClauses ctx constructors λ number-of-payload info →
      positionType (weaken (suc number-of-payload) level) info

  -- A pattern-matching lambda over the positions of one constructor: one
  -- clause per recursive argument, binding its domains, followed by the
  -- absurd clause for the terminator.  `branch` receives the branch index,
  -- the domains, the indices the occurrence lands at, and the arguments after
  -- it.
  positionFunction : List ArgumentKind
    → (ℕ → List Binder → List R.Term → List ArgumentKind → R.Term) → R.Term
  positionFunction arguments branch = R.pat-lam (go zero arguments) []
    where
    number-of-branches = recursiveCount arguments

    go : ℕ → List ArgumentKind → List R.Clause
    go b [] =
      R.absurd-clause impossible
        (varg (endPattern number-of-branches (liftPattern (R.absurd zero)))
          ∷ [])
      ∷ []
    go b (ordinary argument ∷ arguments) = go b arguments
    go b (recursive argument domains result-indices ∷ arguments) =
      R.clause (unknownTelescope domains)
        (varg
          (tagPattern b
            (liftPattern
              (tuplePattern (variablePatterns (List.length domains))
                unitPattern)))
          ∷ [])
        (branch b domains result-indices arguments)
      ∷ go (suc b) arguments

  -- The position of branch `b` at the given domain values.
  positionTerm : ℕ → List R.Term → R.Term
  positionTerm b domain-terms =
    tagTerm b (liftTerm (tupleTerm domain-terms unitTerm))

  -- `inX` reads each recursive occurrence's indices off the payload.  The
  -- indices are stated in the payload context extended by the domains, so
  -- they move past the later fields and the Fording field, with the domains
  -- staying put.
  inXClauses : Context → List ConstructorInfo → List R.Clause
  inXClauses ctx constructors =
    shapeClauses ctx constructors λ number-of-payload info →
      positionFunction (info .arguments) λ b domains result-indices arguments →
        tupleTerm
          (List.map
            (shiftAbove (List.length domains)
              (suc (List.length (ordinaryBinders arguments))))
            result-indices)
          unitTerm

  iwTerm : Context → R.Name → R.Name → R.Name → R.Term
  iwTerm ctx shape-name position-name inx-name =
    let number-of-indices = indexCount ctx in
    R.def (quote IW)
      ( applied shape-name (ctx .parameters) number-of-indices
      v∷ applied position-name (ctx .parameters) number-of-indices
      v∷ applied inx-name (ctx .parameters) number-of-indices
      v∷ indexBundle ctx zero
      v∷ [])

  declareRepresentation : R.Name → R.Name → R.Name → Context → R.Term
    → List ConstructorInfo → R.TC Unit
  declareRepresentation
    shape-name position-name iw-name ctx level constructors =
    R.freshName "inX" >>= λ inx-name →
    let binders = shapeBinders ctx
        shape = shapeType constructors
        iw-binders = ctx .parameters ++ ctx .index-binders
        shape-argument = varg (applied shape-name binders zero)
        position-argument =
          varg (R.def position-name (parameterArguments binders 1 ++ v 0 v∷ []))
    in
    inParameters binders (R.inferType shape) >>= λ shape-sort →
    R.declareDef (varg shape-name) (telescopePi binders shape-sort) >>
    R.defineFun shape-name
      (R.clause (unknownTelescope binders)
        (parameterPatterns binders zero) shape ∷ []) >>
    R.declareDef (varg position-name)
      (telescopePi binders
        (R.pi shape-argument
          (R.abs "shape" (R.agda-sort (R.set (weaken 2 level)))))) >>
    R.defineFun position-name (positionClauses ctx level constructors) >>
    R.declareDef (varg inx-name)
      (telescopePi binders
        (R.pi shape-argument
          (R.abs "shape"
            (R.pi position-argument
              (R.abs "position" (weaken 3 (indexType ctx))))))) >>
    R.defineFun inx-name (inXClauses ctx constructors) >>
    let iw = iwTerm ctx shape-name position-name inx-name in
    inParameters iw-binders (R.inferType iw) >>= λ iw-sort →
    R.declareDef (varg iw-name) (telescopePi iw-binders iw-sort) >>
    R.defineFun iw-name
      (R.clause (unknownTelescope iw-binders)
        (parameterPatterns iw-binders zero) iw ∷ [])

  --------------------------------------------------------------------------
  -- The conversions
  --------------------------------------------------------------------------

  argumentPatterns : List ArgumentKind → List (R.Arg R.Pattern)
  argumentPatterns arguments =
    List.map2
      (λ argument p → R.arg (binderInfo (kindBinder argument)) p)
      arguments
      (variablePatterns (List.length arguments))

  constructorPattern : ConstructorInfo → R.Pattern
  constructorPattern info =
    R.con (info .constructor-name) (argumentPatterns (info .arguments))

  ordinaryTerms : List ArgumentKind → List R.Term → List R.Term
  ordinaryTerms [] terms = []
  ordinaryTerms (ordinary argument ∷ arguments) (term ∷ terms) =
    term ∷ ordinaryTerms arguments terms
  ordinaryTerms (recursive argument domains result-indices ∷ arguments)
    (term ∷ terms) = ordinaryTerms arguments terms
  ordinaryTerms arguments terms = []

  -- The Fording equation is `Eq.refl` on the way in, since the shape is built
  -- at exactly the index the constructor returns at; on the way out it is
  -- matched with `Eq.refl`, which is what forces the index and so lets
  -- `decode` avoid a transport.  Being a nullary pattern it binds nothing, so
  -- the fields keep their de Bruijn indices.
  shapeTerm : ℕ → List R.Term → R.Term
  shapeTerm constructor-index field-terms =
    tagTerm constructor-index (tupleTerm field-terms fordTerm)

  shapePattern : ℕ → ℕ → ℕ → R.Pattern
  shapePattern constructor-index number-of-fields offset =
    tagPattern constructor-index
      (tuplePattern
        (List.map R.var
          (List.map (offset +_) (List.rev (range number-of-fields))))
        fordPattern)

  -- A clause per constructor over the constructor's own arguments: for
  -- `encode` and the retraction.
  constructorClauses : Context → List ConstructorInfo
    → (ℕ → ConstructorInfo → R.Term) → List R.Clause
  constructorClauses ctx constructors body = go zero constructors
    where
    binders = bindingBinders ctx

    go : ℕ → List ConstructorInfo → List R.Clause
    go constructor-index [] = []
    go constructor-index (info ∷ infos) =
      let arguments = info .arguments in
      R.clause
        (unknownTelescope binders
          ++ unknownTelescope (List.map kindBinder arguments))
        (parameterPatterns binders (List.length arguments)
          ++ varg (constructorPattern info) ∷ [])
        (body constructor-index info)
      ∷ go (suc constructor-index) infos

  -- A clause per constructor over a tree whose shape is that constructor's,
  -- binding its fields and the subtree: for `decode` and the section.  The
  -- fields sit at `number-of-fields … 1`, the subtree at 0.  The absurd
  -- clause for the shape's terminator comes last.
  treeClauses : Context → List ConstructorInfo
    → (ℕ → ConstructorInfo → R.Term) → List R.Clause
  treeClauses ctx constructors body = go zero constructors
    where
    binders = bindingBinders ctx
    number-of-constructors = List.length constructors

    go : ℕ → List ConstructorInfo → List R.Clause
    go constructor-index [] =
      R.absurd-clause
        (unknownTelescope binders ++ impossible
          ++ ("subtree" , varg R.unknown) ∷ [])
        (parameterPatterns binders 2
          ++ varg (R.con (quote node)
              (varg (endPattern number-of-constructors (R.absurd 1))
                ∷ varg (R.var zero) ∷ []))
          ∷ [])
      ∷ []
    go constructor-index (info ∷ infos) =
      let fields = ordinaryBinders (info .arguments)
          number-of-fields = List.length fields
      in
      R.clause
        (unknownTelescope binders
          ++ visibleTelescope fields ++ ("subtree" , varg R.unknown) ∷ [])
        (parameterPatterns binders (suc number-of-fields)
          ++ varg (R.con (quote node)
              (varg (shapePattern constructor-index number-of-fields 1)
                ∷ varg (R.var zero) ∷ []))
          ∷ [])
        (body constructor-index info)
      ∷ go (suc constructor-index) infos

  -- Inside the position function the context is `parameters ++ constructor
  -- arguments ++ domains`, hence the offsets.
  encodeClauses : Context → R.Name → List ConstructorInfo → List R.Clause
  encodeClauses ctx encode-name constructors =
    constructorClauses ctx constructors λ constructor-index info →
      let arguments = info .arguments
          number-of-arguments = List.length arguments
      in
      R.con (quote node)
        ( shapeTerm constructor-index
            (ordinaryTerms arguments (variableTerms number-of-arguments))
        v∷ positionFunction arguments
            (λ b domains result-indices after →
              let number-of-domains = List.length domains in
              R.def encode-name
                (callArguments ctx (number-of-domains + number-of-arguments)
                  ++ applyVariable (number-of-domains + List.length after)
                      domains (variableTerms number-of-domains)
                  v∷ []))
        v∷ [])

  -- `offset` counts the binders between the parameters and the position: the
  -- constructor's fields and the matched subtree, plus the domains bound by
  -- `lambdas`.
  decodeArguments : Context → ℕ → R.Name → List ArgumentKind → List R.Term
    → List (R.Arg R.Term)
  decodeArguments ctx offset decode-name = go zero
    where
    go : ℕ → List ArgumentKind → List R.Term → List (R.Arg R.Term)
    go b [] field-terms = []
    go b (ordinary argument ∷ arguments) (term ∷ terms) =
      R.arg (binderInfo argument) term ∷ go b arguments terms
    go b (recursive argument domains result-indices ∷ arguments) terms =
      let number-of-domains = List.length domains in
      R.arg (binderInfo argument)
        (lambdas domains
          (R.def decode-name
            (callArguments ctx (number-of-domains + offset)
              ++ R.var number-of-domains
                  (positionTerm b (variableTerms number-of-domains) v∷ [])
              v∷ [])))
      ∷ go (suc b) arguments terms
    go b arguments terms = []

  decodeClauses : Context → R.Name → List ConstructorInfo → List R.Clause
  decodeClauses ctx decode-name constructors =
    treeClauses ctx constructors λ constructor-index info →
      let number-of-fields = List.length (ordinaryBinders (info .arguments)) in
      R.con (info .constructor-name)
        (constructorParameters ctx (suc number-of-fields)
          ++ decodeArguments ctx (suc number-of-fields) decode-name
              (info .arguments)
              (List.map (weaken 1) (variableTerms number-of-fields)))

  secClauses : Context → R.Name → List ConstructorInfo → List R.Clause
  secClauses ctx sec-name constructors =
    treeClauses ctx constructors λ constructor-index info →
      let number-of-fields = List.length (ordinaryBinders (info .arguments))
          field-terms = List.map (weaken 1) (variableTerms number-of-fields)
          pointwise = positionFunction (info .arguments)
            λ b domains result-indices after →
              let number-of-domains = List.length domains in
              R.def sec-name
                (callArguments ctx (number-of-domains + suc number-of-fields)
                  ++ R.var number-of-domains
                      (positionTerm b (variableTerms number-of-domains) v∷ [])
                  v∷ [])
      in
      R.def (quote cong)
        (R.con (quote node) (shapeTerm constructor-index field-terms v∷ [])
          v∷ R.def (quote funExt) (pointwise v∷ []) v∷ [])

  -- The `suc`s here account for the interval variable bound by the clause
  -- body; `offset` additionally skips the constructor's own arguments.
  retArguments : Context → ℕ → R.Name → List ArgumentKind
    → List (R.Arg R.Term)
  retArguments ctx offset ret-name = go
    where
    go : List ArgumentKind → List (R.Arg R.Term)
    go [] = []
    go (ordinary argument ∷ arguments) =
      R.arg (binderInfo argument) (R.var (suc (List.length arguments)) [])
      ∷ go arguments
    go (recursive argument domains result-indices ∷ arguments) =
      let number-of-domains = List.length domains
          recursive-argument = applyVariable
            (suc (number-of-domains + List.length arguments))
            domains
            (variableTerms number-of-domains)
          interval = R.var number-of-domains []
          recursive-path = R.def ret-name
            (callArguments ctx (number-of-domains + suc offset)
              ++ recursive-argument v∷ interval v∷ [])
      in
      R.arg (binderInfo argument) (lambdas domains recursive-path)
      ∷ go arguments

  retClauses : Context → R.Name → List ConstructorInfo → List R.Clause
  retClauses ctx ret-name constructors =
    constructorClauses ctx constructors λ constructor-index info →
      let arguments = info .arguments
          number-of-arguments = List.length arguments
      in
      R.lam R.visible (R.abs "i"
        (R.con (info .constructor-name)
          (constructorParameters ctx (suc number-of-arguments)
            ++ retArguments ctx number-of-arguments ret-name arguments)))

  pathType : R.Term → R.Term → R.Term
  pathType left right = R.def (quote _≡_) (left v∷ right v∷ [])

  -- The four conversions take the parameters explicitly.  They are internal,
  -- always freshly named, so only the generated `Iso` fixes a user-facing
  -- convention.
  declareConversions : R.Name → R.Name → Context → List ConstructorInfo
    → R.TC (Σ[ encode-name ∈ R.Name ]
              Σ[ decode-name ∈ R.Name ]
              Σ[ sec-name ∈ R.Name ] R.Name)
  declareConversions data-name iw-name ctx constructors =
    R.freshName "encode" >>= λ encode-name →
    R.freshName "decode" >>= λ decode-name →
    R.freshName "encode-decode" >>= λ sec-name →
    R.freshName "decode-encode" >>= λ ret-name →
    let binders = bindingBinders ctx
        arguments-here = applyArguments ctx zero
        arguments-under = applyArguments ctx 1
        calls-under = callArguments ctx 1
        encode-type = telescopePi binders
          (R.pi (varg (R.def data-name arguments-here))
            (R.abs "value" (R.def iw-name arguments-under)))
        decode-type = telescopePi binders
          (R.pi (varg (R.def iw-name arguments-here))
            (R.abs "tree" (R.def data-name arguments-under)))
        tree = v 0
        value = v 0
        sec-type = telescopePi binders
          (R.pi (varg (R.def iw-name arguments-here)) (R.abs "tree"
            (pathType
              (R.def encode-name
                (calls-under
                  ++ R.def decode-name (calls-under ++ tree v∷ []) v∷ []))
              tree)))
        ret-type = telescopePi binders
          (R.pi (varg (R.def data-name arguments-here)) (R.abs "value"
            (pathType
              (R.def decode-name
                (calls-under
                  ++ R.def encode-name (calls-under ++ value v∷ []) v∷ []))
              value)))
    in
    R.declareDef (varg encode-name) encode-type >>
    R.defineFun encode-name (encodeClauses ctx encode-name constructors) >>
    R.declareDef (varg decode-name) decode-type >>
    R.defineFun decode-name (decodeClauses ctx decode-name constructors) >>
    R.declareDef (varg sec-name) sec-type >>
    R.defineFun sec-name (secClauses ctx sec-name constructors) >>
    R.declareDef (varg ret-name) ret-type >>
    R.defineFun ret-name (retClauses ctx ret-name constructors) >>
    R.returnTC (encode-name , decode-name , sec-name , ret-name)

  -- The parameters and indices are bound implicitly here, so that the
  -- generated `Iso` can be used at any instantiation without applying them by
  -- hand.
  defineIso : R.Name → R.Name → R.Name → Context
    → R.Name → R.Name → R.Name → R.Name → R.TC Unit
  defineIso iso-name data-name iw-name ctx
    encode-name decode-name sec-name ret-name =
    let iso-binders = ctx .parameters ++ ctx .index-binders
        arguments-here = applyArguments ctx zero
        telescope = hiddenTelescope iso-binders
        patterns = hiddenPatterns iso-binders zero
        projection = λ (field-name : R.Name) (conversion-name : R.Name) →
          R.clause telescope (patterns ++ varg (R.proj field-name) ∷ [])
            (R.def conversion-name (callArguments ctx zero))
    in
    R.declareDef (varg iso-name)
      (hiddenPi iso-binders
        (R.def (quote Iso)
          (R.def data-name arguments-here
            v∷ R.def iw-name arguments-here v∷ []))) >>
    R.defineFun iso-name
      ( projection (quote Iso.fun) encode-name
      ∷ projection (quote Iso.inv) decode-name
      ∷ projection (quote Iso.sec) sec-name
      ∷ projection (quote Iso.ret) ret-name
      ∷ [])

private
  --------------------------------------------------------------------------
  -- h-levels
  --
  -- `isOfHLevelSuc-IW` reduces the h-level of an IW type to that of its
  -- shape, so all that has to be built is a proof about the generated shape:
  -- a sum of Σs of the payload fields, each ending in a Fording equation over
  -- the bundled index.  The leaves of that assembly are the field and index
  -- types themselves, which the macro cannot prove anything about, so they
  -- become arguments of the generated definition.
  --------------------------------------------------------------------------

  hLevel : ℕ → R.Term
  hLevel k = R.lit (R.nat k)

  -- How the obligations and the conclusion are stated: `isOfHLevel k _` in
  -- general, but plain `isSet _` for the isSet entry point, so that the
  -- generated signature reads the way the hand-written ones in this library
  -- already do.
  Form : Type
  Form = R.Term → R.Term

  isOfHLevelForm : ℕ → Form
  isOfHLevelForm k type = R.def (quote isOfHLevel) (hLevel k v∷ type v∷ [])

  isSetForm : Form
  isSetForm type = R.def (quote isSet) (type v∷ [])

  -- An obligation about one field or index, abstracted over exactly those of
  -- the binders before it that its type depends on, directly or through the
  -- type of another kept binder.  `uses` lists them by position, outermost
  -- first, so that the obligation can be applied at the site where all the
  -- earlier binders are bound.
  record Obligation : Type where
    constructor obligation
    field
      obligation-binder : Binder
      uses : List ℕ

  open Obligation

  -- Which of `earlier` the type depends on.  In the type's context the
  -- binder at position `j` is variable `m ∸ suc j`, for `m` the number of
  -- earlier binders; in the type of the earlier binder at position `l` it is
  -- `l ∸ suc j`.
  dependencies : List Binder → R.Term → List Bool
  dependencies earlier type = go m []
    where
    m = List.length earlier

    typeAt : ℕ → R.Term
    typeAt l = Maybe.rec R.unknown binderType (lookupMaybe l earlier)

    -- `later` holds the flags of the positions after `j`, outermost first.
    throughLater : ℕ → ℕ → List Bool → Bool
    throughLater j l [] = false
    throughLater j l (flag ∷ flags) =
      (flag and mentions (l ∸ suc j) (typeAt l)) or throughLater j (suc l) flags

    decide : ℕ → List Bool → Bool
    decide j later = mentions (m ∸ suc j) type or throughLater j (suc j) later

    -- Positions `j …` are decided; decide the ones before.
    go : ℕ → List Bool → List Bool
    go zero later = later
    go (suc j) later = go j (decide j later ∷ later)

  positionsOf : List Bool → List ℕ
  positionsOf = go zero
    where
    go : ℕ → List Bool → List ℕ
    go j [] = []
    go j (true ∷ flags) = j ∷ go (suc j) flags
    go j (false ∷ flags) = go (suc j) flags

  takeBools : ℕ → List Bool → List Bool
  takeBools zero flags = []
  takeBools (suc n) [] = []
  takeBools (suc n) (b ∷ flags) = b ∷ takeBools n flags

  -- Move a term from the context `parameters, earlier₀ … earlier₍ₘ₋₁₎` to
  -- `parameters, (by binders), kept earlier`, where `flags` says which of
  -- the `m` are kept.  Fails on a dropped binder that is still used, which
  -- `dependencies` rules out.
  keepRenaming : ℕ → List Bool → ℕ → R.Term → Maybe R.Term
  keepRenaming m flags by = mapVariables maybeTraversal at zero
    where
    kept-after : ℕ → ℕ
    kept-after j = count (λ b → b) (List.drop (suc j) flags)

    at : ℕ → ℕ → Maybe ℕ
    at depth x with x <ᵇ depth
    ... | true = just x
    ... | false with (x ∸ depth) <ᵇ m
    ... | false = just (x ∸ m + count (λ b → b) flags + by)
    ... | true =
      let j = m ∸ suc (x ∸ depth) in
      Maybe.rec nothing
        (λ flag → if flag then just (depth + kept-after j) else nothing)
        (lookupMaybe j flags)

  -- The obligation for a binder of type `type` stated after `earlier`, in a
  -- context where `by` more binders separate it from the parameters: the
  -- index binders and the obligations declared before it.  The binders it
  -- abstracts over are made visible: the abstraction is applied to the
  -- visible argument of a Σ's second component, whatever visibility the field
  -- was declared with.
  obligationFor : R.Name → Form → ℕ → String → List Binder → R.Term
    → R.TC Obligation
  obligationFor data-name form by field-name earlier type =
    Maybe.rec
      (R.typeError
        (R.strErr "Internal error: an h-level obligation depends on a "
          ∷ R.strErr "dropped binder, in "
          ∷ R.nameErr data-name ∷ []))
      R.returnTC
      (Maybe.map-Maybe
        (λ obligation-type →
          obligation
            (binder (primStringAppend "h" field-name) (varg obligation-type))
            (positionsOf flags))
        obligationType)
    where
    m = List.length earlier
    flags = dependencies earlier type

    keptBinders : ℕ → List Binder → List Bool → Maybe (List Binder)
    keptBinders l [] _ = just []
    keptBinders l (b ∷ bs) [] = just []
    keptBinders l (b ∷ bs) (false ∷ flags') = keptBinders (suc l) bs flags'
    keptBinders l (binder name (R.arg info type') ∷ bs) (true ∷ flags') =
      Maybe.rec nothing
        (λ type'' → Maybe.map-Maybe (binder name (varg type'') ∷_)
          (keptBinders (suc l) bs flags'))
        (keepRenaming l (takeBools l flags) by type')

    obligationType : Maybe R.Term
    obligationType with keptBinders zero earlier flags
      | keepRenaming m flags by type
    ... | just kept | just type' = just (telescopePi kept (form type'))
    ... | _ | _ = nothing

  -- One per index binder, so that `isOfHLevel k X` can be assembled for the
  -- bundled index that the Fording equations are stated over.  `bound`
  -- counts the obligations declared so far; every obligation is stated
  -- under all the index binders as well.
  indexObligations : R.Name → Form → Context → R.TC (List Obligation)
  indexObligations data-name form ctx = go zero [] (ctx .index-binders)
    where
    go : ℕ → List Binder → List Binder → R.TC (List Obligation)
    go bound earlier [] = R.returnTC []
    go bound earlier (index-binder ∷ index-binders) =
      obligationFor data-name form (bound + indexCount ctx)
        (index-binder .name) earlier (binderType index-binder) >>= λ o →
      go (suc bound) (earlier ∷ʳ index-binder) index-binders >>= λ os →
      R.returnTC (o ∷ os)

  -- One per ordinary field, in constructor order, after the index
  -- obligations.  No deduplication: the position of an obligation is meant
  -- to be readable off the declaration.
  fieldObligations : R.Name → Form → Context → ℕ → List ConstructorInfo
    → R.TC (List Obligation)
  fieldObligations data-name form ctx bound [] = R.returnTC []
  fieldObligations data-name form ctx bound (info ∷ infos) =
    fields bound [] (ordinaryBinders (info .arguments)) >>= λ here →
    fieldObligations data-name form ctx (bound + List.length here) infos
      >>= λ there →
    R.returnTC (here ++ there)
    where
    fields : ℕ → List Binder → List Binder → R.TC (List Obligation)
    fields bound earlier [] = R.returnTC []
    fields bound earlier (field-binder ∷ field-binders) =
      obligationFor data-name form (bound + indexCount ctx)
        (field-binder .name) earlier (binderType field-binder) >>= λ o →
      fields (suc bound) (earlier ∷ʳ field-binder) field-binders >>= λ os →
      R.returnTC (o ∷ os)

  -- Applied to the earlier binders it kept, which sit at `count ∸ 1 … 0`
  -- once all `count` of them are bound.
  obligationUse : ℕ → ℕ → Obligation → R.Term
  obligationUse index count o =
    R.var index (List.map (λ j → varg (v (count ∸ suc j))) (o .uses))

  -- `n` is the level offset: the target is `isOfHLevel (2 + n)`, which is the
  -- lowest level a sum can be shown to have.  The obligations sit in the
  -- clause telescope; each is paired with its de Bruijn index there, and
  -- `depth` counts the lambdas entered since.
  indexHLevel : ℕ → List (ℕ × Obligation) → ℕ → R.Term
  indexHLevel n obligations depth = go zero obligations
    where
    k = suc (suc n)

    go : ℕ → List (ℕ × Obligation) → R.Term
    go j [] = R.def (quote isOfHLevelUnit) (hLevel k v∷ [])
    go j ((base , o) ∷ obligations) =
      R.def (quote isOfHLevelΣ)
        ( hLevel k
        v∷ obligationUse (base + depth + j) j o
        v∷ R.lam R.visible
             (R.abs (o .obligation-binder .name) (go (suc j) obligations))
        v∷ [])

  -- The payload of one constructor: a Σ of its ordinary fields ending in the
  -- Fording equation, which sits one level below the index type and is
  -- raised back up by `isOfHLevelSuc→isOfHLevelEq`.
  payloadHLevel : ℕ → List (ℕ × Obligation) → List (ℕ × Obligation) → ℕ
    → R.Term
  payloadHLevel n index-obligations field-obligations depth =
    go zero field-obligations
    where
    k = suc (suc n)

    go : ℕ → List (ℕ × Obligation) → R.Term
    go j [] = R.def (quote Eq.isOfHLevelSuc→isOfHLevelEq)
      ( hLevel (suc n)
      v∷ indexHLevel n index-obligations (depth + j)
      v∷ [])
    go j ((base , o) ∷ obligations) =
      R.def (quote isOfHLevelΣ)
        ( hLevel k
        v∷ obligationUse (base + depth + j) j o
        v∷ R.lam R.visible
             (R.abs (o .obligation-binder .name) (go (suc j) obligations))
        v∷ [])

  -- `isOfHLevel (2 + n) ⊥`, raised one level at a time from `isProp⊥`.
  -- `isProp` is not syntactically an `isOfHLevel`, so a single
  -- `isOfHLevelPlus` could not infer the level it starts from.
  emptyHLevel : ℕ → R.Term
  emptyHLevel n = go (suc n)
    where
    go : ℕ → R.Term
    go zero = R.def (quote isProp⊥) []
    go (suc m) = R.def (quote isOfHLevelSuc) (hLevel (suc m) v∷ go m v∷ [])

  -- The sum over constructors, ending in ⊥.
  shapeHLevel : ℕ → List (ℕ × Obligation) → List (ℕ × Obligation)
    → List ConstructorInfo → ℕ → R.Term
  shapeHLevel n index-obligations field-obligations constructors depth =
    go field-obligations constructors
    where
    go : List (ℕ × Obligation) → List ConstructorInfo → R.Term
    go obligations [] = emptyHLevel n
    go obligations (info ∷ infos) =
      let here = List.length (ordinaryBinders (info .arguments)) in
      R.def (quote isOfHLevel⊎)
        ( hLevel n
        v∷ payloadHLevel n index-obligations (List.take here obligations)
             depth
        v∷ go (List.drop here obligations) infos
        v∷ [])

  declareHLevel : R.Name → ℕ → Form → R.Name → R.Name → Context
    → List ConstructorInfo → R.TC Unit
  declareHLevel name n form data-name iso-name ctx constructors =
    indexObligations data-name form ctx >>= λ index-obligations →
    fieldObligations data-name form ctx (indexCount ctx) constructors
      >>= λ field-obligations →
    let obligations = index-obligations ++ field-obligations
        number-of-fields = List.length field-obligations
        number-of-obligations = indexCount ctx + number-of-fields
        -- Where each obligation sits in the clause telescope: the field
        -- obligations are innermost, the index obligations directly above.
        field-bases = List.map2 _,_
          (parameterIndices number-of-fields zero) field-obligations
        index-bases = List.map2 _,_
          (parameterIndices (indexCount ctx) number-of-fields)
          index-obligations
        obligation-binders = List.map obligation-binder obligations
        conclusion =
          form (R.def data-name (applyArguments ctx number-of-obligations))
        body = R.def (quote isOfHLevelRetractFromIso)
          ( hLevel (suc (suc n))
          v∷ R.def iso-name []
          v∷ R.def (quote isOfHLevelSuc-IW)
               ( hLevel (suc n)
               v∷ R.lam R.visible (R.abs "x"
                    (shapeHLevel n index-bases field-bases constructors 1))
               v∷ indexBundle ctx number-of-obligations
               v∷ [])
          v∷ [])
    in
    R.declareDef (varg name)
      (hiddenPi data-binders (telescopePi obligation-binders conclusion)) >>
    R.defineFun name
      (R.clause
        (hiddenTelescope data-binders ++ unknownTelescope obligation-binders)
        (hiddenPatterns data-binders number-of-obligations
          ++ parameterPatterns obligation-binders zero)
        body ∷ [])
    where
    data-binders = ctx .parameters ++ ctx .index-binders

  declareDataHLevel : R.Name → ℕ → Form → R.Name → R.Name → R.TC Unit
  declareDataHLevel name n form data-name iso-name =
    inspectDataWith zero data-name >>= λ where
    (parameters , index-binders , level , constructors) →
      declareHLevel name n form data-name iso-name
        (context parameters index-binders) constructors

-- Declare an IW representation and its isomorphism using stable names chosen
-- by the caller.
--
--   unquoteDecl TreeShape TreePosition TreeIW TreeIsoIW =
--     declareDataIsoIW'
--       TreeShape TreePosition TreeIW TreeIsoIW (quote Tree)
--
-- The shape, position and IW definitions take the data type's parameters with
-- the visibility they were declared with, so for `List (A : Type ℓ)` one gets
-- `ListShape : {ℓ : Level} → Type ℓ → Unit → Type ℓ`.  The isomorphism takes
-- them implicitly, as `{ℓ : Level} {A : Type ℓ} → Iso (List A) (ListIW A)`.
--
-- The shape and position take the bundled index after the parameters, while
-- the IW type and the isomorphism take the indices separately, so
-- `Vec (A : Type) : ℕ → Type` gives
--
--   VecShape : Type → Σ[ _ ∈ ℕ ] Unit → Type
--   VecIW    : Type → ℕ → Type
--   VecIsoIW : {A : Type} {x : ℕ} → Iso (Vec A x) (VecIW A x)
declareDataIsoIW' : R.Name → R.Name → R.Name → R.Name → R.Name → R.TC Unit
declareDataIsoIW' shape-name position-name iw-name iso-name data-name =
  inspectData data-name >>= λ where
  (parameters , index-binders , level , constructors) →
    let ctx = context parameters index-binders in
    declareRepresentation shape-name position-name iw-name
      ctx level constructors >>
    declareConversions data-name iw-name ctx constructors >>= λ where
    (encode-name , decode-name , sec-name , ret-name) →
      defineIso iso-name data-name iw-name ctx
        encode-name decode-name sec-name ret-name

-- Main entry point, analogous to `declareRecordIsoΣ`:
--
--   unquoteDecl TreeIsoIW = declareDataIsoIW TreeIsoIW (quote Tree)
--
-- Fresh auxiliary names are generated for the shape, positions, IW type, and
-- the four structurally recursive conversion functions.
declareDataIsoIW : R.Name → R.Name → R.TC Unit
declareDataIsoIW iso-name data-name =
  R.freshName "IWShape" >>= λ shape-name →
  R.freshName "IWPosition" >>= λ position-name →
  R.freshName "IWTree" >>= λ iw-name →
  declareDataIsoIW' shape-name position-name iw-name iso-name data-name

-- Derive `isOfHLevel (2 + n)` for a data type from the h-levels of its
-- constructor fields, and of its indices when it has any.  The generated
-- definition takes the parameters and indices implicitly, then one obligation
-- per index, then one per ordinary field in constructor order, each
-- abstracted over the earlier indices or fields its type mentions:
--
--   unquoteDecl isSetTm = declareDataIsSet isSetTm (quote Tm)
--
--   isSetTm : {ℓ : Level} {Σ : Sig ℓ} {Γ : ℕ}
--           → isSet (Var Γ) → isSet (Sig.fun-symbol Σ) → isSet (Tm Σ Γ)
--
-- 2 is the least level a sum can be shown to have, so `n` counts up from
-- there.  Obligations are not deduplicated: two fields of the same type are
-- two arguments, so that each argument's position can be read off the data
-- declaration.
declareDataIsOfHLevel : R.Name → ℕ → R.Name → R.TC Unit
declareDataIsOfHLevel name n data-name =
  R.freshName "IWShape" >>= λ shape-name →
  R.freshName "IWPosition" >>= λ position-name →
  R.freshName "IWTree" >>= λ iw-name →
  R.freshName "IWIso" >>= λ iso-name →
  declareDataIsoIW' shape-name position-name iw-name iso-name data-name >>
  declareDataHLevel name n (isOfHLevelForm (suc (suc n))) data-name iso-name

-- The n = 0 case, stated as `isSet` rather than `isOfHLevel 2`.
declareDataIsSet : R.Name → R.Name → R.TC Unit
declareDataIsSet name data-name =
  R.freshName "IWShape" >>= λ shape-name →
  R.freshName "IWPosition" >>= λ position-name →
  R.freshName "IWTree" >>= λ iw-name →
  R.freshName "IWIso" >>= λ iso-name →
  declareDataIsoIW' shape-name position-name iw-name iso-name data-name >>
  declareDataHLevel name zero isSetForm data-name iso-name

-- Variants reusing an `Iso` already declared by `declareDataIsoIW`, so that
-- the representation is not generated twice.
declareDataIsOfHLevel' : R.Name → ℕ → R.Name → R.Name → R.TC Unit
declareDataIsOfHLevel' name n data-name iso-name =
  declareDataHLevel name n (isOfHLevelForm (suc (suc n))) data-name iso-name

declareDataIsSet' : R.Name → R.Name → R.Name → R.TC Unit
declareDataIsSet' name data-name iso-name =
  declareDataHLevel name zero isSetForm data-name iso-name

--------------------------------------------------------------------------------
-- Examples
--
-- Two worked examples; the test suite is `Cubical.Reflection.DataEquiv.Tests`.
--------------------------------------------------------------------------------

private
  module Examples where
    -- Ordinary arguments may be interleaved with direct and function-valued
    -- recursive arguments.
    data Tree : Type where
      leaf : Bool → Tree
      fork : (choice : Bool) → Tree → (Bool → Tree) → Tree

    unquoteDecl TreeShape TreePosition TreeIW TreeIsoIW =
      declareDataIsoIW' TreeShape TreePosition TreeIW TreeIsoIW (quote Tree)

    _ : ∀ {x} → TreeShape x
      ≡ ((Σ[ _ ∈ Bool ] Eq._≡_ tt x) ⊎ ((Σ[ _ ∈ Bool ] Eq._≡_ tt x) ⊎ ⊥))
    _ = refl

    _ : ∀ {x} choice (p : Eq._≡_ tt x)
      → TreePosition x (inr (inl (choice , p)))
      ≡ (Lift ℓ-zero Unit
        ⊎ (Lift ℓ-zero (Σ[ _ ∈ Bool ] Unit) ⊎ Lift ℓ-zero ⊥))
    _ = λ _ _ → refl

    _ : Iso.inv TreeIsoIW (Iso.fun TreeIsoIW (fork true (leaf false) leaf))
      ≡ fork true (leaf false) leaf
    _ = refl

    unquoteDecl isSetTree =
      declareDataIsSet' isSetTree (quote Tree) (quote TreeIsoIW)

    _ : isSet Bool → isSet Bool → isSet Tree
    _ = isSetTree

    -- An indexed type has its indices Forded into the shape, with the
    -- inductive equality, so the round trips still hold by `refl`.
    data Sized (A : Type) : ℕ → Type where
      snil : Sized A zero
      scons : {n : ℕ} → A → Sized A n → Sized A (suc n)

    unquoteDecl SizedShape SizedPosition SizedIW SizedIsoIW =
      declareDataIsoIW' SizedShape SizedPosition SizedIW SizedIsoIW
        (quote Sized)

    _ : ∀ {A : Type} {x : Σ[ _ ∈ ℕ ] Unit} → SizedShape A x
      ≡ (Eq._≡_ (zero , tt) x
        ⊎ ((Σ[ n ∈ ℕ ] Σ[ _ ∈ A ] Eq._≡_ (suc n , tt) x) ⊎ ⊥))
    _ = refl

    _ : Iso.inv SizedIsoIW (Iso.fun SizedIsoIW (scons true snil))
      ≡ scons true snil
    _ = refl

    -- One obligation per index and per ordinary field; `scons`'s `A` field
    -- does not depend on its `n`, so its obligation is a plain `isSet A`.
    unquoteDecl isSetSized =
      declareDataIsSet' isSetSized (quote Sized) (quote SizedIsoIW)

    _ : ∀ {A : Type} {n : ℕ} → isSet ℕ → isSet ℕ → isSet A → isSet (Sized A n)
    _ = isSetSized
