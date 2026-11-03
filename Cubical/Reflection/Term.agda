{-

Utilities for reflection macros that build types and definitions with
binders, shared by `Cubical.Reflection.DataEquiv` and
`Cubical.Reflection.RecordEquiv.More`.

The pieces are:

- `Binder`, a named `Arg Type`, which keeps a binder's visibility and
  modality together with its type so that a telescope read off a definition
  can be re-emitted faithfully;

- a single traversal of reflected syntax parameterized over what happens at a
  variable, from which weakening, shifting, renaming, strengthening,
  substitution and a free-variable test are derived.  Pattern-matching
  lambdas and clause telescopes are traversed too, so no term is ever left
  behind as `unknown`;

- `telescopeView`, the pi telescope of a type with each codomain reduced to
  weak head normal form, so that an alias for a function type is seen
  through;

- builders for right-nested `Σ`s and sums, tuples and their patterns, and for
  abstracting a term over a telescope or applying a definition to one, in
  the de Bruijn discipline where the telescope is bound outermost.

Everything that inspects a type runs inside the context of the binders it has
walked past, so that terms can be reduced where they live; only the results
are brought back out, as data.

-}
module Cubical.Reflection.Term where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Bool.Base
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base as List
open import Cubical.Data.List.More
open import Cubical.Data.Maybe.Base as Maybe
open import Cubical.Data.Nat.Base
open import Cubical.Data.Sigma.Base
open import Cubical.Data.Sum.Base
open import Cubical.Data.Unit.Base

import Agda.Builtin.Reflection as R
open import Agda.Builtin.Char using (Char; primCharEquality)
open import Agda.Builtin.String
  using (String; primStringToList; primStringFromList)
open import Cubical.Reflection.Base

--------------------------------------------------------------------------------
-- Reflection
--------------------------------------------------------------------------------

traverseTC : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'}
  → (A → R.TC B) → List A → R.TC (List B)
traverseTC f [] = R.returnTC []
traverseTC f (x ∷ xs) =
  f x >>= λ y → traverseTC f xs >>= λ ys → R.returnTC (y ∷ ys)

--------------------------------------------------------------------------------
-- Binders
--------------------------------------------------------------------------------

record Binder : Type where
  constructor binder
  field
    name : String
    argument : R.Arg R.Type

open Binder public

binderType : Binder → R.Term
binderType (binder name (R.arg info type)) = type

binderInfo : Binder → R.ArgInfo
binderInfo (binder name (R.arg info type)) = info

isVisible : R.ArgInfo → Bool
isVisible (R.arg-info R.visible _) = true
isVisible _ = false

isInstance : R.ArgInfo → Bool
isInstance (R.arg-info R.instance′ _) = true
isInstance _ = false

isIrrelevant : R.ArgInfo → Bool
isIrrelevant (R.arg-info _ (R.modality R.irrelevant _)) = true
isIrrelevant _ = false

-- The same binder made hidden; its modality is kept.
hideInfo : R.ArgInfo → R.ArgInfo
hideInfo (R.arg-info _ m) = R.arg-info R.hidden m

hiddenInfo : R.ArgInfo
hiddenInfo = R.arg-info R.hidden (R.modality R.relevant R.quantity-ω)

hide : List Binder → List Binder
hide = List.map λ where
  (binder name (R.arg info type)) → binder name (R.arg (hideInfo info) type)

takeBinders : ℕ → List Binder → List Binder
takeBinders zero binders = []
takeBinders (suc n) [] = []
takeBinders (suc n) (b ∷ binders) = b ∷ takeBinders n binders

dropBinders : ℕ → List Binder → List Binder
dropBinders zero binders = binders
dropBinders (suc n) [] = []
dropBinders (suc n) (b ∷ binders) = dropBinders n binders

visibleTerms : List (R.Arg R.Term) → List R.Term
visibleTerms = List.filterMap λ where
  (R.arg info term) → if isVisible info then just term else nothing

hiddenTerms : List (R.Arg R.Term) → List R.Term
hiddenTerms = List.filterMap λ where
  (R.arg info term) → if isVisible info then nothing else just term

takeTerms : ℕ → List (R.Arg R.Term) → List R.Term
takeTerms zero arguments = []
takeTerms (suc n) [] = []
takeTerms (suc n) (R.arg info term ∷ arguments) =
  term ∷ takeTerms n arguments

dropTerms : ℕ → List (R.Arg R.Term) → List R.Term
dropTerms zero arguments =
  List.map (λ { (R.arg info term) → term }) arguments
dropTerms (suc n) [] = []
dropTerms (suc n) (a ∷ arguments) = dropTerms n arguments

--------------------------------------------------------------------------------
-- Variables
--
-- One traversal serves every operation on de Bruijn indices.  It is written
-- against an applicative `M`: the identity for the total ones, weakening and
-- shifting, and `Maybe` for renaming, strengthening and substitution, which
-- fail on a variable that has no image.
--------------------------------------------------------------------------------

record Traversal (M : Type → Type) : Type₁ where
  constructor traversal
  field
    pure : ∀ {A : Type} → A → M A
    ap : ∀ {A B : Type} → M (A → B) → M A → M B

identityTraversal : Traversal (λ A → A)
identityTraversal = traversal (λ a → a) (λ f a → f a)

maybeTraversal : Traversal Maybe
maybeTraversal = traversal just ap
  where
  ap : ∀ {A B : Type} → Maybe (A → B) → Maybe A → Maybe B
  ap (just f) (just a) = just (f a)
  ap _ _ = nothing

-- Apply a term to further arguments.  A neutral term takes them onto its
-- spine; anything else would need a substitution to apply, and is not
-- produced by the operations below, which only ever put variables and
-- applied definitions in place of variables.
apply : R.Term → List (R.Arg R.Term) → R.Term
apply t [] = t
apply (R.var x as) as' = R.var x (as ++ as')
apply (R.def f as) as' = R.def f (as ++ as')
apply (R.con c as) as' = R.con c (as ++ as')
apply (R.meta m as) as' = R.meta m (as ++ as')
apply (R.pat-lam cs as) as' = R.pat-lam cs (as ++ as')
apply t as' = R.unknown

-- `at depth x` is the term standing for variable `x` met under `depth`
-- binders; the variable's own arguments are appended to it.
module Map {M : Type → Type} (T : Traversal M) (at : ℕ → ℕ → M R.Term) where
  open Traversal T

  infixl 4 _<*>_ _<$>_

  _<*>_ : ∀ {A B : Type} → M (A → B) → M A → M B
  _<*>_ = ap

  _<$>_ : ∀ {A B : Type} → (A → B) → M A → M B
  f <$> x = pure f <*> x

  term : ℕ → R.Term → M R.Term
  args : ℕ → List (R.Arg R.Term) → M (List (R.Arg R.Term))
  arg : ℕ → R.Arg R.Term → M (R.Arg R.Term)
  abs : ℕ → R.Abs R.Term → M (R.Abs R.Term)
  sort : ℕ → R.Sort → M R.Sort
  clauses : ℕ → List R.Clause → M (List R.Clause)
  clause : ℕ → R.Clause → M R.Clause
  telescope : ℕ → R.Telescope → M R.Telescope
  patterns : ℕ → List (R.Arg R.Pattern) → M (List (R.Arg R.Pattern))
  pat : ℕ → R.Pattern → M R.Pattern

  {-# TERMINATING #-}
  term depth (R.var x as) = apply <$> at depth x <*> args depth as
  term depth (R.con c as) = R.con c <$> args depth as
  term depth (R.def f as) = R.def f <$> args depth as
  term depth (R.meta m as) = R.meta m <$> args depth as
  term depth (R.lam visibility body) = R.lam visibility <$> abs depth body
  term depth (R.pi domain codomain) =
    R.pi <$> arg depth domain <*> abs depth codomain
  term depth (R.agda-sort s) = R.agda-sort <$> sort depth s
  term depth (R.lit literal) = pure (R.lit literal)
  term depth R.unknown = pure R.unknown
  term depth (R.pat-lam cs as) =
    R.pat-lam <$> clauses depth cs <*> args depth as

  args depth [] = pure []
  args depth (a ∷ as) = _∷_ <$> arg depth a <*> args depth as

  arg depth (R.arg info t) = R.arg info <$> term depth t

  abs depth (R.abs name body) = R.abs name <$> term (suc depth) body

  sort depth (R.set level) = R.set <$> term depth level
  sort depth (R.prop level) = R.prop <$> term depth level
  sort depth s = pure s

  clauses depth [] = pure []
  clauses depth (c ∷ cs) = _∷_ <$> clause depth c <*> clauses depth cs

  -- Pattern variables index the clause's telescope, not the context, so
  -- only dot patterns and the body are under the telescope's binders.
  clause depth (R.clause tel ps body) =
    let bound = depth + List.length tel in
    R.clause <$> telescope depth tel <*> patterns bound ps <*> term bound body
  clause depth (R.absurd-clause tel ps) =
    R.absurd-clause <$> telescope depth tel
      <*> patterns (depth + List.length tel) ps

  telescope depth [] = pure []
  telescope depth ((name , a) ∷ tel) =
    (λ a' tel' → (name , a') ∷ tel') <$> arg depth a
      <*> telescope (suc depth) tel

  patterns depth [] = pure []
  patterns depth (R.arg info p ∷ ps) =
    (λ p' ps' → R.arg info p' ∷ ps') <$> pat depth p <*> patterns depth ps

  pat depth (R.con c ps) = R.con c <$> patterns depth ps
  pat depth (R.dot t) = R.dot <$> term depth t
  pat depth p = pure p

-- The traversal for an operation that sends variables to variables.
mapVariables : ∀ {M : Type → Type} (T : Traversal M)
  → (ℕ → ℕ → M ℕ) → ℕ → R.Term → M R.Term
mapVariables T at = Map.term T λ depth x →
  Traversal.ap T (Traversal.pure T (λ y → R.var y [])) (at depth x)

-- Variables above `depth + cut` move up by `by`; the innermost `cut` stay.
shiftAbove : ℕ → ℕ → R.Term → R.Term
shiftAbove cut by = mapVariables identityTraversal at zero
  where
  at : ℕ → ℕ → ℕ
  at depth x = if x <ᵇ depth + cut then x else (by + x)

weaken : ℕ → R.Term → R.Term
weaken = shiftAbove zero

-- Variables are looked up in `ρ`, the image of the innermost first; one with
-- no image, or beyond `ρ`, fails.  Starting at `depth` renames a term that
-- already sits under `depth` binders of its own.
renameAt : List (Maybe ℕ) → ℕ → R.Term → Maybe R.Term
renameAt ρ = mapVariables maybeTraversal at
  where
  at : ℕ → ℕ → Maybe ℕ
  at depth x with x <ᵇ depth
  ... | true = just x
  ... | false =
    Maybe.rec nothing (Maybe.map-Maybe (depth +_)) (lookupMaybe (x ∸ depth) ρ)

rename : List (Maybe ℕ) → R.Term → Maybe R.Term
rename ρ = renameAt ρ zero

-- Drop the innermost `n` variables, failing if the term uses one.
strengthen : ℕ → R.Term → Maybe R.Term
strengthen n = mapVariables maybeTraversal at zero
  where
  at : ℕ → ℕ → Maybe ℕ
  at depth x with x <ᵇ depth | x <ᵇ depth + n
  ... | true | _ = just x
  ... | false | true = nothing
  ... | false | false = just (x ∸ n)

-- Whether the free variable `k` occurs.
mentions : ℕ → R.Term → Bool
mentions k t =
  Maybe.rec true (λ _ → false) (mapVariables maybeTraversal at zero t)
  where
  at : ℕ → ℕ → Maybe ℕ
  at depth x = if x ≡ᵇ depth + k then nothing else just x

-- Variables are replaced by the terms in `σ`, the image of the innermost
-- first, each stated in the context outside the term; one with no image, or
-- beyond `σ`, fails.
substitute : List (Maybe R.Term) → R.Term → Maybe R.Term
substitute σ = Map.term maybeTraversal at zero
  where
  at : ℕ → ℕ → Maybe R.Term
  at depth x with x <ᵇ depth
  ... | true = just (R.var x [])
  ... | false =
    Maybe.rec nothing (Maybe.map-Maybe (weaken depth))
      (lookupMaybe (x ∸ depth) σ)

-- The `j`th binder of a telescope sits under the `j` before it, so moving a
-- telescope past `by` binders shifts its `j`th type above `cut + j`.
shiftTelescope : ℕ → ℕ → List Binder → List Binder
shiftTelescope cut by = go zero
  where
  go : ℕ → List Binder → List Binder
  go j [] = []
  go j (binder name (R.arg info type) ∷ binders) =
    binder name (R.arg info (shiftAbove (cut + j) by type)) ∷ go (suc j) binders

raiseRenaming : List (Maybe ℕ) → List (Maybe ℕ)
raiseRenaming = List.map (Maybe.map-Maybe suc)

-- The `n` innermost variables renamed to themselves, offset by `offset`.
identityRenaming : ℕ → ℕ → List (Maybe ℕ)
identityRenaming offset zero = []
identityRenaming offset (suc n) =
  just offset ∷ raiseRenaming (identityRenaming offset n)

--------------------------------------------------------------------------------
-- Names
--------------------------------------------------------------------------------

-- The last component of a qualified name, for naming binders after it.
baseName : R.Name → String
baseName name =
  primStringFromList
    (List.rev (untilDot (List.rev (primStringToList (R.primShowQName name)))))
  where
  untilDot : List Char → List Char
  untilDot [] = []
  untilDot (c ∷ cs) = if primCharEquality c '.' then [] else c ∷ untilDot cs

containsName : R.Name → R.Term → Bool
containsNameArgs : R.Name → List (R.Arg R.Term) → Bool
containsNameArg : R.Name → R.Arg R.Term → Bool
containsNameAbs : R.Name → R.Abs R.Term → Bool
containsNameSort : R.Name → R.Sort → Bool

{-# TERMINATING #-}
containsName name (R.var x args) = containsNameArgs name args
containsName name (R.con c args) = containsNameArgs name args
containsName name (R.def f args) =
  R.primQNameEquality name f or containsNameArgs name args
containsName name (R.meta m args) = containsNameArgs name args
containsName name (R.lam v body) = containsNameAbs name body
containsName name (R.pi domain codomain) =
  containsNameArg name domain or containsNameAbs name codomain
containsName name (R.agda-sort sort) = containsNameSort name sort
containsName name (R.lit literal) = false
containsName name R.unknown = false
containsName name (R.pat-lam clauses args) = true

containsNameArgs name = any (containsNameArg name)

containsNameArg name (R.arg info term) = containsName name term

containsNameAbs name (R.abs binder-name body) = containsName name body

containsNameSort name (R.set level) = containsName name level
containsNameSort name (R.prop level) = containsName name level
containsNameSort name (R.lit n) = false
containsNameSort name (R.propLit n) = false
containsNameSort name (R.inf n) = false
containsNameSort name R.unknown = false

--------------------------------------------------------------------------------
-- Telescopes
--------------------------------------------------------------------------------

-- The pi telescope of a type, each binder's domain as written but every
-- codomain reduced to weak head normal form, so that an alias for a function
-- type is seen through; the result is returned in whnf as well.  The walk
-- recurses on the codomain of a reduced type, which the termination checker
-- cannot see is smaller; a type's spine is finite.
{-# TERMINATING #-}
telescopeView : R.Term → R.TC (Σ[ binders ∈ List Binder ] R.Term)
telescopeView type = R.reduce type >>= λ where
  (R.pi argument (R.abs name body)) →
    R.extendContext name argument (telescopeView body) >>= λ where
    (binders , result) →
      R.returnTC (binder name argument ∷ binders , result)
  result → R.returnTC ([] , result)

-- Run an action in the context extended by a telescope.  A term it returns
-- is over that context, so it is only meaningful under `telescopePi`.
inParameters : ∀ {ℓ} {A : Type ℓ} → List Binder → R.TC A → R.TC A
inParameters [] action = action
inParameters (binder name argument ∷ parameters) action =
  R.extendContext name argument (inParameters parameters action)

--------------------------------------------------------------------------------
-- Building terms
--------------------------------------------------------------------------------

-- `Σ[ x₁ ∈ A₁ ] … Σ[ xₙ ∈ Aₙ ] last`.
nestedΣ : List Binder → R.Term → R.Term
nestedΣ [] last = last
nestedΣ (binder name (R.arg info type) ∷ binders) last =
  R.def (quote Σ)
    (type v∷ R.lam R.visible (R.abs name (nestedΣ binders last)) v∷ [])

-- `A₁ ⊎ (… ⊎ (Aₙ ⊎ last))`.
nested⊎ : List R.Term → R.Term → R.Term
nested⊎ [] last = last
nested⊎ (type ∷ types) last =
  R.def (quote _⊎_) (type v∷ nested⊎ types last v∷ [])

tupleTerm : List R.Term → R.Term → R.Term
tupleTerm [] last = last
tupleTerm (term ∷ terms) last =
  R.con (quote _,_) (term v∷ tupleTerm terms last v∷ [])

tuplePattern : List R.Pattern → R.Pattern → R.Pattern
tuplePattern [] last = last
tuplePattern (p ∷ patterns) last =
  R.con (quote _,_) (varg p ∷ varg (tuplePattern patterns last) ∷ [])

-- The `i`th summand of a right-nested sum: `inr (… (inr (inl payload)))`.
tagTerm : ℕ → R.Term → R.Term
tagTerm zero payload = R.con (quote inl) (payload v∷ [])
tagTerm (suc i) payload = R.con (quote inr) (tagTerm i payload v∷ [])

tagPattern : ℕ → R.Pattern → R.Pattern
tagPattern zero payload = R.con (quote inl) (varg payload ∷ [])
tagPattern (suc i) payload =
  R.con (quote inr) (varg (tagPattern i payload) ∷ [])

-- The terminator of a sum with `n` summands: `inr (… (inr p))`, for `p` a
-- pattern at the empty type.
endPattern : ℕ → R.Pattern → R.Pattern
endPattern zero p = p
endPattern (suc n) p = R.con (quote inr) (varg (endPattern n p) ∷ [])

unitType : R.Term
unitType = R.def (quote Unit) []

unitTerm : R.Term
unitTerm = R.con (quote tt) []

-- `Unit` has η, so its inhabitant is forced: a dot pattern, which binds
-- nothing.  A constructor pattern for it would be a record pattern, which
-- Agda expands and, for a record with no fields, misaligns with the clause's
-- telescope.
unitPattern : R.Pattern
unitPattern = R.dot unitTerm

emptyType : R.Term
emptyType = R.def (quote ⊥) []

liftTerm : R.Term → R.Term
liftTerm term = R.con (quote lift) (term v∷ [])

liftPattern : R.Pattern → R.Pattern
liftPattern p = R.con (quote lift) (varg p ∷ [])

liftType : R.Term → R.Term → R.Term
liftType level type = R.def (quote Lift) (level v∷ type v∷ [])

-- `xₙ₋₁ ∷ … ∷ x₀ ∷ []`, the `n` innermost variables, outermost first.
variableTerms : ℕ → List R.Term
variableTerms zero = []
variableTerms (suc n) = R.var n [] ∷ variableTerms n

variablePatterns : ℕ → List R.Pattern
variablePatterns n = List.map R.var (List.rev (range n))

-- Clause telescopes with the binders' visibility and modality but no types,
-- which are recovered when the clause is checked.
unknownTelescope : List Binder → R.Telescope
unknownTelescope = List.map λ argument →
  argument .name , R.arg (binderInfo argument) R.unknown

visibleTelescope : List Binder → R.Telescope
visibleTelescope = List.map λ argument → argument .name , varg R.unknown

hiddenTelescope : List Binder → R.Telescope
hiddenTelescope = unknownTelescope ∘ hide

-- A telescope bound outermost receives the highest de Bruijn indices, so the
-- arithmetic for binders after it is unaffected by its presence.  `offset`
-- is the number of binders bound after it in the current context.
parameterIndices : ℕ → ℕ → List ℕ
parameterIndices number-of-parameters offset =
  List.map (offset +_) (List.rev (range number-of-parameters))

parameterArguments : List Binder → ℕ → List (R.Arg R.Term)
parameterArguments parameters offset =
  List.map2 (λ parameter index → R.arg (binderInfo parameter) (v index))
    parameters
    (parameterIndices (List.length parameters) offset)

parameterPatterns : List Binder → ℕ → List (R.Arg R.Pattern)
parameterPatterns parameters offset =
  List.map2 (λ parameter index → R.arg (binderInfo parameter) (R.var index))
    parameters
    (parameterIndices (List.length parameters) offset)

hiddenPatterns : List Binder → ℕ → List (R.Arg R.Pattern)
hiddenPatterns parameters = parameterPatterns (hide parameters)

-- `(x : A) → … → body`, reusing the telescope's own binders.
telescopePi : List Binder → R.Term → R.Term
telescopePi [] body = body
telescopePi (binder name argument ∷ parameters) body =
  R.pi argument (R.abs name (telescopePi parameters body))

hiddenPi : List Binder → R.Term → R.Term
hiddenPi = telescopePi ∘ hide

applied : R.Name → List Binder → ℕ → R.Term
applied name parameters offset =
  R.def name (parameterArguments parameters offset)

-- `λ x₁ … xₙ → body`, visible, named after the telescope.
lambdas : List Binder → R.Term → R.Term
lambdas [] body = body
lambdas (binder name (R.arg info type) ∷ domains) body =
  R.lam R.visible (R.abs name (lambdas domains body))

-- Variable `index` applied to `terms`, with the telescope's visibilities.
applyVariable : ℕ → List Binder → List R.Term → R.Term
applyVariable index domains terms =
  R.var index
    (List.map2 (λ domain term → R.arg (binderInfo domain) term) domains terms)

--------------------------------------------------------------------------------
-- Errors
--------------------------------------------------------------------------------

commaNames : List String → List R.ErrorPart
commaNames [] = []
commaNames (name ∷ []) = R.strErr name ∷ []
commaNames (name ∷ names) =
  R.strErr name ∷ R.strErr ", " ∷ commaNames names

commaConstructors : List R.Name → List R.ErrorPart
commaConstructors [] = []
commaConstructors (c ∷ []) = R.nameErr c ∷ []
commaConstructors (c ∷ cs) =
  R.nameErr c ∷ R.strErr ", " ∷ commaConstructors cs
