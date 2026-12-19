{-

Reflection macros deriving the eliminator and the recursor of an inductive
family, higher inductive or not, and the induction principle for a
propositional motive.

For a family `D` with parameters `Γ` and indices `Δ`, `declareDataElim`
declares

    elim : {Γ} {ℓ : Level} (P : ∀ {Δ} → D Γ Δ → Type ℓ)
         → (m₁ : M₁) … (mₙ : Mₙ)
         → ∀ {Δ} (d : D Γ Δ) → P d

with one method `mᵢ` per constructor `cᵢ`.  A method binds the constructor's
arguments as the constructor does, with their names and visibility, and
directly after each recursive argument `r : (xs : As) → D Γ Δ'` an
inductive hypothesis

    ih-r : (xs : As) → P (r xs)

What it concludes with depends on the constructor:

- for a point constructor, `P (cᵢ args)`;

- for a path constructor `cᵢ : (args) → lhs ≡ rhs`, a path over the motive,
  `PathP (λ i → P (cᵢ args i)) ⟦lhs⟧ ⟦rhs⟧`, where `⟦_⟧` is the endpoint
  read in the motive: each constructor replaced by its method, applied to
  its arguments and, at each recursive argument, to the reading of that
  argument, and each recursive argument of `cᵢ` replaced by its hypothesis.
  An endpoint must be built from arguments and the constructors whose
  methods come before `mᵢ`, which is the case when point constructors are
  declared first;

- for a truncation constructor `cᵢ : {args} → isSet (D Γ Δ')`, or `isProp`,
  that the motive has that h-level: `{args} (d : D Γ Δ') → isSet (P d)`.

The eliminator computes by matching on the constructor and applying its
method; at a path constructor it is further applied to the interval
variable, and at a truncation constructor the clause is
`isOfHLevel→isOfHLevelDep` of the method.

`declareDataRec` declares the recursor, whose motive `X : ∀ {Δ} → Type ℓ`
does not depend on the element; its methods are the eliminator's with `P _`
read as `X`.

`declareDataElimProp` declares the induction principle for a propositional
motive, with a proof that the motive is a proposition after it and a method
for each point constructor only: the path and truncation methods are
discharged by `isProp→PathP` and `isProp→isSet`.  It is defined through the
eliminator.

The level is a hidden argument after the parameters, so that the parameter
telescope is exactly the data type's.  The motive's index arguments are
hidden, since they are determined by the element.

Truncations above `isSet`, higher path constructors other than
truncations, instance and irrelevant binders, nested recursive occurrences,
non-uniform parameters and `--erasure` are rejected.

-}
module Cubical.Reflection.DataElim where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
  using (isOfHLevel; isOfHLevel→isOfHLevelDep)
open import Cubical.Data.Bool.Base
open import Cubical.Data.List.Base as List
open import Cubical.Data.List.More
open import Cubical.Data.Maybe.Base as Maybe
open import Cubical.Data.Nat.Base
open import Cubical.Data.Sigma.Base
open import Cubical.Data.Unit.Base

import Agda.Builtin.Reflection as R
open import Agda.Builtin.String using (String; primStringAppend)
open import Cubical.Reflection.Base
open import Cubical.Reflection.Term
open import Cubical.Reflection.Inductive

private
  -- How the motive, at de Bruijn index `P`, is applied to the indices and
  -- the element: to both for the eliminator, to the indices alone for the
  -- recursor.
  Apply : Type
  Apply = ℕ → List R.Term → R.Term → R.Term

  hiddenArguments : List R.Term → List (R.Arg R.Term)
  hiddenArguments = List.map (R.arg hiddenInfo)

  elimApply : Apply
  elimApply P is t = R.var P (hiddenArguments is ∷ʳ varg t)

  recApply : Apply
  recApply P is t = R.var P (hiddenArguments is)

  levelBinder : Binder
  levelBinder = binder "ℓ" (R.arg hiddenInfo (R.def (quote Level) []))

  -- The telescope entry for the variable an absurd pattern binds.
  impossible : R.Telescope
  impossible = ("impossible" , varg R.unknown) ∷ []

  intervalType : R.Term
  intervalType = R.def (quote I) []

  rawBinder : RawArgument → Binder
  rawBinder (raw-ordinary b) = b
  rawBinder (raw-recursive b domains result-indices) = b

  ihName : Binder → String
  ihName b = primStringAppend "ih-" (b .name)

  visibility : R.ArgInfo → R.Visibility
  visibility (R.arg-info v m) = v

  -- `isProp t`, `isSet t` or `isOfHLevel n t`.
  hLevelOf : ℕ → R.Term → R.Term
  hLevelOf (suc zero) t = R.def (quote isProp) (t v∷ [])
  hLevelOf (suc (suc zero)) t = R.def (quote isSet) (t v∷ [])
  hLevelOf n t = R.def (quote isOfHLevel) (R.lit (R.nat n) v∷ t v∷ [])

  -- The number of binders a constructor's method takes: its arguments and
  -- their hypotheses.
  methodBinders : List RawArgument → ℕ
  methodBinders [] = zero
  methodBinders (raw-ordinary _ ∷ arguments) = suc (methodBinders arguments)
  methodBinders (raw-recursive _ _ _ ∷ arguments) =
    suc (suc (methodBinders arguments))

  -- Lambdas binding a method's arguments and hypotheses, named as in the
  -- method's type, around `body`.
  methodLambdas : List RawArgument → R.Term → R.Term
  methodLambdas [] body = body
  methodLambdas (raw-ordinary b ∷ arguments) body =
    R.lam (visibility (binderInfo b))
      (R.abs (b .name) (methodLambdas arguments body))
  methodLambdas (raw-recursive b _ _ ∷ arguments) body =
    R.lam (visibility (binderInfo b))
      (R.abs (b .name)
        (R.lam R.visible (R.abs (ihName b) (methodLambdas arguments body))))

  -- The variables of a method's arguments, not its hypotheses, in a
  -- context with `offset` binders after the method's `t` binders.
  methodArgumentVariables : ℕ → ℕ → List RawArgument → List (R.Arg R.Term)
  methodArgumentVariables offset t = go zero
    where
    go : ℕ → List RawArgument → List (R.Arg R.Term)
    go position [] = []
    go position (raw-ordinary b ∷ arguments) =
      R.arg (binderInfo b) (v (offset + (t ∸ suc position)))
        ∷ go (suc position) arguments
    go position (raw-recursive b _ _ ∷ arguments) =
      R.arg (binderInfo b) (v (offset + (t ∸ suc position)))
        ∷ go (suc (suc position)) arguments

  isPoint : RawConstructor → Bool
  isPoint raw with raw .raw-result
  ... | point _ = true
  ... | _ = false

  isPath : RawResult → Bool
  isPath (path _ _ _) = true
  isPath _ = false

  -- Everything is stated in the context `parameters, ℓ, P, …`; `since-P`
  -- counts the binders bound after `P`, so the motive is variable `since-P`.

  -- The motive's type, in the context `parameters, ℓ`: the indices, the
  -- element for the eliminator, and `Type ℓ`.
  motiveType : Bool → R.Name → List Binder → List Binder → R.Term
  motiveType dependent data-name parameters index-binders =
    telescopePi (hide (shiftTelescope zero 1 index-binders))
      (if dependent
       then R.pi (varg element) (R.abs "_" (sort (suc k)))
       else sort k)
    where
    k = List.length index-binders

    element : R.Term
    element = R.def data-name
      (parameterArguments parameters (suc k)
        ++ parameterArguments index-binders zero)

    sort : ℕ → R.Term
    sort ℓ = R.agda-sort (R.set (v ℓ))

  --------------------------------------------------------------------------
  -- Method types
  --------------------------------------------------------------------------

  -- What a method's type is built from: the family, its constructors, and
  -- for each constructor whose method is already bound, that method's
  -- position after `P`.
  record Setting : Type where
    constructor setting
    field
      dependent : Bool
      motive : Apply
      data-name : R.Name
      parameters : List Binder
      index-binders : List Binder
      number-of-ambient : ℕ
      constructors : List RawConstructor
      bound : R.Name → Maybe ℕ

  open Setting

  -- With the arguments and hypotheses all bound, `ρ` renaming the
  -- constructor's context into the method's and `since-P` the binders
  -- after `P`: an endpoint read in the motive, under `depth` lambdas.
  module Read (S : Setting) (raw : RawConstructor)
    (ρ : List (Maybe ℕ)) (since-P : ℕ) where
    p = List.length (S .parameters)

    -- Whether the constructor's argument at raw index `x` is recursive,
    -- with its domains.
    recursiveAt : ℕ → Maybe (List Binder)
    recursiveAt x = Maybe.rec nothing kind
      (lookupMaybe x (List.rev (raw .raw-arguments)))
      where
      kind : RawArgument → Maybe (List Binder)
      kind (raw-ordinary _) = nothing
      kind (raw-recursive _ domains _) = just domains

    constructorAt : R.Name → Maybe (ℕ × RawConstructor)
    constructorAt c = go' (S .constructors)
      where
      go' : List RawConstructor → Maybe (ℕ × RawConstructor)
      go' [] = nothing
      go' (raw' ∷ raws) =
        if R.primQNameEquality c (raw' .raw-name)
        then Maybe.map-Maybe (_, raw') (S .bound c)
        else go' raws

    -- The hypothesis of the recursive argument at raw index `x`, which
    -- is bound directly after the argument itself.
    hypothesis : ℕ → Maybe ℕ
    hypothesis x =
      Maybe.rec nothing
        (λ _ → Maybe.rec nothing (Maybe.map-Maybe (_∸ 1)) (lookupMaybe x ρ))
        (recursiveAt x)

    renameArguments : ℕ → List (R.Arg R.Term) → Maybe (List (R.Arg R.Term))
    renameArguments depth = traverseMaybe λ where
      (R.arg info t) → Maybe.map-Maybe (R.arg info) (renameAt ρ depth t)

    read : ℕ → R.Term → Maybe R.Term
    readRecursive : ℕ → List Binder → R.Term → Maybe R.Term
    readArguments : ℕ → List RawArgument → List (R.Arg R.Term)
      → Maybe (List (R.Arg R.Term))

    {-# TERMINATING #-}
    read depth (R.var x as) with x <ᵇ depth
    ... | true = renameAt ρ depth (R.var x as)
    ... | false with hypothesis (x ∸ depth)
    ... | just ih =
      Maybe.map-Maybe (R.var (depth + ih)) (renameArguments depth as)
    ... | nothing = renameAt ρ depth (R.var x as)
    read depth (R.con c as) with constructorAt c
    ... | just (position , raw') =
      Maybe.map-Maybe (R.var (depth + (since-P ∸ suc position)))
        (readArguments depth (raw' .raw-arguments) (List.drop p as))
    ... | nothing = nothing
    read depth _ = nothing

    -- A term at a recursive position with the given domains: a lambda
    -- per domain around a reading, or a recursive argument's hypothesis,
    -- which is already a function over the domains.
    readRecursive depth [] t = read depth t
    readRecursive depth (d ∷ domains) (R.lam _ (R.abs name body)) =
      Maybe.map-Maybe (λ body' → R.lam R.visible (R.abs name body'))
        (readRecursive (suc depth) domains body)
    readRecursive depth domains (R.var x []) with x <ᵇ depth
    ... | false = Maybe.map-Maybe (λ ih → R.var (depth + ih) [])
      (hypothesis (x ∸ depth))
    ... | true = nothing
    readRecursive depth domains _ = nothing

    readArguments depth [] _ = just []
    readArguments depth (raw-ordinary b ∷ arguments) (R.arg info t ∷ ts) =
      Maybe.rec nothing
        (λ t' → Maybe.map-Maybe (R.arg info t' ∷_)
          (readArguments depth arguments ts))
        (renameAt ρ depth t)
    readArguments depth (raw-recursive b domains _ ∷ arguments)
      (R.arg info t ∷ ts) =
      Maybe.rec nothing
        (λ t' → Maybe.rec nothing
          (λ ih → Maybe.map-Maybe (λ rest → R.arg info t' ∷ varg ih ∷ rest)
            (readArguments depth arguments ts))
          (readRecursive depth domains t))
        (renameAt ρ depth t)
    readArguments depth _ _ = nothing

  -- The type of a constructor's method, in a context with `since-P₀`
  -- binders after `P`.  The constructor's arguments are in its own context,
  -- `parameters, arguments so far`, and are renamed into the method's as
  -- they are bound; a hypothesis is bound after each recursive argument,
  -- which the renaming skips over.
  methodType : Setting → ℕ → RawConstructor → Maybe R.Term
  methodType S since-P₀ raw = go ρ₀ since-P₀ (raw .raw-arguments)
    where
    p = List.length (S .parameters)
    a = List.length (raw .raw-arguments)
    binders = List.map rawBinder (raw .raw-arguments)

    ρ₀ : List (Maybe ℕ)
    ρ₀ = identityRenaming (suc (suc since-P₀)) p
      ++ identityRenaming (suc (suc since-P₀) + p) (S .number-of-ambient)

    -- `c {parameters} arguments`, in the constructor's context.
    constructed : R.Term
    constructed = R.con (raw .raw-name)
      (hiddenArguments (List.map v (parameterIndices p a))
        ++ parameterArguments binders zero)

    -- `D parameters indices`, in the constructor's context.
    family : List R.Term → R.Term
    family indices = R.def (S .data-name)
      (parameterArguments (S .parameters) a
        ++ List.map2 (λ b i → R.arg (binderInfo b) i) (S .index-binders)
             indices)

    renameDomains : List (Maybe ℕ) → ℕ → List Binder → Maybe (List Binder)
    renameDomains ρ depth [] = just []
    renameDomains ρ depth (binder name (R.arg info type) ∷ domains) =
      Maybe.rec nothing
        (λ type' → Maybe.map-Maybe (binder name (R.arg info type') ∷_)
          (renameDomains ρ (suc depth) domains))
        (renameAt ρ depth type)

    -- The conclusion, once every argument and hypothesis is bound.
    conclusion : List (Maybe ℕ) → ℕ → RawResult → Maybe R.Term
    conclusion ρ since-P (point indices) =
      Maybe.rec nothing
        (λ is → Maybe.map-Maybe (S .motive since-P is) (rename ρ constructed))
        (traverseMaybe (rename ρ) indices)
    conclusion ρ since-P (path indices lhs rhs) =
      let open Read S raw ρ since-P in
      Maybe.rec nothing
        (λ is → Maybe.rec nothing
          (λ constructed' → Maybe.rec nothing
            (λ lhs' → Maybe.map-Maybe
              (λ rhs' →
                R.def (quote PathP)
                  ( R.lam R.visible (R.abs "i"
                      (S .motive (suc since-P) is
                        (apply (weaken 1 constructed') (varg (v 0) ∷ []))))
                  v∷ lhs' v∷ rhs' v∷ []))
              (read zero rhs))
            (read zero lhs))
          (rename ρ constructed))
        (traverseMaybe (renameAt ρ 1) indices)
    conclusion ρ since-P (truncation n indices) =
      Maybe.rec nothing
        (λ is → Maybe.map-Maybe
          (λ family' →
            if S .dependent
            then R.pi (varg family') (R.abs "d"
              (hLevelOf n
                (S .motive (suc since-P) (List.map (weaken 1) is) (v 0))))
            else hLevelOf n (S .motive since-P is R.unknown))
          (rename ρ (family indices)))
        (traverseMaybe (rename ρ) indices)

    go : List (Maybe ℕ) → ℕ → List RawArgument → Maybe R.Term
    go ρ since-P [] = conclusion ρ since-P (raw .raw-result)
    go ρ since-P (raw-ordinary (binder name (R.arg info type)) ∷ arguments) =
      Maybe.rec nothing
        (λ type' → Maybe.map-Maybe
          (λ rest → R.pi (R.arg info type') (R.abs name rest))
          (go (just zero ∷ raiseRenaming ρ) (suc since-P) arguments))
        (rename ρ type)
    go ρ since-P
      (raw-recursive b@(binder name (R.arg info type)) domains result-indices
        ∷ arguments) =
      let number-of-domains = List.length domains
          -- The argument's domains and indices do not mention the argument
          -- itself, so they are renamed past its binder; the arguments
          -- after it may, so they are renamed past its binder and the
          -- hypothesis's with the argument at 1.
          ρ' = raiseRenaming ρ
      in
      Maybe.rec nothing
        (λ type' → Maybe.rec nothing
          (λ domains' → Maybe.rec nothing
            (λ result-indices' → Maybe.map-Maybe
              (λ rest →
                R.pi (R.arg info type') (R.abs name
                  (R.pi
                    (varg
                      (telescopePi domains'
                        (S .motive (suc since-P + number-of-domains)
                          result-indices'
                          (applyVariable number-of-domains domains
                            (variableTerms number-of-domains)))))
                    (R.abs (ihName b) rest))))
              (go (just 1 ∷ raiseRenaming ρ') (suc (suc since-P)) arguments))
            (traverseMaybe (renameAt ρ' number-of-domains) result-indices))
          (renameDomains ρ' zero domains))
        (rename ρ type)

  -- The methods of the given constructors, bound in order starting
  -- `since-P₀` binders after `P`.
  methodTypes : Setting → ℕ → List RawConstructor → R.TC (List Binder)
  methodTypes S since-P₀ [] = R.returnTC []
  methodTypes S since-P₀ (raw ∷ raws) =
    Maybe.rec
      (R.typeError
        (R.strErr "The method for " ∷ R.nameErr (raw .raw-name)
          ∷ R.strErr " could not be stated: an endpoint is not built from "
          ∷ R.strErr "its arguments and the constructors declared before it"
          ∷ []))
      (λ type →
        methodTypes S (suc since-P₀) raws >>= λ rest →
        R.returnTC (binder (baseName (raw .raw-name)) (varg type) ∷ rest))
      (methodType S since-P₀ raw)

  -- `{parameters} {ℓ} (P : motive) (extra) (methods) {indices} (d : D) → P d`,
  -- for `extra` binders stated after `P` and before the methods.
  principleType : Setting → List Binder → List Binder → R.Term
  principleType S extra methods =
    hiddenPi (S .parameters)
      (telescopePi (levelBinder ∷ [])
        (R.pi (varg (motiveType (S .dependent) (S .data-name)
                       (S .parameters) (S .index-binders)))
          (R.abs "P"
            (telescopePi extra
              (telescopePi methods
                (telescopePi (hide (shiftTelescope zero (suc (suc m))
                                     (S .index-binders)))
                  (R.pi (varg element)
                    (R.abs "d"
                      (S .motive (suc (m + k))
                        (List.map (weaken 1) (variableTerms k))
                        (v zero))))))))))
    where
    m = List.length extra + List.length methods
    k = List.length (S .index-binders)

    -- In the context `parameters, ℓ, P, extra, methods, indices`.
    element : R.Term
    element = R.def (S .data-name)
      (parameterArguments (S .parameters) (suc (suc m) + k)
        ++ parameterArguments (S .index-binders) zero)

  --------------------------------------------------------------------------
  -- Clauses
  --------------------------------------------------------------------------

  -- One clause per constructor, matching it after the parameters, the
  -- level, the motive, the methods and the indices, all bound by
  -- variables.  With no constructors, one absurd clause.
  principleClauses : Setting → R.Name → List R.Clause
  principleClauses S name = go zero (S .constructors)
    where
    params = S .parameters
    indices = S .index-binders
    raws = S .constructors
    p = List.length params
    k = List.length indices
    n = List.length raws

    prefixTelescope : R.Telescope
    prefixTelescope =
      hiddenTelescope params
        ++ unknownTelescope (levelBinder ∷ [])
        ++ ("P" , varg R.unknown)
        ∷ List.map (λ raw → baseName (raw .raw-name) , varg R.unknown) raws
        ++ hiddenTelescope indices

    -- With `e` binders after the indices.
    prefixPatterns : ℕ → List (R.Arg R.Pattern)
    prefixPatterns e =
      hiddenPatterns params (e + k + n + 2)
        ++ R.arg hiddenInfo (R.var (e + k + n + 1))
        ∷ varg (R.var (e + k + n))
        ∷ List.map (λ j → varg (R.var (e + k + j))) (List.rev (range n))
        ++ List.map (λ j → R.arg hiddenInfo (R.var (e + j)))
            (List.rev (range k))

    -- The principle applied to the parameters, `P`, the methods and `t`,
    -- in a context with `e` binders after the indices.
    call : ℕ → R.Term → R.Term
    call e t =
      R.def name
        (parameterArguments (hide params) (e + k + n + 2)
          ++ varg (v (e + k + n))
          ∷ List.map (λ j → varg (v (e + k + j))) (List.rev (range n))
          ++ varg t ∷ [])

    -- The constructor's method, in a context with `e` binders after the
    -- indices.
    method : ℕ → ℕ → R.Term
    method e i = v (e + k + (n ∸ suc i))

    -- The method's arguments for a point or path constructor with `a`
    -- arguments bound, then `offset` more binders: each argument, and
    -- after a recursive one the recursive call under its domains.
    methodArguments : ℕ → ℕ → List RawArgument → List (R.Arg R.Term)
    methodArguments a offset = go' zero
      where
      argumentAt : ℕ → R.Term
      argumentAt j = v (offset + (a ∸ suc j))

      go' : ℕ → List RawArgument → List (R.Arg R.Term)
      go' j [] = []
      go' j (raw-ordinary b ∷ arguments) =
        R.arg (binderInfo b) (argumentAt j) ∷ go' (suc j) arguments
      go' j (raw-recursive b domains result-indices ∷ arguments) =
        let number-of-domains = List.length domains in
        R.arg (binderInfo b) (argumentAt j)
          ∷ varg
              (lambdas domains
                (call (number-of-domains + offset + a)
                  (applyVariable (number-of-domains + offset + (a ∸ suc j))
                    domains (variableTerms number-of-domains))))
          ∷ go' (suc j) arguments

    -- A truncation constructor at level `l` is matched on `2l` cells, two
    -- elements and for `isSet` two paths between them, and `l` interval
    -- variables, after its own arguments.
    truncationClause : ℕ → RawConstructor → ℕ → R.Clause
    truncationClause i raw l =
      R.clause
        (prefixTelescope ++ unknownTelescope binders ++ cells ++ intervals)
        (prefixPatterns e
          ∷ʳ varg (R.con (raw .raw-name)
              (parameterPatterns binders (cell-count + l)
                ++ List.map (λ j → varg (R.var (l + j)))
                    (List.rev (range cell-count))
                ++ List.map (λ j → varg (R.var j)) (List.rev (range l)))))
        (R.def (quote isOfHLevel→isOfHLevelDep)
          ( R.lit (R.nat l)
          v∷ R.lam R.visible (R.abs "d"
               (R.var (suc (e + k + (n ∸ suc i)))
                 (ownArguments 1
                  ++ (if S .dependent then varg (v 0) ∷ [] else []))))
          v∷ List.map (λ j → varg (cellCall j)) (range cell-count)
          ++ varg (R.con (raw .raw-name)
               (hiddenArguments
                 (List.map v (parameterIndices p (e + k + n + 2)))
                 ++ ownArguments 0
                 ++ List.map (λ j → varg (v (l + j)))
                      (List.rev (range cell-count))))
          ∷ List.map (λ j → varg (v j)) (List.rev (range l))))
      where
      binders = List.map rawBinder (raw .raw-arguments)
      a = List.length binders
      cell-count = 2 · l
      e = a + cell-count + l

      -- The constructor's own arguments, bound above the cells and
      -- intervals, in a context with `offset` more binders.
      ownArguments : ℕ → List (R.Arg R.Term)
      ownArguments offset =
        parameterArguments binders (offset + cell-count + l)

      cells : R.Telescope
      cells = List.map (λ s → s , varg R.unknown)
        (List.take cell-count ("x" ∷ "y" ∷ "p" ∷ "q" ∷ []))

      intervals : R.Telescope
      intervals = List.map (λ _ → "i" , varg intervalType) (range l)

      -- The principle at cell `j`: at an element directly, at a path
      -- pointwise.
      cellCall : ℕ → R.Term
      cellCall j with j <ᵇ 2
      ... | true = call e (v (l + (cell-count ∸ suc j)))
      ... | false =
        R.lam R.visible (R.abs "i"
          (call (suc e)
            (R.var (suc (l + (cell-count ∸ suc j))) (varg (v 0) ∷ []))))

    go : ℕ → List RawConstructor → List R.Clause
    go i [] with n
    ... | zero =
      R.absurd-clause (prefixTelescope ++ impossible)
        (prefixPatterns 1 ∷ʳ varg (R.absurd zero))
      ∷ []
    ... | suc _ = []
    go i (raw ∷ raws') with raw .raw-result
    ... | truncation l _ = truncationClause i raw l ∷ go (suc i) raws'
    ... | result =
      let binders = List.map rawBinder (raw .raw-arguments)
          a = List.length binders
          is-path = isPath result
          offset = if is-path then 1 else 0
          interval = if is-path then ("i" , varg intervalType) ∷ [] else []
          interval-pattern = if is-path then varg (R.var 0) ∷ [] else []
          interval-argument = if is-path then varg (v 0) ∷ [] else []
      in
      R.clause (prefixTelescope ++ unknownTelescope binders ++ interval)
        (prefixPatterns (a + offset)
          ∷ʳ varg (R.con (raw .raw-name)
              (parameterPatterns binders offset ++ interval-pattern)))
        (apply (method (a + offset) i)
          (methodArguments a offset (raw .raw-arguments) ++ interval-argument))
      ∷ go (suc i) raws'

  --------------------------------------------------------------------------
  -- Declaring
  --------------------------------------------------------------------------

  checkLevels : List RawConstructor → R.TC Unit
  checkLevels [] = R.returnTC tt
  checkLevels (raw ∷ raws) with raw .raw-result
  ... | truncation (suc (suc (suc _))) _ = R.typeError
    (R.strErr "Truncation constructors above isSet are not supported: "
      ∷ R.nameErr (raw .raw-name) ∷ [])
  ... | truncation zero _ = R.typeError
    (R.strErr "isContr constructors are not supported: "
      ∷ R.nameErr (raw .raw-name) ∷ [])
  ... | _ = checkLevels raws

  -- The position of a constructor among those given, which is the position
  -- of its method after `P` when every method is bound in order.
  positionIn : List RawConstructor → R.Name → Maybe ℕ
  positionIn raws c = go zero raws
    where
    go : ℕ → List RawConstructor → Maybe ℕ
    go i [] = nothing
    go i (raw ∷ raws') =
      if R.primQNameEquality c (raw .raw-name) then just i
      else go (suc i) raws'

  declarePrinciple : Bool → Apply → R.Name → R.Name → R.TC Unit
  declarePrinciple dependent apply name data-name =
    inspectRawData data-name >>= λ where
    (parameters , index-binders , level , raws) →
      checkLevels raws >>
      R.getContext >>= λ ambient →
      let S = setting dependent apply data-name parameters index-binders
                (List.length ambient) raws (positionIn raws)
      in
      methodTypes S zero raws >>= λ methods →
      R.declareDef (varg name) (principleType S [] methods) >>
      R.defineFun name (principleClauses S name)

  -- The method handed to the eliminator for constructor `j`, in the clause
  -- context `parameters, ℓ, P, isPropP, point methods` of an induction
  -- principle with `q` point methods over `p` parameters: a point
  -- constructor's method itself, and for the others a proof from the
  -- motive being a proposition.
  handedMethod : ℕ → ℕ → ℕ → RawConstructor → R.Arg R.Term
  handedMethod q p j raw with raw .raw-result
  ... | point _ = varg (v (q ∸ suc j))
  ... | path _ _ _ =
    let t = methodBinders (raw .raw-arguments) in
    varg
      (methodLambdas (raw .raw-arguments)
        (R.def (quote isProp→PathP)
          ( R.lam R.visible (R.abs "i"
              (R.var (suc (t + q))
                (varg
                  (R.con (raw .raw-name)
                    (hiddenArguments
                      (List.map v (parameterIndices p (suc (t + q + 3))))
                      ++ methodArgumentVariables 1 t (raw .raw-arguments)
                      ++ varg (v 0) ∷ []))
                  ∷ [])))
          v∷ R.unknown v∷ R.unknown v∷ [])))
  ... | truncation l _ =
    let a = List.length (raw .raw-arguments)
        proof = R.var (suc (a + q)) (varg (v 0) ∷ [])
    in
    varg
      (methodLambdas (raw .raw-arguments)
        (R.lam R.visible (R.abs "d"
          (if l ≡ᵇ 1 then proof
           else R.def (quote isProp→isSet) (varg proof ∷ [])))))

  -- The induction principle for a propositional motive, through the
  -- eliminator `elim-name`: the methods for path and truncation
  -- constructors are discharged by the motive being a proposition.
  declareElimPropWith : R.Name → R.Name → R.Name → List Binder → List Binder
    → ℕ → List RawConstructor → R.TC Unit
  declareElimPropWith
    name elim-name data-name parameters index-binders number-of-ambient raws =
    methodTypes S 1 points >>= λ point-methods →
    R.declareDef (varg name)
      (principleType S (binder "isPropP" (varg is-prop) ∷ []) point-methods)
      >>
    R.defineFun name
      (R.clause
        (hiddenTelescope parameters
          ++ unknownTelescope (levelBinder ∷ [])
          ++ ("P" , varg R.unknown) ∷ ("isPropP" , varg R.unknown)
          ∷ unknownTelescope point-methods)
        (hiddenPatterns parameters (q + 3)
          ++ R.arg hiddenInfo (R.var (q + 2))
          ∷ varg (R.var (suc q)) ∷ varg (R.var q)
          ∷ List.map (λ j → varg (R.var j)) (List.rev (range q)))
        (R.def elim-name
          (parameterArguments (hide parameters) (q + 3)
            ++ varg (v (suc q))
            ∷ List.map2 (handedMethod q p) (range (List.length raws)) raws))
        ∷ [])
    where
    points = List.filterMap
      (λ raw → if isPoint raw then just raw else nothing) raws
    q = List.length points
    p = List.length parameters
    k = List.length index-binders

    S : Setting
    S = setting true elimApply data-name parameters index-binders
          number-of-ambient raws (λ _ → nothing)

    -- `∀ {indices} (d : D) → isProp (P d)`, in the context
    -- `parameters, ℓ, P`.
    is-prop : R.Term
    is-prop = telescopePi (hide (shiftTelescope zero 2 index-binders))
      (R.pi (varg (R.def data-name
                     (parameterArguments parameters (suc (suc k))
                       ++ parameterArguments index-binders zero)))
        (R.abs "d"
          (hLevelOf 1
            (elimApply (suc k) (List.map (weaken 1) (variableTerms k))
              (v 0)))))

  declareElimProp : R.Name → R.Name → R.Name → R.TC Unit
  declareElimProp name elim-name data-name =
    inspectRawData data-name >>= λ where
    (parameters , index-binders , level , raws) →
      checkLevels raws >>
      R.getContext >>= λ ambient →
      declareElimPropWith name elim-name data-name parameters index-binders
        (List.length ambient) raws

-- The dependent eliminator:
--
--   unquoteDecl elimTree = declareDataElim elimTree (quote Tree)
declareDataElim : R.Name → R.Name → R.TC Unit
declareDataElim = declarePrinciple true elimApply

-- The recursor, whose motive depends on the indices but not the element:
--
--   unquoteDecl recTree = declareDataRec recTree (quote Tree)
declareDataRec : R.Name → R.Name → R.TC Unit
declareDataRec = declarePrinciple false recApply

-- The induction principle for a propositional motive, through an
-- eliminator already declared by `declareDataElim`:
--
--   unquoteDecl elimPropTree =
--     declareDataElimProp' elimPropTree (quote Tree) (quote elimTree)
declareDataElimProp' : R.Name → R.Name → R.Name → R.TC Unit
declareDataElimProp' name data-name elim-name =
  declareElimProp name elim-name data-name

-- The same, declaring the eliminator under a fresh name first.
declareDataElimProp : R.Name → R.Name → R.TC Unit
declareDataElimProp name data-name =
  R.freshName "elim" >>= λ elim-name →
  declareDataElim elim-name data-name >>
  declareElimProp name elim-name data-name
