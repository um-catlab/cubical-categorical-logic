{-# OPTIONS --lossy-unification #-}
open import Cubical.Foundations.Prelude

module Gluing.Bench.Church
  {ℓC ℓT : Level} {Ctx : Type ℓC} {Ty : Type ℓT}
  (_▸_ : Ctx → Ty → Ctx)
  (_⇒_ : Ty → Ty → Ty)
  (Tm : Ctx → Ty → Type)
  (var : ∀ {Γ A} → Tm (Γ ▸ A) A)
  (wk : ∀ {Γ A B} → Tm Γ A → Tm (Γ ▸ B) A)
  (lam : ∀ {Γ A B} → Tm (Γ ▸ A) B → Tm Γ (A ⇒ B))
  (app : ∀ {Γ A B} → Tm Γ (A ⇒ B) → Tm Γ A → Tm Γ B)
  where

-- Church-encoded programs over a simply typed λ-syntax, shared by the
-- canonicity benchmarks.

open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Unit
open import Agda.Builtin.FromNat

private variable
  Γ : Ctx
  A B C D X R : Ty

-- de Bruijn variables: v0 is the innermost binder
v0 : Tm (Γ ▸ A) A
v0 = var
v1 : Tm ((Γ ▸ A) ▸ B) A
v1 = wk v0
v2 : Tm (((Γ ▸ A) ▸ B) ▸ C) A
v2 = wk v1
v3 : Tm ((((Γ ▸ A) ▸ B) ▸ C) ▸ D) A
v3 = wk v2
v5 : ∀ {F G} → Tm ((((((Γ ▸ A) ▸ B) ▸ C) ▸ D) ▸ F) ▸ G) A
v5 = wk (wk v3)

-- two-argument application
app2 : Tm Γ (A ⇒ (B ⇒ C)) → Tm Γ A → Tm Γ B → Tm Γ C
app2 f a b = app (app f a) b

-- Church numerals: n is λ f x. fⁿ x
Nat : Ty → Ty
Nat A = (A ⇒ A) ⇒ (A ⇒ A)

-- applyTimes n f x is the term fⁿ x
applyTimes : ℕ → Tm Γ (A ⇒ A) → Tm Γ A → Tm Γ A
applyTimes zero f x = x
applyTimes (suc n) f x = app f (applyTimes n f x)

-- the Church numeral of n; numeral literals elaborate to this
churchNumeral : ℕ → Tm Γ (Nat A)
churchNumeral n = lam (lam (applyTimes n v1 v0))

instance
  numeral : Number (Tm Γ (Nat A))
  numeral .Number.Constraint _ = Unit
  numeral .Number.fromNat n = churchNumeral n

churchZero : Tm Γ (Nat A)
churchZero = lam (lam v0)

-- successor: λ n f x. f (n f x)
churchSuc : Tm Γ (Nat A ⇒ Nat A)
churchSuc = lam (lam (lam (app v1 (app2 v2 v1 v0))))

churchOne : Tm Γ (Nat A)
churchOne = app churchSuc churchZero

-- addition: λ m n f x. m f (n f x)
plus : Tm Γ (Nat A ⇒ (Nat A ⇒ Nat A))
plus = lam (lam (lam (lam (app2 v3 v1 (app2 v2 v1 v0)))))

-- multiplication: λ m n f. m (n f)
times : Tm Γ (Nat A ⇒ (Nat A ⇒ Nat A))
times = lam (lam (lam (app v2 (app v1 v0))))

-- exponentiation: λ m n. n m
power : Tm Γ (Nat A ⇒ (Nat (A ⇒ A) ⇒ Nat A))
power = lam (lam (app v0 v1))

-- Church booleans: true selects the first argument
Bool' : Ty → Ty
Bool' A = A ⇒ (A ⇒ A)

churchTrue churchFalse : Tm Γ (Bool' A)
churchTrue = lam (lam v1)
churchFalse = lam (lam v0)

-- boolean negation, conjunction and if-then-else
negate : Tm Γ (Bool' A ⇒ Bool' A)
negate = lam (lam (lam (app2 v2 v0 v1)))

both : Tm Γ (Bool' A ⇒ (Bool' A ⇒ Bool' A))
both = lam (lam (lam (lam (app2 v3 (app2 v2 v1 v0) v0))))

ifThenElse : Tm Γ (Bool' A ⇒ (A ⇒ (A ⇒ A)))
ifThenElse = lam (lam (lam (app2 v2 v1 v0)))

-- isEven n negates true n times
isEven : Tm Γ (Nat (Bool' A) ⇒ Bool' A)
isEven = lam (app2 v0 negate churchTrue)

-- Church lists: a list is its own right fold
List' : Ty → Ty → Ty
List' X R = (X ⇒ (R ⇒ R)) ⇒ (R ⇒ R)

nil : Tm Γ (List' X R)
nil = lam (lam v0)

cons : Tm Γ (X ⇒ (List' X R ⇒ List' X R))
cons = lam (lam (lam (lam (app2 v1 v3 (app2 v2 v1 v0)))))

-- map over a Church list
mapList : Tm Γ ((X ⇒ A) ⇒ (List' X R ⇒ List' A R))
mapList =
  lam (lam (lam (lam (app2 v2 (lam (lam (app2 v3 (app v5 v1) v0))) v0))))

-- sum of a list of numerals
sumList : Tm Γ (List' (Nat A) (Nat A) ⇒ Nat A)
sumList = lam (app2 v0 plus churchZero)

square : Tm Γ (Nat A ⇒ Nat A)
square = lam (app2 times v0 v0)

-- the programs run by canonicity on numerals, given how to read off a
-- closed numeral and a closed boolean
module Run {ε : Ctx} {N 𝔹 : Ty}
  (toℕ : Tm ε (Nat N) → ℕ) (toBool : Tm ε (Bool' 𝔹) → Bool) where
  runPower : ℕ → ℕ → ℕ
  runPower a b = toℕ (app2 power (churchNumeral a) (churchNumeral b))

  -- k² + 2ᵏ
  runPolynomial : ℕ → ℕ
  runPolynomial k = toℕ (app2 plus
    (app2 times (churchNumeral k) (churchNumeral k))
    (app2 power 2 (churchNumeral k)))

  runIsEven : ℕ → Bool
  runIsEven k = toBool (app isEven (churchNumeral k))

-- programs iterating over pairs, for a syntax with products
module Products
  (_×_ : Ty → Ty → Ty)
  (pair : ∀ {Γ A B} → Tm Γ A → Tm Γ B → Tm Γ (A × B))
  (first : ∀ {Γ A B} → Tm Γ (A × B) → Tm Γ A)
  (second : ∀ {Γ A B} → Tm Γ (A × B) → Tm Γ B)
  where

  NatPair : Ty → Ty
  NatPair A = Nat A × Nat A

  -- predecessor iterates (a, b) ↦ (b, b + 1) from (0, 0)
  predStep : Tm Γ (NatPair A ⇒ NatPair A)
  predStep = lam (pair (second v0) (app churchSuc (second v0)))

  predecessor : Tm Γ (Nat (NatPair A) ⇒ Nat A)
  predecessor = lam (first (app2 v0 predStep (pair churchZero churchZero)))

  -- fibonacci iterates (a, b) ↦ (b, a + b) from (0, 1)
  fibStep : Tm Γ (NatPair A ⇒ NatPair A)
  fibStep = lam (pair (second v0) (app2 plus (first v0) (second v0)))

  fibonacci : Tm Γ (Nat (NatPair A) ⇒ Nat A)
  fibonacci = lam (first (app2 v0 fibStep (pair churchZero churchOne)))

  -- factorial iterates (k, a) ↦ (k + 1, (k + 1) · a)
  factStep : Tm Γ (NatPair A ⇒ NatPair A)
  factStep = lam (pair (app churchSuc (first v0))
    (app2 times (app churchSuc (first v0)) (second v0)))

  factorial : Tm Γ (Nat (NatPair A) ⇒ Nat A)
  factorial = lam (second (app2 v0 factStep (pair churchZero churchOne)))

  HalfState : Ty → Ty
  HalfState A = Nat A × Bool' (Nat A)

  -- halve iterates (h, odd) ↦ (if odd then h + 1 else h, not odd)
  halfStep : Tm Γ (HalfState A ⇒ HalfState A)
  halfStep = lam (pair
    (app2 (app ifThenElse (second v0)) (app churchSuc (first v0)) (first v0))
    (app negate (second v0)))

  halve : Tm Γ (Nat (HalfState A) ⇒ Nat A)
  halve = lam (first (app2 v0 halfStep (pair churchZero churchFalse)))

  BoolTriple : Ty → Ty
  BoolTriple A = Bool' A × (Bool' A × Bool' A)

  rotate : Tm Γ (BoolTriple A ⇒ BoolTriple A)
  rotate =
    lam (pair (second (second v0)) (pair (first v0) (first (second v0))))

  -- n is divisible by 6 iff it is even and a 3-cycle
  -- rotated n times from (true, false, false) is at true
  divisibleBy6 : Tm Γ (Nat (Bool' A) ⇒ (Nat (BoolTriple A) ⇒ Bool' A))
  divisibleBy6 = lam (lam (app2 both (app isEven v1)
    (first (app2 v0 rotate
      (pair churchTrue (pair churchFalse churchFalse))))))

  UpToState : Ty → Ty
  UpToState A = Nat A × List' (Nat A) (Nat A)

  -- upTo n is n, …, 1: iterates (k, l) ↦ (k + 1, (k + 1) ∷ l)
  uptoStep : Tm Γ (UpToState A ⇒ UpToState A)
  uptoStep = lam (pair (app churchSuc (first v0))
    (app2 cons (app churchSuc (first v0)) (second v0)))

  upTo : Tm Γ (Nat (UpToState A) ⇒ List' (Nat A) (Nat A))
  upTo = lam (second (app2 v0 uptoStep (pair churchZero nil)))

  -- sumOfSquares n is 1² + … + n²
  sumOfSquares : Tm Γ (Nat (UpToState A) ⇒ Nat A)
  sumOfSquares = lam (app sumList (app2 mapList square (app upTo v0)))

  module RunPairs {ε : Ctx} {N 𝔹 : Ty}
    (toℕ : Tm ε (Nat N) → ℕ) (toBool : Tm ε (Bool' 𝔹) → Bool) where
    runPredecessor runFibonacci runFactorial runHalve runSumOfSquares :
      ℕ → ℕ
    runPredecessor k = toℕ (app predecessor (churchNumeral k))
    runFibonacci k = toℕ (app fibonacci (churchNumeral k))
    runFactorial k = toℕ (app factorial (churchNumeral k))
    runHalve k = toℕ (app halve (churchNumeral k))
    runSumOfSquares k = toℕ (app sumOfSquares (churchNumeral k))

    runDivisibleBy6 : ℕ → Bool
    runDivisibleBy6 k =
      toBool (app2 divisibleBy6 (churchNumeral k) (churchNumeral k))
