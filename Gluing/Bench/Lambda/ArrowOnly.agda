{-# OPTIONS --lossy-unification #-}
module Gluing.Bench.Lambda.ArrowOnly where

-- Canonicity for the simply typed λ-calculus with only function types
-- (pairs and triples Church-encoded) on Church arithmetic, booleans and
-- lists.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat hiding (isEven; isOdd; factorial)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Gluing.Lambda.BoolNatCanonicity.ArrowOnly
open Lam[b,n]
open import Gluing.Bench.Reference

private variable
  Γ : Ctx
  A B C D : Ty

N 𝔹 : Ty
N = ↑ nat
𝔹 = ↑ bool

-- terms of type A in context Γ
T : Ctx → Ty → Type
T Γ A = Tm Γ (x: A)

open import Gluing.Bench.Church _,x:_ _[⇒]_ T var (seqS wk) [λ] [APP]

app3 : T Γ (A [⇒] (B [⇒] (C [⇒] D))) → T Γ A → T Γ B → T Γ C → T Γ D
app3 f a b c = [APP] (app2 f a b) c

natSuc : T Γ (N [⇒] N)
natSuc = seqS [] [su]
natZero : T Γ N
natZero = seqS [] [ze]
boolTrue boolFalse : T Γ 𝔹
boolTrue = seqS [] [tr]
boolFalse = seqS [] [fl]

-- decodes a Church numeral at the base type N via suc and zero
decodeNat : T Γ (Nat N [⇒] N)
decodeNat = [λ] (app2 v0 natSuc natZero)

-- pairs of numerals, Church-encoded
NatPair : Ty → Ty
NatPair A = (Nat A [⇒] (Nat A [⇒] Nat A)) [⇒] Nat A

pair : T Γ (Nat A) → T Γ (Nat A) → T Γ (NatPair A)
pair a b = [λ] (app2 v0 (seqS wk a) (seqS wk b))

first second : T Γ (NatPair A) → T Γ (Nat A)
first p = [APP] p ([λ] ([λ] v1))
second p = [APP] p ([λ] ([λ] v0))

-- predecessor iterates (a, b) ↦ (b, b + 1) from (0, 0)
predStep : T Γ (NatPair A [⇒] NatPair A)
predStep = [λ] (pair (second v0) ([APP] churchSuc (second v0)))

predecessor : T Γ (Nat (NatPair A) [⇒] Nat A)
predecessor = [λ] (first (app2 v0 predStep (pair churchZero churchZero)))

-- fibonacci iterates (a, b) ↦ (b, a + b) from (0, 1)
fibStep : T Γ (NatPair A [⇒] NatPair A)
fibStep = [λ] (pair (second v0) (app2 plus (first v0) (second v0)))

fibonacci : T Γ (Nat (NatPair A) [⇒] Nat A)
fibonacci = [λ] (first (app2 v0 fibStep (pair churchZero churchOne)))

-- factorial iterates (k, a) ↦ (k + 1, (k + 1) · a)
factStep : T Γ (NatPair A [⇒] NatPair A)
factStep = [λ] (pair ([APP] churchSuc (first v0))
                     (app2 times ([APP] churchSuc (first v0)) (second v0)))

factorial : T Γ (Nat (NatPair A) [⇒] Nat A)
factorial = [λ] (second (app2 v0 factStep (pair churchZero churchOne)))

-- halve iterates (a, b) ↦ (b, a + 1) from (0, 0)
halfStep : T Γ (NatPair A [⇒] NatPair A)
halfStep = [λ] (pair (second v0) ([APP] churchSuc (first v0)))

halve : T Γ (Nat (NatPair A) [⇒] Nat A)
halve = [λ] (first (app2 v0 halfStep (pair churchZero churchZero)))

-- decodes a Church boolean at the base type 𝔹
decodeBool : T Γ (Bool' 𝔹 [⇒] 𝔹)
decodeBool = [λ] (app2 v0 boolTrue boolFalse)

BoolTriple : Ty → Ty
BoolTriple A = (Bool' A [⇒] (Bool' A [⇒] (Bool' A [⇒] Bool' A))) [⇒] Bool' A

triple : T Γ (Bool' A) → T Γ (Bool' A) → T Γ (Bool' A) → T Γ (BoolTriple A)
triple a b c = [λ] (app3 v0 (seqS wk a) (seqS wk b) (seqS wk c))

select1 select2 select3 : T Γ (BoolTriple A) → T Γ (Bool' A)
select1 t = [APP] t ([λ] ([λ] ([λ] v2)))
select2 t = [APP] t ([λ] ([λ] ([λ] v1)))
select3 t = [APP] t ([λ] ([λ] ([λ] v0)))

rotate : T Γ (BoolTriple A [⇒] BoolTriple A)
rotate = [λ] (triple (select3 v0) (select1 v0) (select2 v0))

-- n is divisible by 6 iff it is even and a 3-cycle
-- rotated n times from (true, false, false) is at true
divisibleBy6 : T Γ (Nat (Bool' A) [⇒] (Nat (BoolTriple A) [⇒] Bool' A))
divisibleBy6 = [λ] ([λ] (app2 both ([APP] isEven v1)
  (select1 (app2 v0 rotate (triple churchTrue churchFalse churchFalse)))))

NatList : Ty → Ty
NatList A = List' (Nat A) (Nat A)

listLength : T Γ (NatList A [⇒] Nat A)
listLength = [λ] (app2 v0 ([λ] ([λ] ([APP] churchSuc v0))) churchZero)

-- upTo n is the list n, …, 1: prepend length + 1, n times
uptoStep : T Γ (NatList A [⇒] NatList A)
uptoStep = [λ] (app2 cons ([APP] churchSuc ([APP] listLength v0)) v0)

upTo : T Γ (Nat (NatList A) [⇒] NatList A)
upTo = [λ] (app2 v0 uptoStep nil)

-- sumOfSquares n is 1² + … + n²
sumOfSquares : T Γ (Nat (NatList A) [⇒] Nat A)
sumOfSquares = [λ] ([APP] sumList (app2 mapList square ([APP] upTo v0)))

-- run a closed program by canonicity and read off the result
toℕ : T _ (Nat N) → ℕ
toℕ t = eval ([APP] decodeNat t)

toBool : T _ (Bool' 𝔹) → Bool
toBool t = eval ([APP] decodeBool t)

open Run toℕ toBool

runPredecessor runFibonacci runFactorial runHalve runSumOfSquares : ℕ → ℕ
runPredecessor k = toℕ ([APP] predecessor (churchNumeral k))
runFibonacci k = toℕ ([APP] fibonacci (churchNumeral k))
runFactorial k = toℕ ([APP] factorial (churchNumeral k))
runHalve k = toℕ ([APP] halve (churchNumeral k))
runSumOfSquares k = toℕ ([APP] sumOfSquares (churchNumeral k))

runDivisibleBy6 : ℕ → Bool
runDivisibleBy6 k =
  toBool (app2 divisibleBy6 (churchNumeral k) (churchNumeral k))

tests : List Test
tests =
  -- arithmetic
    test! (runPower 2 12 ≡ powℕ 2 12)
  ∷ test! (runPolynomial 10 ≡ polyℕ 10)
  -- iteration over pairs
  ∷ test! (runPredecessor 250 ≡ predℕ 250)
  ∷ test! (runFibonacci 13 ≡ fibℕ 13)
  ∷ test! (runFactorial 6 ≡ factℕ 6)
  -- booleans
  ∷ test! (runIsEven 250 ≡ evenℕ 250)
  ∷ test! (runDivisibleBy6 150 ≡ div6ℕ 150)
  -- halving and the sum of squares over a Church list
  ∷ test! (runHalve 100 ≡ half 100)
  ∷ test! (runSumOfSquares 15 ≡ sumSquaresℕ 15)
  ∷ []
