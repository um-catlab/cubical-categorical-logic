{-# OPTIONS --lossy-unification #-}
module Gluing.Bench.Lambda.Negative where

-- Canonicity for the simply typed λ-calculus with function and product
-- types on Church arithmetic, booleans and lists.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat hiding (isEven; isOdd; factorial)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Gluing.Lambda.BoolNatCanonicity.Negative
open Lam[b,n]
open import Gluing.Bench.Reference

private variable
  Γ : Ctx

N 𝔹 : Ty
N = ↑ nat
𝔹 = ↑ bool

-- terms of type A in context Γ
T : Ctx → Ty → Type
T Γ A = Tm Γ (x: A)

open import Gluing.Bench.Church _,x:_ _[⇒]_ T var (seqS wk) [λ] [APP]
open Products _[×]_ [⟨_,_⟩] (λ p → seqS p [π₁]) (λ p → seqS p [π₂])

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

-- decodes a Church boolean at the base type 𝔹
decodeBool : T Γ (Bool' 𝔹 [⇒] 𝔹)
decodeBool = [λ] (app2 v0 boolTrue boolFalse)

-- run a closed program by canonicity and read off the result
toℕ : T _ (Nat N) → ℕ
toℕ t = eval ([APP] decodeNat t)

toBool : T _ (Bool' 𝔹) → Bool
toBool t = eval ([APP] decodeBool t)

open Run toℕ toBool
open RunPairs toℕ toBool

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
