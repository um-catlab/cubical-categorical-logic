{-# OPTIONS --lossy-unification #-}
module Gluing.Bench.BiCartesianClosedCategory.Church where

-- Canonicity for the free BiCCC on Church numerals: polynomial
-- evaluation and parity at the bit type.

open import Cubical.Foundations.Prelude
open import Agda.Builtin.FromNat
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Quiver
  hiding (_+_)
open import Gluing.BiCartesianClosedCategory.BoolNatCanonicity.Forded
  using (nat; [ze]; [su])
open import Gluing.Bench.Reference
open import Gluing.Bench.BiCartesianClosedCategory.Base
open import Gluing.Bench.BiCartesianClosedCategory.Circuits using (notG)

open import Gluing.Bench.Church _×_ _⇒_ E π₂' (π₁' ⋆ₑ_) lam' app
  using (Nat; churchNumeral; numeral; plus; times)

private variable
  Γ A : Ob

-- Horner evaluation of the polynomial with coefficients as at x
horner : List ℕ → E Γ (Nat A) → E Γ (Nat A)
horner [] x = 0
horner (a ∷ as) x = app2 plus (churchNumeral a) (app2 times x (horner as x))

-- decode a numeral at the base type nat via suc and zero
decodeNat : E ⊤ (Nat (↑ nat)) → E ⊤ (↑ nat)
decodeNat c = app2 c (lam' (π₂' ⋆ₑ [su])) [ze]

-- parity of a numeral by iterating not on a bit
churchIsEven : E ⊤ (Nat Bit) → E ⊤ Bit
churchIsEven c = app2 c (lam' (π₂' ⋆ₑ notG)) tru

-- reference Horner evaluation on ℕ
refHorner : List ℕ → ℕ → ℕ
refHorner [] x = 0
refHorner (a ∷ as) x = a + x · refHorner as x

-- the programs run by canonicity on concrete inputs
hornerAt : List ℕ → ℕ → ℕ
hornerAt as x = canonicalNat (decodeNat (horner as (churchNumeral x)))

isEvenNumeral : ℕ → Bool
isEvenNumeral k = canonicalBit (churchIsEven (churchNumeral k))

tests : List Test
tests =
  -- 1 + 2x + 3x² at x = 2
    test! (hornerAt (1 ∷ 2 ∷ 3 ∷ []) 2 ≡ refHorner (1 ∷ 2 ∷ 3 ∷ []) 2)
  -- 50 is even
  ∷ test! (isEvenNumeral 50 ≡ evenℕ 50)
  ∷ []
