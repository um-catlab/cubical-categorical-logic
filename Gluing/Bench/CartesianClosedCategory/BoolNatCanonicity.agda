{-# OPTIONS --lossy-unification #-}
module Gluing.Bench.CartesianClosedCategory.BoolNatCanonicity where

-- Canonicity for the free CCC over the Bool/Nat quiver: closed
-- programs over Church encodings evaluate by refl to the expected
-- natural number or boolean.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat hiding (isEven; isOdd; factorial)
open import Cubical.Data.Bool hiding (_⊕_)
open import Cubical.Data.List
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Gluing.CartesianClosedCategory.BoolNatCanonicity.UncurriedElim
open import Gluing.Bench.Reference
open import Gluing.Bench.CartesianClosedCategory.Church

-- run a closed program by canonicity and read off the result
toℕ : E ⊤ (Nat N) → ℕ
toℕ t = can (app decodeNat t) .fst

toBool : E ⊤ (Bool' 𝔹) → Bool
toBool t = Iso.fun canonicity-bool (app decodeBool t)

open Run toℕ toBool
open RunPairs toℕ toBool

tests : List Test
tests =
  -- arithmetic
    test! (runPower 2 12 ≡ powℕ 2 12)
  ∷ test! (runPolynomial 10 ≡ polyℕ 10)
  -- iteration over pairs
  ∷ test! (runPredecessor 500 ≡ predℕ 500)
  ∷ test! (runFibonacci 15 ≡ fibℕ 15)
  ∷ test! (runFactorial 6 ≡ factℕ 6)
  -- booleans
  ∷ test! (runIsEven 500 ≡ evenℕ 500)
  ∷ test! (runDivisibleBy6 300 ≡ div6ℕ 300)
  -- halving and the sum of squares over a Church list
  ∷ test! (runHalve 100 ≡ half 100)
  ∷ test! (runSumOfSquares 20 ≡ sumSquaresℕ 20)
  ∷ []
