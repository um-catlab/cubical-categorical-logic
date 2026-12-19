{-# OPTIONS --lossy-unification #-}
module Gluing.Bench.Category.GuardedFixedPointOverSet where

-- Guarded canonicity glued along the comma Ev₀ ↓ SET: the same looping
-- programs and fuel bounds as Gluing.Bench.Category.GuardedFixedPoint.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Cubical.Data.Sigma
open import Cubical.Data.Maybe using (Maybe)
open import Cubical.Data.Nat
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Categories.Instances.Free.Category.GuardedFixedPoint
open import Gluing.Category.GuardedFixedPointOverSet
open import Gluing.Bench.Category.GuardedFixedPoint
  using (countdownLoop ; divergent ; alternatingLoop ; finishesWithin
        ; timesOut)
open import Gluing.Bench.Reference using (Test; test!)
open Delay quoteBool (_⋆ₑ [δ])

-- run a program with the given fuel
run : Exp [1] [RetBool] → ℕ → ℕ × Maybe Bool
run M n = observe (GuardedCanonicity M n .fst)

tests : List Test
tests =
  -- 800 steps finish with exactly enough fuel, not with one less
    test! (run (countdownLoop 400 2) 800 ≡ finishesWithin (400 · 2) true 800)
  ∷ test! (run (countdownLoop 400 2) 799 ≡ finishesWithin (400 · 2) true 799)
  -- divergence uses up the fuel
  ∷ test! (run (divergent 200) 600 ≡ timesOut 600)
  -- 600 steps of alternating pauses
  ∷ test! (run (alternatingLoop 200) 600 ≡ finishesWithin (200 · 3) false 600)
  ∷ []
