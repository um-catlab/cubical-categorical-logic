{-# OPTIONS --lossy-unification #-}
module Gluing.Bench.Category.GuardedFixedPoint.ωDSetOverSet where

-- Guarded canonicity for the free category with delays and fixed
-- points, glued along ω-disciplined sets over a set:
-- looping programs are run with a fuel bound and observed as the number
-- of steps taken and the result, if any.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Cubical.Data.Sigma
open import Cubical.Data.Maybe using (Maybe)
open import Cubical.Data.Nat
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Categories.Instances.Free.Category.GuardedFixedPoint
open import Gluing.Category.GuardedFixedPoint.Base
open import Gluing.Category.GuardedFixedPoint.ωDSetOverSet
open import Gluing.Bench.Reference using (Test; test; test!)
open Delay quoteBool (_⋆ₑ [δ])

-- run a program with the given fuel
run : Exp [1] [RetBool] → ℕ → ℕ × Maybe Bool
run M n = observe (GuardedCanonicity M n .fst)

-- run the coinductive canonical form for n steps. This is much slower:
-- every step recomputes the stages of the fixed point.
run∞ : Exp [1] [RetBool] → ℕ → ℕ × Maybe Bool
run∞ M n = observe (trunc n (GuardedCanonicity∞ M .fst))

tests : List Test
tests =
  -- 800 steps finish with exactly enough fuel, not with one less
    test! (run (countdownLoop 400 2) 800 ≡ finishesWithin (400 · 2) true 800)
  ∷ test! (run (countdownLoop 400 2) 799 ≡ finishesWithin (400 · 2) true 799)
  -- divergence uses up the fuel
  ∷ test! (run (divergent 200) 600 ≡ timesOut 600)
  -- 600 steps of alternating pauses
  ∷ test! (run (alternatingLoop 200) 600 ≡ finishesWithin (200 · 3) false 600)
  -- a smaller program through the coinductive canonical form
  ∷ test! (run∞ (countdownLoop 40 2) 80 ≡ finishesWithin (40 · 2) true 80)
  ∷ []

