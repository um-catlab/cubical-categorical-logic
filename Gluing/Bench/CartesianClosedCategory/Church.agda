{-# OPTIONS --lossy-unification #-}
module Gluing.Bench.CartesianClosedCategory.Church where

-- Church-encoded programs in the free CCC over the Bool/Nat quiver,
-- shared by the canonicity and NbE benchmarks.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat hiding (isEven; isOdd; factorial)
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Gluing.CartesianClosedCategory.BoolNatCanonicity

Ty = Ob OB
E = Hom OB QUIVER

private variable
  Γ : Ty
  A B : Ty

N 𝔹 : Ty
N = ↑ nat
𝔹 = ↑ bool

-- application
app : E Γ (A ⇒ B) → E Γ A → E Γ B
app f a = ⟨ f , a ⟩ ⋆ eval

-- projections out of a pair
first : E Γ (A × B) → E Γ A
first p = p ⋆ π₁
second : E Γ (A × B) → E Γ B
second p = p ⋆ π₂

-- the generators of the base types N and 𝔹 as terms
natSuc : E Γ (N ⇒ N)
natSuc = lam (π₂ ⋆ gen su)
natZero : E Γ N
natZero = ! ⋆ [ze]
boolTrue boolFalse : E Γ 𝔹
boolTrue = ! ⋆ gen tr
boolFalse = ! ⋆ gen fl

open import Gluing.Bench.Church _×_ _⇒_ E π₂ (π₁ ⋆_) lam app public
open Products _×_ ⟨_,_⟩ first second public

-- decodes a Church numeral at the base type N via suc and zero
decodeNat : E Γ (Nat N ⇒ N)
decodeNat = lam (app2 v0 natSuc natZero)

-- decodes a Church boolean at the base type 𝔹
decodeBool : E Γ (Bool' 𝔹 ⇒ 𝔹)
decodeBool = lam (app2 v0 boolTrue boolFalse)
