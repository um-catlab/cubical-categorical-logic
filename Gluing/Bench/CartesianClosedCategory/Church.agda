{-# OPTIONS --lossy-unification #-}
module Gluing.Bench.CartesianClosedCategory.Church where

-- Church-encoded programs in the free CCC over the Bool/Nat quiver,
-- shared by the canonicity and NbE benchmarks.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat hiding (isEven; isOdd; factorial)
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Gluing.CartesianClosedCategory.BoolNatCanonicity.UncurriedElim

Ty = ×⇒Quiver.obExpr ×⇒QUIVER
E = Expr ×⇒QUIVER

private variable
  Γ : Ty
  A B : Ty

N 𝔹 : Ty
N = ↑ nat
𝔹 = ↑ bool

-- application
app : E Γ (A ⇒ B) → E Γ A → E Γ B
app f a = ⟨ f , a ⟩ ⋆ₑ eval

-- projections out of a pair
first : E Γ (A × B) → E Γ A
first p = p ⋆ₑ π₁
second : E Γ (A × B) → E Γ B
second p = p ⋆ₑ π₂

-- the generators of the base types N and 𝔹 as terms
natSuc : E Γ (N ⇒ N)
natSuc = λ- (π₂ ⋆ₑ [su])
natZero : E Γ N
natZero = !ₑ ⋆ₑ [ze]
boolTrue boolFalse : E Γ 𝔹
boolTrue = !ₑ ⋆ₑ [t]
boolFalse = !ₑ ⋆ₑ [f]

open import Gluing.Bench.Church _×_ _⇒_ E π₂ (π₁ ⋆ₑ_) λ-_ app public
open Products _×_ ⟨_,_⟩ first second public

-- decodes a Church numeral at the base type N via suc and zero
decodeNat : E Γ (Nat N ⇒ N)
decodeNat = λ- (app2 v0 natSuc natZero)

-- decodes a Church boolean at the base type 𝔹
decodeBool : E Γ (Bool' 𝔹 ⇒ 𝔹)
decodeBool = λ- (app2 v0 boolTrue boolFalse)
