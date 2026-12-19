{-# OPTIONS --lossy-unification #-}
module Gluing.Bench.BiCartesianClosedCategory.Base where

-- Shared notation for the BiCCC canonicity benchmarks: programs are
-- terms of the forded free BiCCC over the Bool/Nat quiver.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure hiding (⟨_⟩)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Categories.Displayed.Section.Base
import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Base as Free
open Free using
  (↑_; ⊤; ⊥; _×_; _⇒_; _⋆_; id; π₁; π₂; ι₁; ι₂; ⟨_,_⟩; ⦅_,_⦆; !; eval; lam)
  public
open import Gluing.BiCartesianClosedCategory.BoolNatCanonicity
open import Gluing.Bench.Reference using (half; odd; bitℕ)

open Section

Ob = Free.Ob OB
E = Free.Hom OB QUIVER

private variable
  Γ A B C D : Ob

-- apply a morphism to two generalized elements
apply2 : E (A × B) C → E Γ A → E Γ B → E Γ C
apply2 f a b = ⟨ a , b ⟩ ⋆ f

-- application of a function-typed term
app : E Γ (A ⇒ B) → E Γ A → E Γ B
app f a = ⟨ f , a ⟩ ⋆ eval

app2 : E Γ (A ⇒ (B ⇒ C)) → E Γ A → E Γ B → E Γ C
app2 f a b = app (app f a) b

-- let a in body, encoded as (λ body) a
letE : E Γ A → E (Γ × A) B → E Γ B
letE a body = app (lam body) a

-- case analysis on a sum, binding the payload
caseOn : E Γ (A Free.+ B) → E (Γ × A) C → E (Γ × B) C → E Γ C
caseOn s l r =
  app (s ⋆ ⦅ lam (⟨ π₂ , π₁ ⟩ ⋆ l) , lam (⟨ π₂ , π₁ ⟩ ⋆ r) ⦆) id

-- de Bruijn variables: v0 is the innermost binding
v0 : E (Γ × A) A
v0 = π₂
v1 : E ((Γ × A) × B) A
v1 = π₁ ⋆ v0
v2 : E (((Γ × A) × B) × C) A
v2 = π₁ ⋆ v1
v3 : E ((((Γ × A) × B) × C) × D) A
v3 = π₁ ⋆ v2

-- a bit is ⊤ + ⊤, with true the left injection
Bit : Ob
Bit = ⊤ Free.+ ⊤

tru fls : E Γ Bit
tru = ! ⋆ ι₁
fls = ! ⋆ ι₂

quoteBit : Bool → E Γ Bit
quoteBit true = tru
quoteBit false = fls

infix 2 if_then_else_
if_then_else_ : E Γ Bit → E Γ C → E Γ C → E Γ C
if b then t else f = caseOn b (π₁ ⋆ t) (π₁ ⋆ f)

-- n-bit words, least significant bit first
Word : ℕ → Ob
Word zero = ⊤
Word (suc n) = Bit × Word n

-- the word of the low n bits of k
quoteWord : ∀ n → ℕ → E Γ (Word n)
quoteWord zero k = !
quoteWord (suc n) k = ⟨ quoteBit (odd k) , quoteWord n (half k) ⟩

isInl : ∀ {ℓa ℓb} {X : Type ℓa} {Y : Type ℓb} → X ⊎ Y → Bool
isInl (inl _) = true
isInl (inr _) = false

-- run closed programs by canonicity and read off the result
canonicalBit : E ⊤ Bit → Bool
canonicalBit t = isInl (can t .fst)

canonicalNat : E ⊤ (↑ nat) → ℕ
canonicalNat t = can t .fst

-- the value of a canonical word
decodeWord : ∀ n → S .F-obᴰ (Word n) .fst .fst → ℕ
decodeWord zero r = 0
decodeWord (suc n) r =
  bitℕ (isInl (r .fst .fst .fst .fst))
    + 2 · decodeWord n (r .fst .snd .fst .fst)

canonicalWord : ∀ n → E ⊤ (Word n) → ℕ
canonicalWord n t = decodeWord n (can t .fst)
