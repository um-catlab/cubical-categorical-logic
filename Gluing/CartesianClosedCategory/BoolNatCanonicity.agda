{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.BoolNatCanonicity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels

open import Cubical.Data.Bool hiding (_⊕_)
open import Cubical.Data.Nat
open import Cubical.Data.Quiver.Base

open import Cubical.Categories.Category hiding (isIso)
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets hiding (PullbacksSET)
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Limits.Cartesian.Base

open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Sets
open import Cubical.Categories.Displayed.ChosenReind using
  (ChosenReindCategoryᴰ)
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Limits.Cartesian.More using (CorepCartesian-at)

open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Cubical.Data.Unit using (tt*)

open import Gluing.Canonicity

open Section

data OB : Type where
  bool nat : OB

data MOR : Type where
  tr fl ze su : MOR

QUIVER : QuiverOver (Ob OB) ℓ-zero
QUIVER .QuiverOver.mor = MOR
QUIVER .QuiverOver.dom tr = ⊤
QUIVER .QuiverOver.dom fl = ⊤
QUIVER .QuiverOver.dom ze = ⊤
QUIVER .QuiverOver.dom su = ↑ nat
QUIVER .QuiverOver.cod tr = ↑ bool
QUIVER .QuiverOver.cod fl = ↑ bool
QUIVER .QuiverOver.cod ze = ↑ nat
QUIVER .QuiverOver.cod su = ↑ nat

private
  C = FreeCat OB QUIVER
  module C = Category C
  [_] : Ob OB → Ob OB → Type
  [ a ] b = Hom OB QUIVER a b

[ze] : [ ⊤ ] (↑ nat)
[ze] = gen ze

＂_＂ : ℕ → [ ⊤ ] (↑ nat)
＂ zero ＂ = [ze]
＂ suc n ＂ = ＂ n ＂ ⋆ gen su

CanonicalForm : OB → hSet ℓ-zero
CanonicalForm bool = Bool , isSetBool
CanonicalForm nat = ℕ , isSetℕ

quoteCanonicalForm : ∀ {o} → ⟨ CanonicalForm o ⟩ → [ ⊤ ] (↑ o)
quoteCanonicalForm {bool} true = gen tr
quoteCanonicalForm {bool} false = gen fl
quoteCanonicalForm {nat} n = ＂ n ＂

private
  constOnTop : ∀ {o} (e : [ ⊤ ] ⊤) (g : [ ⊤ ] o) → e ⋆ g ≡ g
  constOnTop e g = cong (_⋆ g) (!η e ∙ sym (!η id)) ∙ ⋆IdL g

  module GE = CartesianClosedCategoryⱽ (SETGenEltCCCⱽ {ℓ-zero})

S : Section (C [ ⊤ ,-]) (ChosenReindCategoryᴰ.Cᴰ GE.chosenReindCᴰ)
S = elimLocal OB QUIVER
  ((C [ ⊤ ,-]) , λ c c'
    → CorepCartesian-at C
      (CartesianCategory.bp (FreeCartesianCategory OB QUIVER) (c , c')))
  SETGenEltCCCⱽ
  (λ o → CanonicalForm o , quoteCanonicalForm)
  λ { tr → (λ _ → true) , funExt λ z → sym (constOnTop z (gen tr))
    ; fl → (λ _ → false) , funExt λ z → sym (constOnTop z (gen fl))
    ; ze → (λ _ → 0) , funExt λ z → sym (constOnTop z [ze])
    ; su → suc , refl
    }

can : ∀ {o} (e : [ ⊤ ] (↑ o)) → fiber quoteCanonicalForm e
can = canonicalize ⊤ S (_ , refl)

evalNat-＂_＂ : ∀ n → can ＂ n ＂ .fst ≡ n
evalNat-＂_＂ zero = refl
evalNat-＂_＂ (suc n) = cong suc (evalNat-＂_＂ n)

canonicity-bool : Iso ([ ⊤ ] (↑ bool)) Bool
canonicity-bool .Iso.fun e = can e .fst
canonicity-bool .Iso.inv = quoteCanonicalForm
canonicity-bool .Iso.sec false = refl
canonicity-bool .Iso.sec true = refl
canonicity-bool .Iso.ret e = can e .snd

canonicity-nat : Iso ([ ⊤ ] (↑ nat)) ℕ
canonicity-nat .Iso.fun e = can e .fst
canonicity-nat .Iso.inv = quoteCanonicalForm
canonicity-nat .Iso.sec = evalNat-＂_＂
canonicity-nat .Iso.ret e = can e .snd

private
  module Examples where
    app : ∀ {Γ a b} → [ Γ ] (a ⇒ b) → [ Γ ] a → [ Γ ] b
    app f a = ⟨_,_⟩ f a ⋆ eval

    sucF : [ ⊤ ] (↑ nat ⇒ ↑ nat)
    sucF = lam (π₂ ⋆ gen su)

    twice : ∀ {Γ} → [ Γ ] ((↑ nat ⇒ ↑ nat) ⇒ (↑ nat ⇒ ↑ nat))
    twice = lam (lam (app (π₁ ⋆ π₂) (app (π₁ ⋆ π₂) π₂)))

    _ : can ((⟨_,_⟩ (＂ 1 ＂) (gen tr) ⋆ π₁) ⋆ gen su) .fst ≡ 2
    _ = refl

    _ : can (app sucF (＂ 2 ＂)) .fst ≡ 3
    _ = refl

    _ : can (app (app twice sucF) (＂ 0 ＂)) .fst ≡ 2
    _ = refl

    ev : Functor C (SET ℓ-zero)
    ev = rec OB QUIVER SETCCC CanonicalForm
      λ { tr _ → true ; fl _ → false ; ze _ → 0 ; su → suc }

    _ : Functor.F-hom ev (app (app twice sucF) (＂ 0 ＂)) tt* ≡ 2
    _ = refl
