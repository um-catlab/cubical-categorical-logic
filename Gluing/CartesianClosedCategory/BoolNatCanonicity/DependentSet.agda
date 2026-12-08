{-

  Bool/Nat canonicity for the free cartesian closed category, glued
  along dependent sets with a chosen reindexing on the fibres.

-}
{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.BoolNatCanonicity.DependentSet where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure hiding (⟨_⟩)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels

open import Cubical.Data.Bool
open import Cubical.Data.Nat
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.Data.Quiver.Base
import Cubical.Data.Equality as Eq

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.CartesianClosed.Base
open import Cubical.Categories.Limits.Terminal.More

open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Base
open import Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Properties

open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver as FreeCCC
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Forded as FreeCCC

open import Gluing.Canonicity
open import Gluing.CartesianClosedCategory.BoolNatCanonicity.Forded
  hiding (S ; can ; evalNat-＂_＂ ; canonicity-bool ; canonicity-nat)

open Category
open Functor
open Section
open QuiverOver

private
  FREECCC = FreeCartesianClosedCategory ×⇒QUIVER
  module FREECCC = CartesianClosedCategory FREECCC

  constOnTop : ∀ {o} (e : FREECCC.Hom[ ⊤ , ⊤ ]) (g : FREECCC.Hom[ ⊤ , o ])
    → e ⋆ₑ g ≡ g
  constOnTop e g =
    cong₂ _⋆ₑ_ (⊤→⊤IsId FREECCC.term e) refl ∙ FREECCC.⋆IdL _

Can : ∀ o → CRSetᴰ ℓ-zero (FREECCC.Hom[ ⊤ , ↑ o ] , FREECCC.isSetHom)
Can o .fst e .fst = fiber (quoteCanonicalForm {o}) e
Can o .fst e .snd =
  isSetΣ (CanonicalForm o .snd) (λ _ → isProp→isSet (FREECCC.isSetHom _ _))
Can o .snd = mkReindOver
  (λ e (c , p) → c , p ∙ e)
  (λ (c , p) → ΣPathP (refl , sym (rUnit p)))

S : Section (FREECCC.C [ ⊤ ,-])
  (CartesianClosedCategoryⱽ.Cᴰ (CRSETᴰCCCⱽ {ℓ-zero}))
S = FreeCCC.elimLocal ×⇒QUIVER
  (CorepCartesian FREECCC.CC ⊤)
  CRSETᴰCCCⱽ (mkElimInterpᴰ
  Can
  λ { tr → λ z _ → true , sym (constOnTop z [t])
    ; fl → λ z _ → false , sym (constOnTop z [f])
    ; ze → λ z _ → 0 , sym (constOnTop z [ze])
    ; su → λ z (n , p) → suc n , cong (_⋆ₑ [su]) p
    })

can : ∀ {o} (e : FREECCC.Hom[ ⊤ , ↑ o ]) → fiber quoteCanonicalForm e
can {o} e = reindCR (Can o) (FREECCC.⋆IdL e) (S .F-homᴰ e FREECCC.id tt*)

evalNat-＂_＂ : ∀ n → can ＂ n ＂ .fst ≡ n
evalNat-＂_＂ zero = refl
evalNat-＂_＂ (suc n) = cong suc (evalNat-＂_＂ n)

canonicity-bool : Iso [bool] Bool
canonicity-bool .Iso.fun e = can e .fst
canonicity-bool .Iso.inv = quoteCanonicalForm
canonicity-bool .Iso.sec false = refl
canonicity-bool .Iso.sec true = refl
canonicity-bool .Iso.ret e = can e .snd

canonicity-nat : Iso [nat] ℕ
canonicity-nat .Iso.fun e = can e .fst
canonicity-nat .Iso.inv = quoteCanonicalForm
canonicity-nat .Iso.sec = evalNat-＂_＂
canonicity-nat .Iso.ret e = can e .snd

private
  module Examples where
    app : ∀ {Γ A B} → Expr ×⇒QUIVER Γ (A ⇒ B) → Expr ×⇒QUIVER Γ A
      → Expr ×⇒QUIVER Γ B
    app f a = ⟨ f , a ⟩ Eq.refl ⋆ₑ eval Eq.refl Eq.refl

    sucF : Expr ×⇒QUIVER ⊤ ((↑ nat) ⇒ (↑ nat))
    sucF = lam (π₂ Eq.refl Eq.refl ⋆ₑ [su]) Eq.refl

    twice : ∀ {Γ}
      → Expr ×⇒QUIVER Γ (((↑ nat) ⇒ (↑ nat)) ⇒ ((↑ nat) ⇒ (↑ nat)))
    twice = lam (lam (app (π₁ Eq.refl Eq.refl ⋆ₑ π₂ Eq.refl Eq.refl)
      (app (π₁ Eq.refl Eq.refl ⋆ₑ π₂ Eq.refl Eq.refl) (π₂ Eq.refl Eq.refl)))
      Eq.refl) Eq.refl

    _ : can (＂ 2 ＂) .fst ≡ 2
    _ = refl

    _ : can (app sucF (＂ 2 ＂)) .fst ≡ 3
    _ = refl

    _ : can (app (app twice sucF) (＂ 0 ＂)) .fst ≡ 2
    _ = refl
