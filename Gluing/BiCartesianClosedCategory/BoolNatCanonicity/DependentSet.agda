{-

  Bool/Nat canonicity for the free bicartesian closed category, glued
  along dependent sets with a chosen reindexing on the fibres.

-}
{-# OPTIONS --lossy-unification #-}
module Gluing.BiCartesianClosedCategory.BoolNatCanonicity.DependentSet where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels

open import Cubical.Data.Bool
open import Cubical.Data.Nat hiding (_+_)
open import Cubical.Data.Sum using (_⊎_ ; inl ; inr)
open import Cubical.Data.Unit
open import Cubical.Data.Sigma hiding (_×_)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.BiCartesianClosed.Base
open import Cubical.Categories.Limits.Terminal.More

open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Limits.BiCartesianClosedV
open import Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Base
open import Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Properties

open import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Forded as FreeBiCCC
  renaming ([_,_] to [_,+_])
open import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Quiver

open import Gluing.Canonicity
open import Gluing.BiCartesianClosedCategory.BoolNatCanonicity.Forded
  hiding (S ; can ; evalClosedTerm ; evalNat-＂_＂
         ; canonicity-bool ; canonicity-nat)

open Section

private
  FREEBICCC = FreeBiCartesianClosedCategory +×⇒QUIVER
  module FREEBICCC = BiCartesianClosedCategory FREEBICCC

  constOnTop : ∀ {o} (e : FREEBICCC.Hom[ ⊤ , ⊤ ]) (g : FREEBICCC.Hom[ ⊤ , o ])
    → g ≡ e ⋆ₑ g
  constOnTop e g = sym
    (cong₂ _⋆ₑ_ (⊤→⊤IsId FREEBICCC.term e) refl ∙ FREEBICCC.⋆IdL _)

Can : ∀ o → CRSetᴰ ℓ-zero (FREEBICCC.Hom[ ⊤ , ↑ o ] , FREEBICCC.isSetHom)
Can o .fst e .fst = fiber (quoteCanonicalForm {o}) e
Can o .fst e .snd =
  isSetΣ (CanonicalForm o .snd) (λ _ → isProp→isSet (FREEBICCC.isSetHom _ _))
Can o .snd = mkReindOver
  (λ e (c , p) → c , p ∙ e)
  (λ (c , p) → ΣPathP (refl , sym (rUnit p)))

S : Section (FREEBICCC.C [ ⊤ ,-])
  (BiCartesianClosedCategoryⱽ.Cᴰ (CRSETᴰBCCCⱽ {ℓ-zero}))
S = FreeBiCCC.elimLocal +×⇒QUIVER
  (CorepCartesian FREEBICCC.CC ⊤)
  CRSETᴰBCCCⱽ (mkElimInterpᴰ
  Can
  λ { tr → λ z _ → true , constOnTop z [t]
    ; fl → λ z _ → false , constOnTop z [f]
    ; ze → λ z _ → 0 , constOnTop z [ze]
    ; su → λ z (n , p) → suc n , cong (_⋆ₑ [su]) p
    })

-- the logical relation holds of every closed term
can : ∀ {o} (e : FREEBICCC.Hom[ ⊤ , o ]) → S .F-obᴰ o .fst e .fst
can {o} e =
  reindCR (S .F-obᴰ o) (FREEBICCC.⋆IdL e) (S .F-homᴰ e FREEBICCC.id tt*)

evalClosedTerm : ∀ {o} → (FREEBICCC.C [ ⊤ , ↑ o ]) → CanonicalForm o .fst
evalClosedTerm e = can e .fst

evalNat-＂_＂ : ∀ n → evalClosedTerm ＂ n ＂ ≡ n
evalNat-＂ zero ＂ = refl
evalNat-＂ suc n ＂ = cong suc (evalNat-＂_＂ n)

canonicity-bool : Iso [bool] Bool
canonicity-bool .Iso.fun = evalClosedTerm
canonicity-bool .Iso.inv = quoteCanonicalForm
canonicity-bool .Iso.sec false = refl
canonicity-bool .Iso.sec true = refl
canonicity-bool .Iso.ret e = can e .snd

canonicity-nat : Iso [nat] ℕ
canonicity-nat .Iso.fun = evalClosedTerm
canonicity-nat .Iso.inv = quoteCanonicalForm
canonicity-nat .Iso.sec = evalNat-＂_＂
canonicity-nat .Iso.ret e = can e .snd

private
  module Examples where
    E = Expr +×⇒QUIVER

    app : ∀ {Γ A B} → E Γ (A ⇒ B) → E Γ A → E Γ B
    app f a = ⟨ f , a ⟩' ⋆ₑ eval'

    sucF : E ⊤ ((↑ nat) ⇒ (↑ nat))
    sucF = lam' (π₂' ⋆ₑ [su])

    notB : E ((↑ bool) + (↑ bool)) (↑ bool)
    notB = [ !ₑ' ⋆ₑ [f] , !ₑ' ⋆ₑ [t] ]'

    _ : evalClosedTerm (app sucF ＂ 2 ＂) ≡ 3
    _ = refl

    _ : evalClosedTerm (([t] ⋆ₑ σ₁') ⋆ₑ notB) ≡ false
    _ = refl

    _ : evalClosedTerm (([t] ⋆ₑ σ₂') ⋆ₑ notB) ≡ true
    _ = refl

    -- a sum is a tagged summand, stored with its own index
    canonSum : E ⊤ ((↑ bool) + (↑ nat)) → Bool ⊎ ℕ
    canonSum e = step (can e)
      where
      step : _ → Bool ⊎ ℕ
      step (inl (_ , _ , b , _)) = inl b
      step (inr (_ , _ , n , _)) = inr n

    _ : canonSum (app sucF ＂ 1 ＂ ⋆ₑ σ₂') ≡ inr 2
    _ = refl

    _ : canonSum ([t] ⋆ₑ σ₁') ≡ inl true
    _ = refl
