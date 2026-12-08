{-

  Experiment: Bool/Nat canonicity for the free category, glued along
  dependent sets rather than Codomain SET.

  - ChosenFibre: fibres carry a chosen reindexing (CRSETᴰ).
  - Transport: plain SETᴰ with transport reindexing, as a control.

-}
{-# OPTIONS --lossy-unification #-}
module Gluing.Category.BoolNatCanonicity.DependentSet where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function hiding (_∘_)
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv.Dependent.More

open import Cubical.Data.Bool
open import Cubical.Data.Nat
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.Data.Quiver.Base

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Free.Category.Forded as Free

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Sets.Base
open import Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Base

open import Gluing.Category.BoolNatCanonicity
  hiding (S ; can ; eval ; evalNat-＂_＂ ; canonicity-bool ; canonicity-nat)

open Category
open Section
open QuiverOver
open ReindOver

private
  FQ = FreeCat QUIVER
  module FQ = Category FQ

Can : ∀ o → FQ [ ⊤ , o ] → hSet ℓ-zero
Can o e .fst = fiber (quoteCanonicalForm {o}) e
Can o e .snd =
  isSetΣ (CanonicalForm o .snd) (λ _ → isProp→isSet (FQ.isSetHom _ _))

CanReind : ∀ o → ReindOver (λ e → ⟨ Can o e ⟩)
CanReind o .reind⟨_⟩ e (c , p) = c , p ∙ e
CanReind o .reind-filler e (c , p) =
  ΣPathP (e , ΣPathP (refl , compPath-filler p e))

gen : ∀ (m : MOR) (e : FQ [ ⊤ , QUIVER .snd .dom m ])
  → ⟨ Can (QUIVER .snd .dom m) e ⟩
  → ⟨ Can (QUIVER .snd .cod m) (e ⋆⟨ FQ ⟩ ⇑ QUIVER m) ⟩
gen tr e (_ , p) = true , sym (FQ.⋆IdL _) ∙ cong (λ x → x ⋆⟨ FQ ⟩ [t]) p
gen fl e (_ , p) = false , sym (FQ.⋆IdL _) ∙ cong (λ x → x ⋆⟨ FQ ⟩ [f]) p
gen ze e (_ , p) = 0 , sym (FQ.⋆IdL _) ∙ cong (λ x → x ⋆⟨ FQ ⟩ [ze]) p
gen su e (n , p) = suc n , cong (λ x → x ⋆⟨ FQ ⟩ [su]) p

module ChosenFibre where
  S : Section (FQ [ ⊤ ,-]) (CRSETᴰ ℓ-zero ℓ-zero .ChosenReindCategoryᴰ.Cᴰ)
  S = elimLocal QUIVER (CRSETᴰ ℓ-zero ℓ-zero) _ (record
    { _$gᴰ_ = λ o → Can o , CanReind o
    ; _<$g>ᴰ_ = gen })

  can : ∀ {o} (e : FQ [ ⊤ , o ]) → fiber (quoteCanonicalForm {o}) e
  can {o} e =
    CanReind o .reind⟨_⟩ (FQ.⋆IdL e) (S .F-homᴰ e FQ.id (_ , refl))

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

  _ : can ((FQ.id ⋆⟨ FQ ⟩ ＂ 2 ＂) ⋆⟨ FQ ⟩ (FQ.id ⋆⟨ FQ ⟩ [su])) .fst ≡ 3
  _ = refl

  _ : can (FQ.id ⋆⟨ FQ ⟩ [f]) .fst ≡ false
  _ = refl

-- Control: plain SETᴰ. With the library's TransportReind the examples
-- below are stuck, because depReasoning.reind is opaque. With a
-- transparent subst they do reduce.
module Transport where
  open ChosenReind
  open ChosenReindCategoryᴰ

  SubstReind : ChosenReindCategoryᴰ (SET ℓ-zero) _ _
  SubstReind .Cᴰ = SETᴰ ℓ-zero ℓ-zero
  SubstReind .chosenReind .reind⟨_⟩ {a = P} {b = Q} e =
    subst (λ f → ∀ x → ⟨ P x ⟩ → ⟨ Q (f x) ⟩) e
  SubstReind .chosenReind .reind-filler {a = P} {b = Q} e fᴰ =
    subst-filler (λ f → ∀ x → ⟨ P x ⟩ → ⟨ Q (f x) ⟩) e fᴰ

  S : Section (FQ [ ⊤ ,-]) (SETᴰ ℓ-zero ℓ-zero)
  S = elimLocal QUIVER SubstReind _ (record
    { _$gᴰ_ = Can
    ; _<$g>ᴰ_ = gen })

  can : ∀ {o} (e : FQ [ ⊤ , o ]) → fiber (quoteCanonicalForm {o}) e
  can {o} e =
    CanReind o .reind⟨_⟩ (FQ.⋆IdL e) (S .F-homᴰ e FQ.id (_ , refl))

  _ : can ((FQ.id ⋆⟨ FQ ⟩ ＂ 2 ＂) ⋆⟨ FQ ⟩ (FQ.id ⋆⟨ FQ ⟩ [su])) .fst ≡ 3
  _ = refl

  _ : can (FQ.id ⋆⟨ FQ ⟩ [f]) .fst ≡ false
  _ = refl
