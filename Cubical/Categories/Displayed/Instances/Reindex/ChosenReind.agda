{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Reindex.ChosenReind where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Functor.More
open import Cubical.Categories.Displayed.Section.Base

private
  variable
    ℓC ℓC' ℓD ℓD' ℓDᴰ ℓDᴰ' : Level

open Functor
open Functorᴰ

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (Dᴰ : ChosenReindCategoryᴰ D ℓDᴰ ℓDᴰ') (F : Functor C D)
  where
  private
    module C = Category C
    module D = Category D
    module Dᴰ = ChosenReindNotation Dᴰ

  open Categoryᴰ
  open ChosenReind

  reindexChosenReind : ChosenReindCategoryᴰ C ℓDᴰ ℓDᴰ'
  reindexChosenReind .ChosenReindCategoryᴰ.Cᴰ .ob[_] x = Dᴰ.ob[ F ⟅ x ⟆ ]
  reindexChosenReind .ChosenReindCategoryᴰ.Cᴰ .Hom[_][_,_] f a b =
    Dᴰ.Hom[ F ⟪ f ⟫ ][ a , b ]
  reindexChosenReind .ChosenReindCategoryᴰ.Cᴰ .idᴰ =
    Dᴰ.reind⟨ sym (F .F-id) ⟩ Dᴰ.idᴰ
  reindexChosenReind .ChosenReindCategoryᴰ.Cᴰ ._⋆ᴰ_ {f = f} {g = g} fᴰ gᴰ =
    Dᴰ.reind⟨ sym (F .F-seq f g) ⟩ (fᴰ Dᴰ.⋆ᴰ gᴰ)
  reindexChosenReind .ChosenReindCategoryᴰ.Cᴰ .⋆IdLᴰ fᴰ = Dᴰ.rectifyOut
    (Dᴰ.reind-∫≡ _ _ ∙ Dᴰ.⟨ Dᴰ.reind-∫≡ _ _ ⟩⋆⟨ refl ⟩ ∙ Dᴰ.⋆IdL (_ , fᴰ))
  reindexChosenReind .ChosenReindCategoryᴰ.Cᴰ .⋆IdRᴰ fᴰ = Dᴰ.rectifyOut
    (Dᴰ.reind-∫≡ _ _ ∙ Dᴰ.⟨ refl ⟩⋆⟨ Dᴰ.reind-∫≡ _ _ ⟩ ∙ Dᴰ.⋆IdR (_ , fᴰ))
  reindexChosenReind .ChosenReindCategoryᴰ.Cᴰ .⋆Assocᴰ fᴰ gᴰ hᴰ =
    Dᴰ.rectifyOut
      (Dᴰ.reind-∫≡ _ _
      ∙ Dᴰ.⟨ Dᴰ.reind-∫≡ _ _ ⟩⋆⟨ refl ⟩
      ∙ Dᴰ.⋆Assoc (_ , fᴰ) (_ , gᴰ) (_ , hᴰ)
      ∙ sym Dᴰ.⟨ refl ⟩⋆⟨ Dᴰ.reind-∫≡ _ _ ⟩
      ∙ sym (Dᴰ.reind-∫≡ _ _))
  reindexChosenReind .ChosenReindCategoryᴰ.Cᴰ .isSetHomᴰ = Dᴰ.isSetHomᴰ

  reindexChosenReind .ChosenReindCategoryᴰ.chosenReind .reind⟨_⟩ e =
    Dᴰ.reind⟨ cong (F ⟪_⟫) e ⟩
  reindexChosenReind .ChosenReindCategoryᴰ.chosenReind .reind-filler e =
    Dᴰ.reind-filler (cong (F ⟪_⟫) e)

  private
    module R = ChosenReindNotation reindexChosenReind

  reindexCatIsoⱽChosenReind : ∀ {x} {a b : Dᴰ.ob[ F ⟅ x ⟆ ]}
    → CatIsoⱽ Dᴰ.Cᴰ a b → CatIsoⱽ R.Cᴰ a b
  reindexCatIsoⱽChosenReind i .fst = Dᴰ.reind⟨ sym (F .F-id) ⟩ (i .fst)
  reindexCatIsoⱽChosenReind i .snd .isIsoᴰ.invᴰ =
    Dᴰ.reind⟨ sym (F .F-id) ⟩ (i .snd .isIsoᴰ.invᴰ)
  reindexCatIsoⱽChosenReind i .snd .isIsoᴰ.secᴰ = Dᴰ.rectifyOut
    (Dᴰ.reind-∫≡ _ _ ∙ Dᴰ.⟨ Dᴰ.reind-∫≡ _ _ ⟩⋆⟨ Dᴰ.reind-∫≡ _ _ ⟩
    ∙ Dᴰ.F.≡in (i .snd .isIsoᴰ.secᴰ) ∙ sym (Dᴰ.reind-∫≡ _ _))
  reindexCatIsoⱽChosenReind i .snd .isIsoᴰ.retᴰ = Dᴰ.rectifyOut
    (Dᴰ.reind-∫≡ _ _ ∙ Dᴰ.⟨ Dᴰ.reind-∫≡ _ _ ⟩⋆⟨ Dᴰ.reind-∫≡ _ _ ⟩
    ∙ Dᴰ.F.≡in (i .snd .isIsoᴰ.retᴰ) ∙ sym (Dᴰ.reind-∫≡ _ _))

  πChosenReind : Functorᴰ F R.Cᴰ Dᴰ.Cᴰ
  πChosenReind .F-obᴰ x = x
  πChosenReind .F-homᴰ fᴰ = fᴰ
  πChosenReind .F-idᴰ = symP (Dᴰ.reind-filler _ _)
  πChosenReind .F-seqᴰ fᴰ gᴰ = symP (Dᴰ.reind-filler _ _)

  π-FFᴰChosenReind : FullyFaithfulᴰ πChosenReind
  π-FFᴰChosenReind f xᴰ yᴰ = (λ z → z) , (λ _ → refl) , (λ _ → refl)

  GlobalSectionReindex→SectionChosenReind : GlobalSection R.Cᴰ →
    Section F Dᴰ.Cᴰ
  GlobalSectionReindex→SectionChosenReind = compFunctorᴰGlobalSection
    πChosenReind
