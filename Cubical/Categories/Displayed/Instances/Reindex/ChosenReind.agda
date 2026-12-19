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
import Cubical.Categories.Displayed.Instances.Reindex.Base as Reindex

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' ℓD ℓD' ℓDᴰ ℓDᴰ' : Level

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

  reindexChosenReind .ChosenReindCategoryᴰ.chosenReind .homReind =
    Dᴰ.homReindOver (F ⟪_⟫)

  reindexReind : ChosenReindCategoryᴰ C ℓDᴰ ℓDᴰ'
  reindexReind .ChosenReindCategoryᴰ.Cᴰ = Reindex.reindex Dᴰ.Cᴰ F
  reindexReind .ChosenReindCategoryᴰ.chosenReind .homReind =
    Dᴰ.homReindOver (F ⟪_⟫)

  private
    module R = ChosenReindNotation reindexChosenReind

  π : Functorᴰ F R.Cᴰ Dᴰ.Cᴰ
  π .F-obᴰ x = x
  π .F-homᴰ fᴰ = fᴰ
  π .F-idᴰ = symP (Dᴰ.reind-filler _ _)
  π .F-seqᴰ fᴰ gᴰ = symP (Dᴰ.reind-filler _ _)

  module _ {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} (Fᴰ : Functorᴰ F Cᴰ Dᴰ.Cᴰ) where
    introFⱽ : Functorⱽ Cᴰ R.Cᴰ
    introFⱽ .F-obᴰ = Fᴰ .F-obᴰ
    introFⱽ .F-homᴰ = Fᴰ .F-homᴰ
    introFⱽ .F-idᴰ =
      Dᴰ.rectifyOut (Dᴰ.F.≡in (Fᴰ .F-idᴰ) ∙ sym (Dᴰ.reind-∫≡ _ _))
    introFⱽ .F-seqᴰ fᴰ gᴰ =
      Dᴰ.rectifyOut (Dᴰ.F.≡in (Fᴰ .F-seqᴰ fᴰ gᴰ) ∙ sym (Dᴰ.reind-∫≡ _ _))

  π-FFᴰ : FullyFaithfulᴰ π
  π-FFᴰ f xᴰ yᴰ = (λ z → z) , (λ _ → refl) , (λ _ → refl)

  GlobalSectionReindex→Section : GlobalSection R.Cᴰ → Section F Dᴰ.Cᴰ
  GlobalSectionReindex→Section = compFunctorᴰGlobalSection π
