{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.TotalCategory.ChosenReind where

open import Cubical.Foundations.Prelude
import      Cubical.Data.Equality as Eq

open import Cubical.Data.Sigma

open import Cubical.Foundations.Equiv.Dependent.More
open import Cubical.Foundations.Equiv.Dependent.ReindOver

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.BinProduct as BinProduct
open import Cubical.Categories.Instances.TotalCategory
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.TotalCategory
open import Cubical.Categories.Displayed.Instances.Weaken.Properties
open import Cubical.Categories.Displayed.Instances.Weaken.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.Eq.ChosenReind
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryR
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryL

private
  variable
    ℓC ℓC' ℓD ℓD' ℓCᴰ ℓCᴰ' ℓDᴰ ℓDᴰ' : Level

module _ {C : Category ℓC ℓC'}
  (Cᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ')
  (Dᴰ : ChosenReindCategoryᴰ (∫C (ChosenReindCategoryᴰ.Cᴰ Cᴰ)) ℓDᴰ ℓDᴰ')
  where
  open ChosenReind
  open ChosenReindCategoryᴰ using (chosenReind)
  private
    module Cᴰ = ChosenReindNotation Cᴰ
    module Dᴰ = ChosenReindNotation Dᴰ

  ∫CᴰReind : ChosenReindCategoryᴰ C (ℓ-max ℓCᴰ ℓDᴰ) (ℓ-max ℓCᴰ' ℓDᴰ')
  ∫CᴰReind .ChosenReindCategoryᴰ.Cᴰ = ∫Cᴰ Cᴰ.Cᴰ Dᴰ.Cᴰ
  ∫CᴰReind .chosenReind .homReind = ΣReindOver Cᴰ.homReind Dᴰ.homReind

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} where
  ∫CᴰsrReind : ChosenReindCategoryᴰ (C ×C D) ℓCᴰ ℓCᴰ'
    → ChosenReindCategoryᴰ C (ℓ-max ℓD ℓCᴰ) (ℓ-max ℓD' ℓCᴰ')
  ∫CᴰsrReind Cᴰ .ChosenReindCategoryᴰ.Cᴰ = ∫Cᴰsr (ChosenReindCategoryᴰ.Cᴰ Cᴰ)
  ∫CᴰsrReind Cᴰ .ChosenReindCategoryᴰ.chosenReind =
    ∫CᴰReind (weakenReind C D)
      (eqReindexChosenReind Cᴰ ∫wk→× Eq.refl (λ _ _ → Eq.refl))
      .ChosenReindCategoryᴰ.chosenReind

  _ : ∀ (Cᴰ : ChosenReindCategoryᴰ (C ×C D) ℓCᴰ ℓCᴰ')
    → ChosenReindCategoryᴰ.Cᴰ (∫CᴰsrReind Cᴰ)
      ≡ ∫Cᴰsr (ChosenReindCategoryᴰ.Cᴰ Cᴰ)
  _ = λ Cᴰ → refl

  ∫CᴰslReind : ChosenReindCategoryᴰ (D ×C C) ℓCᴰ ℓCᴰ'
    → ChosenReindCategoryᴰ C (ℓ-max ℓD ℓCᴰ) (ℓ-max ℓD' ℓCᴰ')
  ∫CᴰslReind Cᴰ .ChosenReindCategoryᴰ.Cᴰ =
    ∫Cᴰsl {C = C} {D = D} (ChosenReindCategoryᴰ.Cᴰ Cᴰ)
  ∫CᴰslReind Cᴰ .ChosenReindCategoryᴰ.chosenReind =
    ∫CᴰReind (weakenReind C D)
      (eqReindexChosenReind Cᴰ (BinProduct.Sym {C = C} {D = D} ∘F ∫wk→×)
        Eq.refl (λ _ _ → Eq.refl))
      .ChosenReindCategoryᴰ.chosenReind

  _ : ∀ (Cᴰ : ChosenReindCategoryᴰ (D ×C C) ℓCᴰ ℓCᴰ')
    → ChosenReindCategoryᴰ.Cᴰ (∫CᴰslReind Cᴰ)
      ≡ ∫Cᴰsl {C = C} {D = D} (ChosenReindCategoryᴰ.Cᴰ Cᴰ)
  _ = λ Cᴰ → refl
