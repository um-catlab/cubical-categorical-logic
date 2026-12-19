{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.BinProduct.ChosenReind where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma

open import Cubical.Foundations.Equiv.Dependent.More
open import Cubical.Foundations.Equiv.Dependent.ReindOver

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.BinProduct
open import Cubical.Categories.Displayed.ChosenReind

private
  variable
    ℓC ℓC' ℓC₀ ℓC₀' ℓC₁ ℓC₁' ℓD₀ ℓD₀' ℓD₁ ℓD₁' : Level

open ChosenReind
open ChosenReindCategoryᴰ using (chosenReind)

module _ {C₀ : Category ℓC₀ ℓC₀'} {C₁ : Category ℓC₁ ℓC₁'}
  (D₀ : ChosenReindCategoryᴰ C₀ ℓD₀ ℓD₀')
  (D₁ : ChosenReindCategoryᴰ C₁ ℓD₁ ℓD₁')
  where
  private
    module D₀ = ChosenReindNotation D₀
    module D₁ = ChosenReindNotation D₁

  _×CᴰReind_ : ChosenReindCategoryᴰ (C₀ ×C C₁) _ _
  _×CᴰReind_ .ChosenReindCategoryᴰ.Cᴰ = D₀.Cᴰ ×Cᴰ D₁.Cᴰ
  _×CᴰReind_ .chosenReind .homReind =
    ×ReindOver (D₀.homReindOver fst) (D₁.homReindOver snd)

module _ {C : Category ℓC ℓC'}
  (D₀ : ChosenReindCategoryᴰ C ℓD₀ ℓD₀')
  (D₁ : ChosenReindCategoryᴰ C ℓD₁ ℓD₁')
  where
  private
    module D₀ = ChosenReindNotation D₀
    module D₁ = ChosenReindNotation D₁

  _×ᴰReind_ : ChosenReindCategoryᴰ C _ _
  _×ᴰReind_ .ChosenReindCategoryᴰ.Cᴰ = D₀.Cᴰ ×ᴰ D₁.Cᴰ
  _×ᴰReind_ .chosenReind .homReind = ×ReindOver D₀.homReind D₁.homReind
