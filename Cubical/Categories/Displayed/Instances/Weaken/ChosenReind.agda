{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Weaken.ChosenReind where

open import Cubical.Foundations.Prelude

open import Cubical.Foundations.Equiv.Dependent.More
open import Cubical.Foundations.Equiv.Dependent.ReindOver

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Weaken.Base

private
  variable
    ℓC ℓC' ℓD ℓD' : Level

module _ (C : Category ℓC ℓC') (D : Category ℓD ℓD') where
  open ChosenReind
  open ChosenReindCategoryᴰ using (chosenReind)

  weakenReind : ChosenReindCategoryᴰ C ℓD ℓD'
  weakenReind .ChosenReindCategoryᴰ.Cᴰ = weaken C D
  weakenReind .chosenReind .homReind = constReindOver
