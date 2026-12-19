{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.HLevels.ChosenReind where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Foundations.Equiv.Dependent.More
open import Cubical.Foundations.Equiv.Dependent.ReindOver

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.HLevels
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Terminal.Base
open import Cubical.Categories.Displayed.Instances.PropertyOver

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' ℓP : Level

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  open ChosenReind
  open ChosenReindCategoryᴰ using (chosenReind)
  private
    module Cᴰ = Categoryᴰ Cᴰ

  ContrHomsReind : hasContrHoms Cᴰ → ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ'
  ContrHomsReind contrHoms .ChosenReindCategoryᴰ.Cᴰ = Cᴰ
  ContrHomsReind contrHoms .chosenReind .homReind {a = a} {b} =
    contrReindOver λ f → contrHoms f a b

module _ (C : Category ℓC ℓC') where
  UnitᴰReind : ChosenReindCategoryᴰ C ℓ-zero ℓ-zero
  UnitᴰReind = ContrHomsReind (Unitᴰ C) hasContrHomsUnitᴰ

  module _ (P : Category.ob C → Type ℓP) where
    PropertyOverReind : ChosenReindCategoryᴰ C ℓP ℓ-zero
    PropertyOverReind =
      ContrHomsReind (PropertyOver C P) (hasContrHomsPropertyOver C P)

    private
      module PropertyOverReind = ChosenReindNotation PropertyOverReind

    _ : ∀ {x y} {f g : C [ x , y ]} {a b} (e : f ≡ g)
      (fᴰ : PropertyOverReind.Hom[ f ][ a , b ])
      → PropertyOverReind.reind⟨_⟩ {a = a} {b} e fᴰ ≡ fᴰ
    _ = λ e fᴰ → refl
