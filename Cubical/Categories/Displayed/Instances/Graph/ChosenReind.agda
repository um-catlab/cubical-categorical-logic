{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Graph.ChosenReind where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Dependent.More
open import Cubical.Foundations.Equiv.Dependent.ReindOver

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Bifunctor
open import Cubical.Categories.Profunctor.Relator
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Graph.Base
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryR
open import Cubical.Categories.Displayed.Instances.TotalCategory.ChosenReind

private
  variable
    ℓC ℓC' ℓD ℓD' ℓS : Level

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (R : C o-[ ℓS ]-* D) where
  open ChosenReind
  open ChosenReindCategoryᴰ using (chosenReind)

  GraphReind : ChosenReindCategoryᴰ (C ×C D) ℓS ℓS
  GraphReind .ChosenReindCategoryᴰ.Cᴰ = Graph R
  GraphReind .chosenReind .homReind {a = r} {s} =
    pathReindOver (λ fg → (R ⟪ fg .fst ⟫l) s) (λ fg → (R ⟪ fg .snd ⟫r) r)

  GraphFiber : Categoryᴰ C (ℓ-max ℓD ℓS) (ℓ-max ℓD' ℓS)
  GraphFiber = ∫Cᴰsr (Graph R)

  GraphFiberReind : ChosenReindCategoryᴰ C (ℓ-max ℓD ℓS) (ℓ-max ℓD' ℓS)
  GraphFiberReind = ∫CᴰsrReind GraphReind

  _ : ChosenReindCategoryᴰ.Cᴰ GraphFiberReind ≡ GraphFiber
  _ = refl

  private
    module GraphFiberReind = ChosenReindNotation GraphFiberReind

  _ : ∀ {x y} {f g : C [ x , y ]} {a b} (e : f ≡ g)
    (φ : GraphFiberReind.Hom[ f ][ a , b ])
    → GraphFiberReind.reind⟨ e ⟩ φ .fst ≡ φ .fst
  _ = λ e φ → refl
