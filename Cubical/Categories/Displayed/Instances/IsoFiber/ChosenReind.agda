{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.IsoFiber.ChosenReind where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Arrow.Base
open import Cubical.Categories.Displayed.Instances.IsoFiber.Base
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.TotalCategory.ChosenReind

private
  variable
    ℓC ℓC' ℓD ℓD' : Level

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (F : Functor C D) where
  IsoFiberReind : ChosenReindCategoryᴰ D (ℓ-max ℓC ℓD') (ℓ-max ℓC' ℓD')
  IsoFiberReind = ∫CᴰsrReind {C = D} {D = C}
    (reindexReind (TransportReind (Iso D)) (Id {C = D} ×F F))

  _ : ChosenReindCategoryᴰ.Cᴰ IsoFiberReind ≡ IsoFiber F
  _ = refl

  private
    module IsoFiberReind = ChosenReindNotation IsoFiberReind

  _ : ∀ {x y} {f g : D [ x , y ]} {a b} (e : f ≡ g)
    (φ : IsoFiberReind.Hom[ f ][ a , b ])
    → IsoFiberReind.reind⟨ e ⟩ φ .fst ≡ φ .fst
  _ = λ e φ → refl
