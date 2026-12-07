module Cubical.Categories.Limits.LocallyCartesianClosed where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Exponentials.Small
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Pullback.Alt

private
  variable
    ℓ ℓ' : Level

module _ (C : Category ℓ ℓ') (pb : Pullbacks C) where
  SliceBinProducts : ∀ m → BinProducts (C / m)
  SliceBinProducts m (a , b) = pb (a .snd) (b .snd)

  SliceExponentials : Type _
  SliceExponentials = ∀ m → AllExponentiable (C / m) (SliceBinProducts m)
