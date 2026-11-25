{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Cartesian where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Limits.Pullback.Alt using (Pullbacks)
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Limits
open import Cubical.Categories.Displayed.Instances.Codomain.Fibration

private
  variable
    ℓC ℓC' : Level

module _ {C : Category ℓC ℓC'} (pb : Pullbacks C) where
  CartesianCategoryⱽCodomain : CartesianCategoryⱽ C _ _
  CartesianCategoryⱽCodomain = cartesiancategoryⱽ (Codomain C)
    TerminalsⱽCodomain (BinProductsⱽCodomain pb) (isFibrationCodomain pb)
