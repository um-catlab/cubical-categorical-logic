{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Cartesian where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Pullback.Alt using (Pullbacks)
open import Cubical.Categories.Limits.LocallyCartesianClosed.Base
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Limits.BiCartesianClosedV
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Limits
open import Cubical.Categories.Displayed.Instances.Codomain.Colimits
open import Cubical.Categories.Displayed.Instances.Codomain.Fibration
open import Cubical.Categories.Displayed.Instances.Codomain.Closed
open import Cubical.Categories.Displayed.Instances.Codomain.Quantifier

private
  variable
    ℓC ℓC' : Level

module _ {C : Category ℓC ℓC'} (pb : Pullbacks C) where
  CartesianCategoryⱽCodomain : CartesianCategoryⱽ C _ _
  CartesianCategoryⱽCodomain = cartesiancategoryⱽ (Codomain C)
    TerminalsⱽCodomain (BinProductsⱽCodomain pb) (isFibrationCodomain pb)

module _ (CC : CartesianCategory ℓC ℓC')
  (pb : Pullbacks (CartesianCategory.C CC))
  (exps : SliceExponentials (CartesianCategory.C CC) pb) where
  open CartesianClosedCategoryⱽ
  open BiCartesianClosedCategoryⱽ

  CartesianClosedCategoryⱽCodomain : CartesianClosedCategoryⱽ CC _ _
  CartesianClosedCategoryⱽCodomain .CCⱽ = CartesianCategoryⱽCodomain pb
  CartesianClosedCategoryⱽCodomain .lrⱽ = AllLRⱽCodomain pb exps
  CartesianClosedCategoryⱽCodomain .expⱽ = ExponentialsⱽCodomain pb exps
  CartesianClosedCategoryⱽCodomain .forallⱽ =
    UniversalQuantifiersCodomain pb exps (CartesianCategory.bp CC)

  BiCartesianClosedCategoryⱽCodomain :
    Initial' (CartesianCategory.C CC)
    → BinCoProducts (CartesianCategory.C CC)
    → BiCartesianClosedCategoryⱽ CC _ _
  BiCartesianClosedCategoryⱽCodomain init bcp .CCCⱽ =
    CartesianClosedCategoryⱽCodomain
  BiCartesianClosedCategoryⱽCodomain init bcp .initⱽ =
    InitialsⱽCodomain init
  BiCartesianClosedCategoryⱽCodomain init bcp .bcpⱽ =
    BinCoProductsⱽCodomain bcp
  BiCartesianClosedCategoryⱽCodomain init bcp .opcartesianLifts =
    isOpfibrationCodomain
