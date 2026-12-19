{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.GenElt.Cartesian where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Pullback.Alt using (Pullbacks)
open import Cubical.Categories.Limits.LocallyCartesianClosed
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Limits.BiCartesianClosedV
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Limits
open import Cubical.Categories.Displayed.Instances.GenElt.Colimits
open import Cubical.Categories.Displayed.Instances.GenElt.Fibration
open import Cubical.Categories.Displayed.Instances.GenElt.Closed
open import Cubical.Categories.Displayed.Instances.GenElt.Quantifier

private
  variable
    ℓC ℓC' : Level

module _ {C : Category ℓC ℓC'} (pb : Pullbacks C) where
  CartesianCategoryⱽGENELT : CartesianCategoryⱽ C _ _
  CartesianCategoryⱽGENELT = cartesiancategoryⱽ (GENELTReind C)
    TerminalsⱽGENELT (BinProductsⱽGENELT pb) (isFibrationGENELT pb)

module _ (CC : CartesianCategory ℓC ℓC')
  (pb : Pullbacks (CartesianCategory.C CC))
  (exps : SliceExponentials (CartesianCategory.C CC) pb) where
  open CartesianClosedCategoryⱽ
  open BiCartesianClosedCategoryⱽ

  CartesianClosedCategoryⱽGENELT : CartesianClosedCategoryⱽ CC _ _
  CartesianClosedCategoryⱽGENELT .CCⱽ = CartesianCategoryⱽGENELT pb
  CartesianClosedCategoryⱽGENELT .lrⱽ = AllLRⱽGENELT pb
  CartesianClosedCategoryⱽGENELT .expⱽ = ExponentialsⱽGENELT pb exps
  CartesianClosedCategoryⱽGENELT .forallⱽ =
    UniversalQuantifiersGENELT CC pb exps

  BiCartesianClosedCategoryⱽGENELT :
    Initial' (CartesianCategory.C CC)
    → BinCoProducts (CartesianCategory.C CC)
    → BiCartesianClosedCategoryⱽ CC _ _
  BiCartesianClosedCategoryⱽGENELT init bcp .CCCⱽ =
    CartesianClosedCategoryⱽGENELT
  BiCartesianClosedCategoryⱽGENELT init bcp .initⱽ =
    InitialsⱽGENELT init
  BiCartesianClosedCategoryⱽGENELT init bcp .bcpⱽ =
    BinCoProductsⱽGENELT bcp
  BiCartesianClosedCategoryⱽGENELT init bcp .opcartesianLifts =
    isOpfibrationGENELT
