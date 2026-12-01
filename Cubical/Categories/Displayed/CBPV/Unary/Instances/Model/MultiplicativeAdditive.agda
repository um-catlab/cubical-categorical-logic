-- The Set/Model unary CBPV model as a multiplicative-additive CBPV category.
{-# OPTIONS --prop --lossy-unification #-}
module
  Cubical.Categories.Displayed.CBPV.Unary.Instances.Model.MultiplicativeAdditive
  where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma

open import Cubical.Algebra.Theory.Base

open import Cubical.Categories.Displayed.Instances.Algebra.Model
open import Cubical.Categories.Displayed.CBPV.Unary.MultiplicativeAdditive
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Model.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Model.Multiplicative
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Model.Additive

private
  variable
    ℓO ℓA ℓE ℓEA : Level

module _ (T : Theory ℓO ℓA ℓE ℓEA) where
  private
    L = ModelLevel T

  ModelMultAddCBPVEq : MultAddCBPVCatEq (ℓ-suc L) L
  ModelMultAddCBPVEq = ModelCBPVEq T , ModelHasAddEq T

  ModelMultAddCBPV : MultAddCBPVCat (ℓ-suc L) L
  ModelMultAddCBPV = forgetMultAddEq ModelMultAddCBPVEq

  ModelMultAddCBPVⱽ :
    MultAddCBPVCatⱽ (ModelMultAddCBPV .fst .fst) (ℓ-suc L) L
  ModelMultAddCBPVⱽ = ModelCBPVⱽ T , ModelHasAddⱽ T
