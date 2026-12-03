-- The Set/StateAlg unary CBPV model as a multiplicative-additive CBPV
-- category.
{-# OPTIONS --prop --lossy-unification #-}
module
  Cubical.Categories.Displayed.CBPV.Unary.Instances.StateAlg.MultiplicativeAdditive
  where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma

open import Cubical.Categories.Displayed.CBPV.Unary.MultiplicativeAdditive
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.StateAlg.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.StateAlg.Vertical
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.StateAlg.Additive

module _ (ℓ : Level) where
  StateAlgMultAddCBPVEq : MultAddCBPVCatEq (ℓ-suc ℓ) ℓ
  StateAlgMultAddCBPVEq = StateAlgCBPVEq , StateAlgHasAddEq ℓ

  StateAlgMultAddCBPV : MultAddCBPVCat (ℓ-suc ℓ) ℓ
  StateAlgMultAddCBPV = forgetMultAddEq StateAlgMultAddCBPVEq

  StateAlgMultAddCBPVⱽ :
    MultAddCBPVCatⱽ (StateAlgMultAddCBPV .fst .fst) (ℓ-suc ℓ) ℓ
  StateAlgMultAddCBPVⱽ = StateAlgCBPVⱽ , StateAlgHasAddⱽ ℓ
