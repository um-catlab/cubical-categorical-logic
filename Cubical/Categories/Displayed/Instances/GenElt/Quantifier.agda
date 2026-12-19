{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.GenElt.Quantifier where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import
  Cubical.Categories.Presheaf.Constructions.BinProduct.LocalRepresentability
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Pullback.Alt
open import Cubical.Categories.Limits.LocallyCartesianClosed
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.UniversalQuantifier
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Fibration
open import Cubical.Categories.Displayed.Instances.Graph.Fibration
open import Cubical.Categories.Displayed.Instances.Graph.Quantifier
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Presheaf.Constructions.Reindex
  using (preservesUniversalElement→UniversalElement)
open import Cubical.Categories.Displayed.Instances.Graph.Presheaf
  using (Element)
open import Cubical.Categories.Instances.TotalCategory using (∫C)
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Displayed.Instances.Comma.Properties
open import Cubical.Foundations.Isomorphism hiding (isIso)

private
  variable
    ℓC ℓC' ℓD ℓD' : Level

open UniversalElement

module _ (CC : CartesianCategory ℓC ℓC')
  (pb : Pullbacks (CartesianCategory.C CC))
  (exps : SliceExponentials (CartesianCategory.C CC) pb) where
  private
    module CC = CartesianCategory CC

  UniversalQuantifiersGENELT : UniversalQuantifiers (GENELTReind CC.C) CC.bp
    (isFibrationGENELT pb)
  UniversalQuantifiersGENELT = UniversalQuantifiersComma {C = CC.C} CC Id
    IdentityAdjunction pb exps
    (SliceExponentials→DependentProducts CC.C pb exps)
