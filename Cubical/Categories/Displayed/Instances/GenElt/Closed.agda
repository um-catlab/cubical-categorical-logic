{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.GenElt.Closed where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Constructions.BinProduct.Base
  using (_×Psh_)
open import
  Cubical.Categories.Presheaf.Constructions.BinProduct.LocalRepresentability
open import Cubical.Categories.Limits.Pullback.Alt
  using (Pullbacks; Slice; Slice≡; module PullbackNotation)
open import Cubical.Categories.Limits.LocallyCartesianClosed
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.Exponential
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Instances.TotalCategory using (∫C)
open import Cubical.Categories.Displayed.Instances.Graph.Presheaf
  using (Element)
open import Cubical.Categories.Exponentials.Small
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Displayed.Instances.Graph.Closed
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Displayed.Instances.Comma.Properties

private
  variable
    ℓC ℓC' : Level

open Iso
open PshHom
open PshIso
open UniversalElement

module _ {C : Category ℓC ℓC'} (pb : Pullbacks C) where
  AllLRⱽGENELT : AllLRⱽ (GENELTReind C)
  AllLRⱽGENELT = AllLRⱽComma Id Id IdentityAdjunction pb

  ExponentialsⱽGENELT : SliceExponentials C pb → Exponentialsⱽ (GENELTReind C)
    AllLRⱽGENELT
  ExponentialsⱽGENELT = ExponentialsⱽComma Id Id IdentityAdjunction pb
