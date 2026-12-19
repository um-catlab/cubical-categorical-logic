{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.GenElt.Fibration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Limits.Pullback.Alt
  using (Pullback; Pullbacks; Slice; module PullbackNotation)
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.Graph.Fibration
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Displayed.Instances.Comma.Properties
open import Cubical.Categories.Functor.Base using (Id)
open import Cubical.Categories.Displayed.Instances.Comma.Base
  using (CommaRelator)

private
  variable
    ℓC ℓC' : Level

open Iso
open PshHom
open PshIso
open UniversalElement

module _ {C : Category ℓC ℓC'} where
  private
    module C = Category C
    module GenElt = Fibers (GENELT C)

  module _ {e x y} (r : C [ e , x ]) (f : C [ y , x ]) (pb : Pullback C r f)
    where
    private
      module P = PullbackNotation pb

    PullbackUniversalElement :
      UniversalElement C (GraphPullbackPsh (CommaRelator {C = C} Id Id) r f)
    PullbackUniversalElement .vertex = P.vert
    PullbackUniversalElement .element = P.pbπ₁ , P.pbπ₂ , P.pbCommutes
    PullbackUniversalElement .universal Γ = isoToIsEquiv (iso _
      (λ (k , s , sq) → P.pbIntro k s sq)
      (λ _ → ΣPathP (P.pbβ₁ , ΣPathPProp (λ _ → C.isSetHom _ _) P.pbβ₂))
      (λ _ → P.pbIntro≡ refl refl))

  module _ {x} (q : GenElt.ob[ x ]) y (f : C [ y , x ])
    (pbqf : Pullback C (q .snd) f) where
    CartesianLiftGENELT : CartesianLift (GENELTReind C) f q
    CartesianLiftGENELT = CartesianLift∫CᴰslGraph (CommaRelator {C = C} Id Id)
      q y f
      (PullbackUniversalElement (q .snd) f pbqf)

  pbsGENELT : Pullbacks C → ∀ {c d d'} (r : C [ c , d ]) (g : C [ d' , d ])
    → UniversalElement C (GraphPullbackPsh (CommaRelator {C = C} Id Id) r g)
  pbsGENELT = CommaPullbacks Id Id IdentityAdjunction

  isFibrationGENELT : Pullbacks C → isFibration (GENELTReind C)
  isFibrationGENELT = isFibrationComma Id Id IdentityAdjunction

  OpcartesianLiftGENELT : ∀ {x} (q : GenElt.ob[ x ]) y (f : C [ x , y ])
    → CartesianLift (ChosenReind^op (GENELTReind C)) f q
  OpcartesianLiftGENELT = OpcartesianLift∫CᴰslGraph (CommaRelator {C = C} Id Id)

  isOpfibrationGENELT : isFibration (ChosenReind^op (GENELTReind C))
  isOpfibrationGENELT = isOpfibrationComma Id Id IdentityAdjunction
