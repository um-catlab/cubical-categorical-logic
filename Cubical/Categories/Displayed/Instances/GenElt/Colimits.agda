{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.GenElt.Colimits where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.Graph.Colimits
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Displayed.Instances.Comma.Properties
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

  module _ (init : Initial' C) where
    private
      module init = UniversalElementNotation init

    initialHomContr : ∀ d → isContr (C [ init .vertex , d ])
    initialHomContr d = init.intro tt , λ h → init.intro≡ refl

    InitialsⱽGENELT : Initialsⱽ (GENELTReind C)
    InitialsⱽGENELT = InitialsⱽComma Id Id IdentityAdjunction init

  module _ {x} (a b : GenElt.ob[ x ])
    (cpab : BinCoProduct C (a .fst , b .fst)) where
    BinCoProductⱽGENELT : BinCoProductⱽ (GENELTReind C) a b
    BinCoProductⱽGENELT =
      BinCoProductⱽ∫CᴰslGraph (CommaRelator {C = C} Id Id) a b
        cpab (cpab .universal)

    _ : BinCoProductⱽGENELT .fst
      ≡ (cpab .vertex , UniversalElementNotation.intro cpab (a .snd , b .snd))
    _ = refl

  BinCoProductsⱽGENELT : BinCoProducts C → BinCoProductsⱽ (GENELTReind C)
  BinCoProductsⱽGENELT = BinCoProductsⱽComma Id Id IdentityAdjunction
