module Cubical.Categories.Enriched.Unbundled.Properties  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Category.Path
open import Cubical.Categories.Enriched.Unbundled.Base
open import Cubical.Categories.Enriched.Unbundled.BaseChange using (module OnObjs)
open OnObjs
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Instances.Sets using (SETMon)
import Cubical.Categories.Monoidal.Functor.Instances.Set.HomFromUnit as HomFromUnit

module _ {ℓob ℓS : Level} {ob : Type ℓob} (C' : EnrichedCategoryStr (SETMon {ℓS}) ob) where
  private module C' = EnrichedCategoryStr C'
  open EnrichedCategoryStr

  SET-Cat→Cat : Category ℓob ℓS
  SET-Cat→Cat .Category.ob = ob
  SET-Cat→Cat .Category.Hom[_,_] x y = C'.Hom[ x , y ] .fst
  SET-Cat→Cat .Category.id = C'.id tt*
  SET-Cat→Cat .Category._⋆_ f g = C'.seq _ _ _ (f , g)
  SET-Cat→Cat .Category.⋆IdL f = sym (funExt⁻ (C'.⋆IdL _ _) (tt* , f))
  SET-Cat→Cat .Category.⋆IdR f = sym (funExt⁻ (C'.⋆IdR _ _) (f , tt*))
  SET-Cat→Cat .Category.⋆Assoc f g h =
    funExt⁻ (C'.⋆Assoc _ _ _ _) (f , g , h)
  SET-Cat→Cat .Category.isSetHom = C'.Hom[ _ , _ ] .snd

-- Inverse of `SET-Cat→Cat`: an ordinary category gives a Set-enriched structure
-- on its object type.
module _ {ℓob ℓS : Level} (D : Category ℓob ℓS) where
  private module D = Category D
  open EnrichedCategoryStr

  Cat→SET-Cat : EnrichedCategoryStr (SETMon {ℓS}) D.ob
  Cat→SET-Cat .Hom[_,_] x y = D.Hom[ x , y ] , D.isSetHom
  Cat→SET-Cat .id _ = D.id
  Cat→SET-Cat .seq x y z (f , g) = f D.⋆ g
  Cat→SET-Cat .⋆IdL x y = funExt λ { (_ , f) → sym (D.⋆IdL f) }
  Cat→SET-Cat .⋆IdR x y = funExt λ { (f , _) → sym (D.⋆IdR f) }
  Cat→SET-Cat .⋆Assoc x y z w = funExt λ { (f , g , h) → D.⋆Assoc f g h }

-- Round-trips: `SET-Cat→Cat` and `Cat→SET-Cat` are mutually inverse.
module _ {ℓob ℓS : Level} where

  SET-Cat→Cat∘Cat→SET-Cat : (D : Category ℓob ℓS)
                          → SET-Cat→Cat (Cat→SET-Cat D) ≡ D
  SET-Cat→Cat∘Cat→SET-Cat D = CategoryPath.mk≡ cp
    where
      cp : CategoryPath (SET-Cat→Cat (Cat→SET-Cat D)) D
      cp .CategoryPath.ob≡ = refl
      cp .CategoryPath.Hom≡ = refl
      cp .CategoryPath.id≡ = refl
      cp .CategoryPath.⋆≡ = refl

  Cat→SET-Cat∘SET-Cat→Cat : {ob : Type ℓob}
                            (C' : EnrichedCategoryStr (SETMon {ℓS}) ob)
                          → Cat→SET-Cat (SET-Cat→Cat C') ≡ C'
  Cat→SET-Cat∘SET-Cat→Cat C' = refl

  SET-Cat-Iso : Iso (EnrichedCategory (SETMon {ℓS}) ℓob) (Category ℓob ℓS)
  SET-Cat-Iso .Iso.fun EC = SET-Cat→Cat (EC .EnrichedCategory.enrcatstr)
  SET-Cat-Iso .Iso.inv D .EnrichedCategory.ob = Category.ob D
  SET-Cat-Iso .Iso.inv D .EnrichedCategory.enrcatstr = Cat→SET-Cat D
  SET-Cat-Iso .Iso.sec = SET-Cat→Cat∘Cat→SET-Cat
  SET-Cat-Iso .Iso.ret EC i .EnrichedCategory.ob = EC .EnrichedCategory.ob
  SET-Cat-Iso .Iso.ret EC i .EnrichedCategory.enrcatstr =
    Cat→SET-Cat∘SET-Cat→Cat (EC .EnrichedCategory.enrcatstr) i

module _ {ℓob ℓV ℓV' : Level} {ob : Type ℓob} {V : MonoidalCategory ℓV ℓV'} (C' : EnrichedCategoryStr V ob) where
  private module C' = EnrichedCategoryStr C'
  open HomFromUnit V

  Γ* : EnrichedCategoryStr SetMon ob
  Γ* = BaseChange HomFromUnitLax C'

-- The "underlying ordinary category" of a V-enriched category: base-change
-- along the lax monoidal functor `V[I,-] : V → Set` and take the Set-enriched
-- underlying category. An enrichment of an ordinary category `C` is then the
-- fiber of `U` over `C` — see `Enrichment'` below.
module _ {ℓob ℓV ℓV' : Level} {V : MonoidalCategory ℓV ℓV'} where

  U : EnrichedCategory V ℓob → Category ℓob ℓV'
  U EC = SET-Cat→Cat (Γ* (EC .EnrichedCategory.enrcatstr))

  Enrichment' : Category ℓob ℓV' → Type _
  Enrichment' = fiber U
 

