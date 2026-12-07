{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Reindex.Fibration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Dependent
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.HLevels.More
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport

import Cubical.Data.Equality as Eq
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.NaturalTransformation.More
open import Cubical.Categories.NaturalTransformation.Reind
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.TotalCategory
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Presheaf
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Constructions.BinProduct
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Presheaf.Constructions.Unit
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.FunctorComprehension.Base

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Functor.More
open import Cubical.Categories.Displayed.BinProduct
open import Cubical.Categories.Displayed.Instances.BinProduct.More
open import Cubical.Categories.Displayed.Instances.Graph.Presheaf
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.UniversalProperties
open import Cubical.Categories.Displayed.HLevels
import      Cubical.Categories.Displayed.Reasoning as HomᴰReasoning
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties

private
  variable
    ℓB ℓB' ℓBᴰ ℓBᴰ' ℓC ℓC' ℓCᴰ ℓCᴰ' ℓD ℓD' ℓDᴰ ℓDᴰ' ℓE ℓE' ℓEᴰ ℓEᴰ' ℓP ℓPᴰ ℓQ ℓQᴰ : Level

open Category
open Functor
open Functorᴰ
open NatTrans
open NatIso
open PshHom
open PshIso

_^opFStrict : {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  → Functor C D → Functor (C ^op) (D ^op)
(F ^opFStrict) .F-ob = F .F-ob
(F ^opFStrict) .F-hom = F .F-hom
(F ^opFStrict) .F-id = F .F-id
(F ^opFStrict) .F-seq f g = F .F-seq g f

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (Dᴰ : ChosenReindCategoryᴰ D ℓDᴰ ℓDᴰ') (F : Functor C D)
  where
  private
    module C = Category C
    module D = Category D
    module Dᴰ = ChosenReindNotation Dᴰ

  reindexCartesianLift : ∀ {x y} (f : C [ x , y ]) (Fyᴰ : Dᴰ.ob[ F ⟅ y ⟆ ])
    → CartesianLift Dᴰ.Cᴰ (F ⟪ f ⟫) Fyᴰ
    → CartesianLift (reindexChosenReind Dᴰ F .ChosenReindCategoryᴰ.Cᴰ) f Fyᴰ
  reindexCartesianLift {x} {y} f Fyᴰ L = L .fst ,
    improvePshIso
      (reindexRepresentableIsoⱽ Dᴰ F _ _
      ⋆PshIsoⱽ reindPshIso (reindex-π-/ Dᴰ F x) (L .snd)
      ⋆PshIsoⱽ reindPsh-square (reindex-π-/ Dᴰ F x)
        (Idᴰ /Fⱽ yoRec (D [-, F-ob F y ]) (F-hom F f))
        (Idᴰ /Fⱽ yoRec (C [-, y ]) f) (reindex-π-/ Dᴰ F y)
        (Dᴰ.Cᴰ [-][-, Fyᴰ ])
        (reindexRepresentable-seq (π Dᴰ F))
      ⋆PshIsoⱽ reindPshIso (Idᴰ /Fⱽ yoRec (C [-, y ]) f)
        (invPshIsoⱽ (reindexRepresentableIsoⱽ Dᴰ F y Fyᴰ)))
      ((λ (Γ , Γᴰ , g) gᴰ →
        Dᴰ.reind⟨ sym (F .F-seq g f) ⟩ (gᴰ L.⋆πⱽ))
      , funExt λ (Γ , Γᴰ , g) → funExt λ gᴰ →
        Dᴰ.rectifyOut (sym (Dᴰ.F.reind-filler _) ∙ Dᴰ.⋆IdL _
          ∙ sym (Dᴰ.reind-∫≡ _ _)))
      ((λ (Γ , Γᴰ , g) gfᴰ → L.introᴰ (Dᴰ.reind⟨ F .F-seq g f ⟩ gfᴰ))
      , funExt λ (Γ , Γᴰ , g) → funExt λ gfᴰ → Dᴰ.rectifyOut
        (L.cong-introᴰ refl
          (sym (Dᴰ.F.reind-filler _) ∙ Dᴰ.⋆IdL _ ∙ sym (Dᴰ.reind-∫≡ _ _))))
    where
      module L = CartesianLiftNotation Dᴰ.Cᴰ L

  isFibrationReindex : isFibration Dᴰ.Cᴰ
    → isFibration (reindexChosenReind Dᴰ F .ChosenReindCategoryᴰ.Cᴰ)
  isFibrationReindex isFibDᴰ {y} Fyᴰ x f =
    reindexCartesianLift f Fyᴰ (isFibDᴰ Fyᴰ (F ⟅ x ⟆) (F ⟪ f ⟫))

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (Dᴰ : ChosenReindCategoryᴰ D ℓDᴰ ℓDᴰ') (F : Functor C D)
  where
  private
    module Dᴰ = ChosenReindNotation Dᴰ
    module F*Dᴰ = ChosenReindNotation (reindexChosenReind Dᴰ F)
    module Dop = Fibers (Dᴰ.Cᴰ ^opᴰ)
    module CRop = ChosenReindNotation (ChosenReind^op Dᴰ)

  reindexOpcartesianLift : ∀ {x y} (f : C [ y , x ]) (Fyᴰ : Dᴰ.ob[ F ⟅ y ⟆ ])
    → CartesianLift (Dᴰ.Cᴰ ^opᴰ) (F ⟪ f ⟫) Fyᴰ
    → CartesianLift (F*Dᴰ.Cᴰ ^opᴰ) f Fyᴰ
  reindexOpcartesianLift f Fyᴰ f*Fyᴰ =
    lift' .fst ,
    pshiso
      (pshhom (λ c → lift' .snd .trans .N-ob c)
        (λ c c' g p → lift' .snd .trans .N-hom c c' g p))
      (lift' .snd .nIso)
    where
    lift' = reindexCartesianLift (ChosenReind^op Dᴰ) (F ^opFStrict) f Fyᴰ f*Fyᴰ

  reindexOpcartesianLift-πⱽ : ∀ {x y} (f : C [ y , x ]) (Fyᴰ : Dᴰ.ob[ F ⟅ y ⟆ ])
    (f*Fyᴰ : CartesianLift (Dᴰ.Cᴰ ^opᴰ) (F ⟪ f ⟫) Fyᴰ)
    → CartesianLiftNotation.πⱽ (F*Dᴰ.Cᴰ ^opᴰ)
        (reindexOpcartesianLift f Fyᴰ f*Fyᴰ)
      Dop.∫≡ CartesianLiftNotation.πⱽ (Dᴰ.Cᴰ ^opᴰ) f*Fyᴰ
  reindexOpcartesianLift-πⱽ f Fyᴰ f*Fyᴰ =
    CRop.reind-∫≡ _ _
    ∙ CartesianLiftNotation.⟨_⟩⋆πⱽ (Dᴰ.Cᴰ ^opᴰ) f*Fyᴰ (CRop.reind-∫≡ _ _)
