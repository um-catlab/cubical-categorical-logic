{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Reindex.Cartesian where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.More
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Dependent
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.HLevels.More
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport

import Cubical.Data.Equality as Eq
import Cubical.Data.Equality.More as Eq
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.NaturalTransformation.More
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
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.Fibration
open import Cubical.Categories.Displayed.Instances.Reindex.UniversalProperties
open import Cubical.Categories.Displayed.HLevels
open import Cubical.Categories.Displayed.Limits.CartesianV'

open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.Exponential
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

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (Dᴰ : ChosenReindCategoryᴰ D ℓDᴰ ℓDᴰ') (F : Functor C D)
  where
  private
    module C = Category C
    module D = Category D
    module Dᴰ = ChosenReindNotation Dᴰ
    module F*Dᴰ = ChosenReindNotation (reindexChosenReind Dᴰ F)

  reindexTerminalⱽ : ∀ x → Terminalⱽ Dᴰ (F ⟅ x ⟆)
    → Terminalⱽ (reindexChosenReind Dᴰ F) x
  reindexTerminalⱽ x 𝟙ⱽ =
    reindexReflectsUMPⱽ Dᴰ F x UnitPshᴰ 𝟙ⱽ
    ◁PshIsoⱽ reindPsh-Unit (reindex-π-/ Dᴰ F x)

  TerminalsⱽReindex : Terminalsⱽ Dᴰ
    → Terminalsⱽ (reindexChosenReind Dᴰ F)
  TerminalsⱽReindex 𝟙ⱽs x =
    reindexTerminalⱽ x (𝟙ⱽs (F ⟅ x ⟆))

  reindexBinProductⱽ : ∀ {x} (Fxᴰ Fyᴰ : Dᴰ.ob[ F ⟅ x ⟆ ])
    → BinProductⱽ Dᴰ Fxᴰ Fyᴰ
    → BinProductⱽ (reindexChosenReind Dᴰ F) Fxᴰ Fyᴰ
  reindexBinProductⱽ {x} Fxᴰ Fyᴰ Fxᴰ∧Fyᴰ =
    reindexReflectsUMPⱽ Dᴰ F x
      ((Dᴰ [-][-, Fxᴰ ]) ×ⱽPsh (Dᴰ [-][-, Fyᴰ ])) Fxᴰ∧Fyᴰ
    ◁PshIsoⱽ (reindPsh× (reindex-π-/ Dᴰ F x)
        (Dᴰ [-][-, Fxᴰ ]) (Dᴰ [-][-, Fyᴰ ])
      ⋆PshIsoⱽ ×PshIso
        (invPshIso (reindexRepresentableIsoⱽ Dᴰ F x Fxᴰ))
        (invPshIso (reindexRepresentableIsoⱽ Dᴰ F x Fyᴰ)))

  BinProductsⱽReindex : BinProductsⱽ Dᴰ
    → BinProductsⱽ (reindexChosenReind Dᴰ F)
  BinProductsⱽReindex bpⱽs Fxᴰ Fyᴰ =
    reindexBinProductⱽ Fxᴰ Fyᴰ (bpⱽs Fxᴰ Fyᴰ)

  isLRⱽReindex : ∀ {x} (Pᴰ : Presheafⱽ (F ⟅ x ⟆) Dᴰ.Cᴰ ℓQᴰ)
    → LocallyRepresentableⱽ Dᴰ Pᴰ
    → LocallyRepresentableⱽ (reindexChosenReind Dᴰ F)
        (reindPsh (reindex-π-/ Dᴰ F x) Pᴰ)
  isLRⱽReindex Pᴰ _×ⱽ_*Pᴰ Γᴰ f .fst = (Γᴰ ×ⱽ (F ⟪ f ⟫) *Pᴰ) .fst
  isLRⱽReindex {x = x} Pᴰ _×ⱽ_*Pᴰ {Γ} Γᴰ f .snd =
    (reindexRepresentableIsoⱽ Dᴰ F Γ ((Γᴰ ×ⱽ (F ⟪ f ⟫) *Pᴰ) .fst)
    ⋆PshIsoⱽ reindPshIso (reindex-π-/ Dᴰ F Γ)
      ((Γᴰ ×ⱽ F-hom F f *Pᴰ) .snd)
    ⋆PshIsoⱽ reindPsh× (reindex-π-/ Dᴰ F Γ) (Dᴰ [-][-, Γᴰ ])
      (reindPshᴰNatTrans (yoRec (D [-, F-ob F x ]) (F-hom F f)) Pᴰ)
    ⋆PshIsoⱽ
      ×PshIso (invPshIsoⱽ (reindexRepresentableIsoⱽ Dᴰ F Γ Γᴰ))
        (reindPsh-square (reindex-π-/ Dᴰ F Γ)
          (Idᴰ /Fⱽ yoRec (D [-, F-ob F x ]) (F-hom F f))
          (Idᴰ /Fⱽ yoRec (C [-, x ]) f) (reindex-π-/ Dᴰ F x) Pᴰ
          (reindexRepresentable-seq (π Dᴰ F))))

  isLRⱽObᴰReindex : ∀ {x} (xᴰ : Dᴰ.ob[ F ⟅ x ⟆ ])
    → isLRⱽObᴰ Dᴰ xᴰ
    → isLRⱽObᴰ (reindexChosenReind Dᴰ F) xᴰ
  isLRⱽObᴰReindex {x} xᴰ _×ⱽ_*xᴰ {Γ} Γᴰ f =
    (Γᴰ ×ⱽ (F ⟪ f ⟫) *xᴰ) .fst
    ,
    improvePshIso
    (isLRⱽReindex (Dᴰ [-][-, xᴰ ]) _×ⱽ_*xᴰ Γᴰ f .snd
    ⋆PshIsoⱽ ×PshIso idPshIso
      (reindPshIso (Idᴰ /Fⱽ yoRec (C [-, x ]) f) $
       invPshIso $
       reindexRepresentableIsoⱽ Dᴰ F x xᴰ))
    ((λ (Δ , Δᴰ , γ) γᴰ → (γᴰ ×ⱽ*xᴰ.⋆π₁ⱽ)
      , Dᴰ.reind (sym $ F .F-seq γ f) (γᴰ ×ⱽ*xᴰ.⋆π₂ⱽ)) ,
    funExt λ (Δ , Δᴰ , γ) → funExt λ fᴰ → ΣPathP (refl , Dᴰ.rectifyOut
      (Dᴰ.reind-∫≡ _ _ ∙ Dᴰ.⋆IdL _ ∙ sym (Dᴰ.reind-∫≡ _ _))))
    ((λ (Δ , Δᴰ , γ) (γᴰ , γfᴰ) →
      ×ⱽ*xᴰ.introᴰ γᴰ (Dᴰ.reind (F .F-seq γ f) γfᴰ))
    , funExt λ (Δ , Δᴰ , γ) → funExt λ (γᴰ , γfᴰ) →
      Dᴰ.rectifyOut $ ×ⱽ*xᴰ.cong-introᴰ refl
        (Dᴰ.reind-∫≡ _ _ ∙ Dᴰ.⋆IdL _ ∙ sym (Dᴰ.reind-∫≡ _ _)))
    where
      module ×ⱽ*xᴰ = LRⱽPresheafᴰNotation Dᴰ (_ , _×ⱽ_*xᴰ)

  LRⱽObᴰReindex : ∀ {x} → LRⱽObᴰ Dᴰ (F ⟅ x ⟆) → LRⱽObᴰ (reindexChosenReind Dᴰ F)
    x
  LRⱽObᴰReindex (Fxᴰ , _×ⱽ_*Fxᴰ) = Fxᴰ , isLRⱽObᴰReindex Fxᴰ _×ⱽ_*Fxᴰ

  AllLRⱽReindex : AllLRⱽ Dᴰ → AllLRⱽ (reindexChosenReind Dᴰ F)
  AllLRⱽReindex allLRⱽ xᴰ = isLRⱽObᴰReindex xᴰ (allLRⱽ xᴰ)

  module _ {x} (Fxᴰ : LRⱽObᴰ Dᴰ (F ⟅ x ⟆)) where
    private
      module ×ⱽ*Fxᴰ = LRⱽPresheafᴰNotation Dᴰ (LRⱽObᴰ→LRⱽ Dᴰ Fxᴰ)

    opaque
      unfolding hSetReasoning.reind
      reindex-×LRⱽObᴰ-commute-π :
        (c : Category.ob (F*Dᴰ.Cᴰ / (C [-, x ]))) →
        Eq.mixedHEq
          (Eq.ap
            (λ Fc×Q → ((Dᴰ.Cᴰ / (D [-, F-ob F x ]))
              [ Fc×Q , reindex-π-/ Dᴰ F x ⟅ c ⟆ ])
              × PresheafNotation.p[ Dᴰ [-][-, Fxᴰ .fst ] ] Fc×Q)
            Eq.refl)
          (reindex-π-/ Dᴰ F x ⟪
            LocallyRepresentableⱽ→LocallyRepresentable
              (LRⱽObᴰReindex Fxᴰ .snd) c .UniversalElement.element .fst ⟫
          , reindexRepresentableIsoⱽ Dᴰ F x (Fxᴰ .fst) .trans .N-ob
            (LocallyRepresentableⱽ→LocallyRepresentable
              (LRⱽObᴰReindex Fxᴰ .snd) c .UniversalElement.vertex)
            (LocallyRepresentableⱽ→LocallyRepresentable
              (LRⱽObᴰReindex Fxᴰ .snd) c .UniversalElement.element .snd))
          (LocallyRepresentableⱽ→LocallyRepresentable (Fxᴰ .snd)
            (reindex-π-/ Dᴰ F x ⟅ c ⟆) .UniversalElement.element)
      reindex-×LRⱽObᴰ-commute-π = λ (Γ , Γᴰ , f) →
        ΣPathP ((Hom/≡ ×ⱽ*Fxᴰ.⟨ Dᴰ.reind-∫≡ _ _ ⟩⋆π₁ⱽ) ,
          (Dᴰ.rectifyOut $
            sym (Dᴰ.F.reind-filler _)
            ∙ Dᴰ.reind-∫≡ _ _
            ∙ ×ⱽ*Fxᴰ.⟨ Dᴰ.reind-∫≡ _ _ ⟩⋆π₂ⱽ
            ∙ Dᴰ.F.reind-filler _))

    private
      LHS-F RHS-F :
        Functor (F*Dᴰ.Cᴰ / (C [-, x ])) (Dᴰ.Cᴰ / (D [-, F ⟅ x ⟆ ]))
      LHS-F = ×LRⱽPshᴰ (LRⱽObᴰ→LRⱽ Dᴰ Fxᴰ) ∘F (reindex-π-/ Dᴰ F) x
      RHS-F = reindex-π-/ Dᴰ F x
        ∘F ×LRⱽPshᴰ (LRⱽObᴰ→LRⱽ (reindexChosenReind Dᴰ F) (LRⱽObᴰReindex Fxᴰ))

      commute-strict : NatIso LHS-F RHS-F
      commute-strict =
        strictPresLRⱽ→NatIso (reindexChosenReind Dᴰ F) Dᴰ
          {P = C [-, x ]} {Q = D [-, F-ob F x ]}
          (reindex-π-/ Dᴰ F x)
          (LRⱽObᴰ→LRⱽ (reindexChosenReind Dᴰ F) (LRⱽObᴰReindex Fxᴰ))
            (LRⱽObᴰ→LRⱽ Dᴰ Fxᴰ)
          (reindexRepresentableIsoⱽ Dᴰ F x (Fxᴰ .fst) .trans)
          (λ _ → Eq.refl)
          reindex-×LRⱽObᴰ-commute-π

      id/ : ∀ c → (Dᴰ.Cᴰ / (D [-, F ⟅ x ⟆ ])) [ LHS-F ⟅ c ⟆ , RHS-F ⟅ c ⟆ ]
      id/ c = Category.id (Dᴰ.Cᴰ / (D [-, F ⟅ x ⟆ ]))

      id/⁻ : ∀ c → (Dᴰ.Cᴰ / (D [-, F ⟅ x ⟆ ])) [ RHS-F ⟅ c ⟆ , LHS-F ⟅ c ⟆ ]
      id/⁻ c = Category.id (Dᴰ.Cᴰ / (D [-, F ⟅ x ⟆ ]))

    opaque
      commute-strict⁻≡id : (λ c → commute-strict .nIso c .isIso.inv) ≡ id/⁻
      commute-strict⁻≡id = funExt lem
        where
        lem : ∀ c → commute-strict .nIso c .isIso.inv ≡ id/⁻ c
        lem c = Category.⋆IdR (Dᴰ.Cᴰ / (D [-, F ⟅ x ⟆ ])) _
          ∙ UQ.intro⟨ reindex-×LRⱽObᴰ-commute-π c ⟩
          ∙ sym UQ.weak-η
          where
          module UQ = UniversalElementNotation
            (LocallyRepresentableⱽ→LocallyRepresentable (Fxᴰ .snd)
              (reindex-π-/ Dᴰ F x ⟅ c ⟆))

      commute-strict≡id : commute-strict .trans .N-ob ≡ id/
      commute-strict≡id = funExt λ c →
        sym (Category.⋆IdL (Dᴰ.Cᴰ / (D [-, F ⟅ x ⟆ ])) _)
        ∙ cong (λ g → (Dᴰ.Cᴰ / (D [-, F ⟅ x ⟆ ])) .Category._⋆_ g
                 (commute-strict .trans .N-ob c))
            (funExt⁻ (sym commute-strict⁻≡id) c)
        ∙ commute-strict .nIso c .isIso.sec

    reindex-×LRⱽObᴰ-commute : NatIso LHS-F RHS-F
    reindex-×LRⱽObᴰ-commute = improveNatIso commute-strict
      (_ , commute-strict≡id) (_ , commute-strict⁻≡id)

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (Dᴰ : CartesianCategoryⱽ D ℓDᴰ ℓDᴰ') (F : Functor C D)
  where
  private
    module Dᴰ = CartesianCategoryⱽ Dᴰ

  CartesianCategoryⱽReindex : CartesianCategoryⱽ C ℓDᴰ ℓDᴰ'
  CartesianCategoryⱽReindex .CartesianCategoryⱽ.chosenReindCᴰ =
    reindexChosenReind Dᴰ.chosenReindCᴰ F
  CartesianCategoryⱽReindex .CartesianCategoryⱽ.termⱽ =
    TerminalsⱽReindex Dᴰ.chosenReindCᴰ F Dᴰ.termⱽ
  CartesianCategoryⱽReindex .CartesianCategoryⱽ.bpⱽ =
    BinProductsⱽReindex Dᴰ.chosenReindCᴰ F Dᴰ.bpⱽ
  CartesianCategoryⱽReindex .CartesianCategoryⱽ.cartesianLifts =
    isFibrationReindex Dᴰ.chosenReindCᴰ F Dᴰ.cartesianLifts

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (Dᴰ : ChosenReindCategoryᴰ D ℓDᴰ ℓDᴰ') (F : Functor C D)
  where
  private
    module Dᴰ = ChosenReindNotation Dᴰ
    module F*Dᴰ = ChosenReindNotation (reindexChosenReind Dᴰ F)
    module Dop = Fibers (Dᴰ.Cᴰ ^opᴰ)
    module CRop = ChosenReindNotation (ChosenReind^op Dᴰ)

  reindexInitialⱽ : ∀ x → Terminalⱽ (ChosenReind^op Dᴰ) (F ⟅ x ⟆)
    → Terminalⱽ (ChosenReind^op (reindexChosenReind Dᴰ F)) x
  reindexInitialⱽ x init =
    init' .fst ,
    pshiso
      (pshhom (λ c → init' .snd .trans .N-ob c) (λ _ _ _ _ → refl))
      (init' .snd .nIso)
    where
    init' = reindexTerminalⱽ (ChosenReind^op Dᴰ) (F ^opFStrict) x init

  reindexBinCoProductⱽ : ∀ {x} (Fxᴰ Fyᴰ : Dᴰ.ob[ F ⟅ x ⟆ ])
    → BinProductⱽ (ChosenReind^op Dᴰ) Fxᴰ Fyᴰ
    → BinProductⱽ (ChosenReind^op (reindexChosenReind Dᴰ F)) Fxᴰ Fyᴰ
  reindexBinCoProductⱽ Fxᴰ Fyᴰ bcp =
    bcp' .fst ,
    pshiso
      (pshhom (λ c → bcp' .snd .trans .N-ob c)
        (λ c c' g p → bcp' .snd .trans .N-hom c c' g p))
      (bcp' .snd .nIso)
    where
    bcp' = reindexBinProductⱽ (ChosenReind^op Dᴰ) (F ^opFStrict) Fxᴰ Fyᴰ bcp

  module _ {x} (Fxᴰ Fyᴰ : Dᴰ.ob[ F ⟅ x ⟆ ])
    (bcp : BinProductⱽ (ChosenReind^op Dᴰ) Fxᴰ Fyᴰ) where
    private
      Cone = Σ[ f ∈ D [ F ⟅ x ⟆ , F ⟅ x ⟆ ] ]
        (Dᴰ.Hom[ f ][ Fxᴰ , bcp .fst ]) × (Dᴰ.Hom[ f ][ Fyᴰ , bcp .fst ])

    reindexBinCoProductⱽ-σ₁ :
      BinProductⱽNotation.π₁ (ChosenReind^op (reindexChosenReind Dᴰ F))
        (reindexBinCoProductⱽ Fxᴰ Fyᴰ bcp)
      Dop.∫≡ BinProductⱽNotation.π₁ (ChosenReind^op Dᴰ) bcp
    reindexBinCoProductⱽ-σ₁ =
      cong toσ₁ (congN-obⱽ (bcp .snd .trans) (CRop.reind-∫≡ _ _))
      where
      toσ₁ : Cone → Dop.Hom[ (F ⟅ x ⟆ , bcp .fst) , (F ⟅ x ⟆ , Fxᴰ) ]
      toσ₁ (f , a , b) = f , a

    reindexBinCoProductⱽ-σ₂ :
      BinProductⱽNotation.π₂ (ChosenReind^op (reindexChosenReind Dᴰ F))
        (reindexBinCoProductⱽ Fxᴰ Fyᴰ bcp)
      Dop.∫≡ BinProductⱽNotation.π₂ (ChosenReind^op Dᴰ) bcp
    reindexBinCoProductⱽ-σ₂ =
      cong toσ₂ (congN-obⱽ (bcp .snd .trans) (CRop.reind-∫≡ _ _))
      where
      toσ₂ : Cone → Dop.Hom[ (F ⟅ x ⟆ , bcp .fst) , (F ⟅ x ⟆ , Fyᴰ) ]
      toσ₂ (f , a , b) = f , b
