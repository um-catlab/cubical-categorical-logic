open import Cubical.Foundations.Prelude
open import Cubical.Categories.Monoidal.GuardedTermModel
open import Cubical.Categories.Category

module Cubical.Categories.Enriched.Unbundled.Enrichment.LocallyContractive
  {ℓV ℓV' : Level} (G : GuardedTermModel ℓV ℓV')
  (let open GuardedTermModel G) where

import Cubical.Categories.Enriched.Unbundled.Enrichment.EnrichedLob G as EnrichedLob
open import Cubical.Categories.NaturalTransformation using (NatTrans; symNatIso ; NatIso)
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Properties
open import Cubical.Categories.Monoidal.Closed
open import Cubical.Categories.Monoidal.Functor
open import Cubical.Categories.Monoidal.NaturalTransformation.Base
  using (MonoidalNatTrans)

open import Cubical.Categories.Enriched.Unbundled.Base V
open import Cubical.Categories.Enriched.Unbundled.Enrichment V
open import Cubical.Categories.Enriched.Unbundled.Enrichment.Functor V
open import Cubical.Categories.Enriched.Unbundled.Functor V renaming (eseq to eseq')
open import Cubical.Categories.Enriched.Unbundled.BaseChange
  using (module OnObjs)
open import Cubical.Categories.Functor
open import Cubical.Categories.Enriched.Unbundled.Enrichment.Instances.Self renaming (module LeftSelfEnrichment to Self)


open Functor
open EnrichedCategory
open Enrichment

private
  variable ℓC ℓC' ℓD ℓD' ℓE ℓE' : Level
  module V = MonoidalCategory V
  module ▷L = LaxMonoidalFunctor ▷Lax
  module nextNT = MonoidalNatTrans next

open MonoidalCategory V hiding (C)

module _
  {C : Category ℓC ℓC'}
  {D : Category ℓD ℓD'}
  (C' : Enrichment C)
  (D' : Enrichment D)
  (F : Functor C D) where
  
  isLocallyContractive : Type (ℓ-max (ℓ-max ℓV' ℓC) ℓC')
  isLocallyContractive =
     Σ[ F' ∈ EnrichedFunctorStr (OnObjs.BaseChange ▷Lax (C' .enrcatstr)) (D' .enrcatstr)  (F .F-ob) ]
     FunctorEnrichmentStr C' D' F (eseq' (Next (C' .enrcatstr)) F')

private
  ρ⁻¹≡η⁻¹ : V.ρ⁻¹⟨ V.unit ⟩ ≡ V.η⁻¹⟨ V.unit ⟩
  ρ⁻¹≡η⁻¹ =
    sym (V.⋆IdR _)
    ∙ cong (V.ρ⁻¹⟨ V.unit ⟩ V.⋆_) (sym (V.η .NatIso.nIso V.unit .isIso.ret))
    ∙ sym (V.⋆Assoc _ _ _)
    ∙ cong (λ m → (V.ρ⁻¹⟨ V.unit ⟩ V.⋆ m) V.⋆ V.η⁻¹⟨ V.unit ⟩) (sym (ρ⟨unit⟩≡η⟨unit⟩ V))
    ∙ cong (V._⋆ V.η⁻¹⟨ V.unit ⟩) (V.ρ .NatIso.nIso V.unit .isIso.sec)
    ∙ V.⋆IdL _


module Hylo {C : Category ℓC ℓC'} {C' : Enrichment C} {F : Functor C C}
  (lc : isLocallyContractive C' C' F) (let private module C = Category C)
  {A B : C.ob} (c : C [ A , F ⟅ A ⟆ ]) (a : C [ F ⟅ B ⟆ , B ]) where
  private
    module C' = Enrichment C'
    F' = lc .fst
    module F' = EnrichedFunctorStr F'
    open EnrichedLob C'

    preC : V.Hom[ C'.Hom[ F ⟅ A ⟆ , F ⟅ B ⟆ ] , C'.Hom[ A , F ⟅ B ⟆ ] ]
    preC = V.η⁻¹⟨ _ ⟩ V.⋆ ((C'.⌜ c ⌝ V.⊗ₕ V.id) V.⋆ C'.seq _ _ _)

    postA : V.Hom[ C'.Hom[ A , F ⟅ B ⟆ ] , C'.Hom[ A , B ] ]
    postA = V.ρ⁻¹⟨ _ ⟩ V.⋆ ((V.id V.⊗ₕ C'.⌜ a ⌝) V.⋆ C'.seq _ _ _)

    step : V.Hom[ ▷F C'.Hom[ A , B ] , C'.Hom[ A , B ] ]
    step = F'.F-hom V.⋆ (preC V.⋆ postA)

    -- helper eqs
    pre-β : ∀ (h : C [ F ⟅ A ⟆ , F ⟅ B ⟆ ]) → C'.⌜ h ⌝ V.⋆ preC ≡ C'.⌜ c C.⋆ h ⌝
    pre-β h =
      sym (V.⋆Assoc _ _ _)
      ∙ cong (V._⋆ ((C'.⌜ c ⌝ V.⊗ₕ V.id) V.⋆ C'.seq _ _ _))
          (symNatIso V.η .NatIso.trans .NatTrans.N-hom C'.⌜ h ⌝)
      ∙ V.⋆Assoc _ _ _
      ∙ cong (V.η⁻¹⟨ V.unit ⟩ V.⋆_)
          (sym (V.⋆Assoc _ _ _)
           ∙ cong (V._⋆ C'.seq _ _ _)
               (sym (V.─⊗─ .F-seq _ _) ∙ cong₂ V._⊗ₕ_ (V.⋆IdL _) (V.⋆IdR _)))
      ∙ sym (C'.⌜⋆⌝ c h)

    post-β : ∀ (h : C [ A , F ⟅ B ⟆ ]) → C'.⌜ h ⌝ V.⋆ postA ≡ C'.⌜ h C.⋆ a ⌝
    post-β h =
      sym (V.⋆Assoc _ _ _)
      ∙ cong (V._⋆ ((V.id V.⊗ₕ C'.⌜ a ⌝) V.⋆ C'.seq _ _ _))
          (symNatIso V.ρ .NatIso.trans .NatTrans.N-hom C'.⌜ h ⌝)
      ∙ V.⋆Assoc _ _ _
      ∙ cong₂ V._⋆_ ρ⁻¹≡η⁻¹
          (sym (V.⋆Assoc _ _ _)
           ∙ cong (V._⋆ C'.seq _ _ _)
               (sym (V.─⊗─ .F-seq _ _) ∙ cong₂ V._⊗ₕ_ (V.⋆IdR _) (V.⋆IdL _)))
      ∙ sym (C'.⌜⋆⌝ h a)

    step-β : ∀ (h : C [ A , B ])
      → (C'.⌜ h ⌝ V.⋆ next⟦ C'.Hom[ A , B ] ⟧) V.⋆ step ≡ C'.⌜ c C.⋆ (F ⟪ h ⟫ C.⋆ a) ⌝
    step-β h =
      sym (V.⋆Assoc _ _ _)
      ∙ cong (V._⋆ (preC V.⋆ postA))
          (V.⋆Assoc _ _ _ ∙ sym (lc .snd h))
      ∙ sym (V.⋆Assoc _ _ _)
      ∙ cong (V._⋆ postA) (pre-β (F ⟪ h ⟫))
      ∙ post-β (c C.⋆ F ⟪ h ⟫)
      ∙ cong C'.⌜_⌝ (C.⋆Assoc _ _ _)

  hylo : C [ A , B ]
  hylo = löb step

  hylo-eq : hylo ≡ c C.⋆ (F ⟪ hylo ⟫ C.⋆ a)
  hylo-eq =
    sym (C'.⇄-agree→ hylo)
    ∙ cong C'.⌞_⌟ (löb-fix step ∙ step-β hylo)
    ∙ C'.⇄-agree→ _

  hylo-uniq : (h : C [ A , B ]) → h ≡ c C.⋆ (F ⟪ h ⟫ C.⋆ a) → h ≡ hylo
  hylo-uniq h p =
    löb-uniq step h (cong C'.⌜_⌝ p ∙ sym (step-β h))


-- TODO: Where does the closed condition come from? It's not clearly stated anywhere in "First steps", and I also can't find it explicitly in Timany et al…
module _ (cl : LeftClosed V) where
    private
      V' = Self.leftSelfEnrichment V cl
      module V' = Enrichment V'
      open LeftClosedNotation {M = V} cl

    ▷-LC : isLocallyContractive V' V' ▷L.F
    ▷-LC .fst = Self.laxEnrichment V cl ▷Lax
    ▷-LC .snd {x} {y} f = ⟜-ext (ev-β (V.ρ⟨ ▷L.F-ob x ⟩ ⋆ ▷L.F-hom f) ∙ sym (
        cong (λ m → (V.id ⊗ₕ m) ⋆ ev) (sym (V.⋆Assoc _ _ _))
      ∙ Self.ev-pre V cl _ (▷L.μ⟨ x , y ⟜ x ⟩ ⋆ ▷L.F-hom ev)
      ∙ cong (λ m → (V.id ⊗ₕ m) ⋆ (▷L.μ⟨ x , y ⟜ x ⟩ ⋆ ▷L.F-hom ev))
          (nextNT.φ .NatTrans.N-hom V'.⌜ f ⌝
           ∙ cong (_⋆ ▷L.F-hom V'.⌜ f ⌝) (sym (V.⋆IdL _) ∙ nextNT.ε-law))
      ∙ Self.ε-pre V cl ▷Lax V'.⌜ f ⌝ ev f (ev-β (V.ρ⟨ x ⟩ ⋆ f))))

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {E : Category ℓE ℓE'}
  {C' : Enrichment C} {D' : Enrichment D} {E' : Enrichment E}
  {F : Functor C D} {H : Functor D E}
  ((F' , agree) : isLocallyContractive C' D' F) (H' : FunctorEnrichment D' E' H) where
  private
    module C' = Enrichment C'
    module D' = Enrichment D'
    module H' = FunctorEnrichment H'

  LC-postcomp : isLocallyContractive C' E' (H ∘F F)
  LC-postcomp .fst = eseq' F' H'.enrfunctorstr
  LC-postcomp .snd {x} {y} f = 
      H'.agree (F ⟪ f ⟫)
      ∙ cong (_⋆ H'.F-hom) (agree f)
      ∙ V.⋆Assoc _ _ _
      ∙ cong (C'.⌜ f ⌝ ⋆_) (V.⋆Assoc _ _ _)

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {E : Category ℓE ℓE'}
  {C' : Enrichment C} {D' : Enrichment D} {E' : Enrichment E}
  {H : Functor C D} {F : Functor D E}
  (H' : FunctorEnrichment C' D' H) ((F' , agree) : isLocallyContractive D' E' F) where
  private
    module C' = Enrichment C'
    module D' = Enrichment D'
    module H' = FunctorEnrichment H'
    module F' = EnrichedFunctorStr F'
    H'₁ = H'.F-hom
    F'₁ = F'.F-hom
  
  LC-precomp : isLocallyContractive C' E' (F ∘F H)
  LC-precomp .fst =
    eseq' (OnObjs.BaseChange1 ▷Lax H'.enrfunctorstr) F'
  LC-precomp .snd {x} {y} f =
      agree (H ⟪ f ⟫)
      ∙ cong (_⋆ (next⟦ D'.Hom[ H ⟅ x ⟆ , H ⟅ y ⟆ ] ⟧ ⋆ F'₁)) (H'.agree f)
      ∙ V.⋆Assoc _ _ _
      ∙ cong (C'.⌜ f ⌝ ⋆_)
          (sym (V.⋆Assoc _ _ _)
           ∙ cong (_⋆ F'₁) (nextNT.φ .NatTrans.N-hom H'₁)
           ∙ V.⋆Assoc _ _ _)
