{-# OPTIONS --prop --lossy-unification #-}
module Cubical.Categories.Displayed.CBPV.Unary.Instances.GenElt.StateAlg where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv using (fiber)

open import Cubical.Prop

open import Cubical.Data.Bool
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Algebra.State
open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Fiber hiding (fiber)
open import Cubical.Categories.Instances.TotalCategory using (∫C; ∫F)
open import Cubical.Categories.Instances.WalkingArrow
  renaming (l to 𝒱; r to 𝒞)

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.CBPV.Unary.Additive
open import Cubical.Categories.Displayed.CBPV.Unary.MultiplicativeAdditive
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.StateAlgEnrichment
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.StateAlg.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.GenElt.FromU

module _ (ℓ : Level) where
  private
    ∫SA = ∫C (StateAlgCBPV {ℓ = ℓ} .fst)
    U = StateAlgForget {ℓ = ℓ}

  StateAlgGenElt : ChosenReindCategoryᴰ ∫SA (ℓ-suc ℓ) ℓ
  StateAlgGenElt = UGenElt U

  private
    module Tᴰ = ChosenReindNotation StateAlgGenElt

  StateAlgGenEltⱽ : MultCBPVCatⱽ (StateAlgCBPV {ℓ = ℓ} .fst) (ℓ-suc ℓ) ℓ
  StateAlgGenEltⱽ = UGenEltⱽ U StateAlgFree

  StateAlgGenEltState : StateAlgEnrichmentᴰ (StateAlgCBPVState {ℓ = ℓ})
    StateAlgGenElt
  StateAlgGenEltState .fst {A} {B} Aᴰ Bᴰ = eff
    where
    module B = StateAlg (B .snd)
    module B' = StateAlg (Bᴰ .fst .snd)
    module h = Homo (Bᴰ .snd .snd)
    eff : StateAlgᴰ (StateAlgCBPVState .fst A B)
      (λ M → Tᴰ.Hom[_][_,_] {x = 𝒱 , A} {y = 𝒞 , B} (ı tt , M) Aᴰ Bᴰ)
    eff .StateAlgᴰ.rdᴰ mt mf .fst =
      ı tt , λ z → B'.rd (mt .fst .snd z) (mf .fst .snd z)
    eff .StateAlgᴰ.rdᴰ mt mf .snd i = ı tt , λ z →
      (h.rd-hom' _ _
      ∙ cong₂ B.rd (λ j → mt .snd j .snd z) (λ j → mf .snd j .snd z)) i
    eff .StateAlgᴰ.wtᴰ b m .fst = ı tt , λ z → B'.wt b (m .fst .snd z)
    eff .StateAlgᴰ.wtᴰ b m .snd i = ı tt , λ z →
      (h.wt-hom' _ _ ∙ cong (B.wt b) (λ j → m .snd j .snd z)) i
    eff .StateAlgᴰ.wt-rdᴰ false _ _ _ _ =
      GENELT≡ ∫SA _ (ΣPathP (refl , funExt λ _ → B'.wt-rd false _ _))
    eff .StateAlgᴰ.wt-rdᴰ true _ _ _ _ =
      GENELT≡ ∫SA _ (ΣPathP (refl , funExt λ _ → B'.wt-rd true _ _))
    eff .StateAlgᴰ.rd-wtᴰ _ _ =
      GENELT≡ ∫SA _ (ΣPathP (refl , funExt λ _ → B'.rd-wt _))
    eff .StateAlgᴰ.wt-wtᴰ _ _ _ _ =
      GENELT≡ ∫SA _ (ΣPathP (refl , funExt λ _ → B'.wt-wt _ _ _))
  StateAlgGenEltState .snd .fst Vᴰ .Homoᴰ.rd-homᴰ _ _ _ _ _ _ _ pᴰ =
    GENELT≡ ∫SA _ λ i → (Vᴰ Tᴰ.⋆ᴰ pᴰ i) .fst
  StateAlgGenEltState .snd .fst Vᴰ .Homoᴰ.wt-homᴰ _ _ _ _ _ _ pᴰ =
    GENELT≡ ∫SA _ λ i → (Vᴰ Tᴰ.⋆ᴰ pᴰ i) .fst
  StateAlgGenEltState .snd .snd Sᴰ .Homoᴰ.rd-homᴰ _ _ _ _ _ _ _ pᴰ =
    GENELT≡ ∫SA _ ((λ i → (pᴰ i Tᴰ.⋆ᴰ Sᴰ) .fst)
      ∙ ΣPathP (refl , funExt λ _ → Homo.rd-hom' (Sᴰ .fst .snd .snd) _ _))
  StateAlgGenEltState .snd .snd Sᴰ .Homoᴰ.wt-homᴰ _ _ _ _ _ _ pᴰ =
    GENELT≡ ∫SA _ ((λ i → (pᴰ i Tᴰ.⋆ᴰ Sᴰ) .fst)
      ∙ ΣPathP (refl , funExt λ _ → Homo.wt-hom' (Sᴰ .fst .snd .snd) _ _))

  StateAlgGenEltAddⱽ : MultAddCBPVCatⱽ (StateAlgCBPV {ℓ = ℓ} .fst) (ℓ-suc ℓ) ℓ
  StateAlgGenEltAddⱽ = UGenEltAddⱽ U StateAlgFree PullbacksSTATEALG

module Canonicalize
  {ℓ ℓ' : Level}
  (C : CBPVCat ℓ ℓ') (CState : StateAlgEnrichment C)
  (A : Categoryᴰ.ob[ C ] 𝒱)
  (S : Section (∫F (points C CState A))
    (ChosenReindCategoryᴰ.Cᴰ (StateAlgGenElt ℓ')))
  where
  private
    module C = Categoryᴰ C

  LRCarrier : ∀ {k} → C.ob[ k ] → Type ℓ'
  LRCarrier {k = 𝒱} X = ⟨ S .Section.F-obᴰ (_ , X) .fst ⟩
  LRCarrier {k = 𝒞} X = ⟨ S .Section.F-obᴰ (_ , X) .fst .fst ⟩

  LRTerm : ∀ {k} {X : C.ob[ k ]} → LRCarrier X → C.Hom[ _ ][ A , X ]
  LRTerm {k = 𝒱} {X} = S .Section.F-obᴰ (_ , X) .snd
  LRTerm {k = 𝒞} {X} = S .Section.F-obᴰ (_ , X) .snd .fst

  canonicalize : ∀ {k} {X : C.ob[ k ]} (M : C.Hom[ _ ][ A , X ])
    → fiber (LRTerm {X = A}) C.idᴰ
    → fiber (LRTerm {X = X}) M
  canonicalize {k = 𝒱} M seed .fst =
    S .Section.F-homᴰ (_ , M) .fst .snd (seed .fst)
  canonicalize {k = 𝒱} M seed .snd =
    (λ i → S .Section.F-homᴰ (_ , M) .snd i .snd (seed .fst))
    ∙∙ cong (C._⋆ᴰ M) (seed .snd) ∙∙ C.⋆IdLᴰ M
  canonicalize {k = 𝒞} M seed .fst =
    S .Section.F-homᴰ (_ , M) .fst .snd (seed .fst)
  canonicalize {k = 𝒞} M seed .snd =
    (λ i → S .Section.F-homᴰ (_ , M) .snd i .snd (seed .fst))
    ∙∙ cong (C._⋆ᴰ M) (seed .snd) ∙∙ C.⋆IdLᴰ M
