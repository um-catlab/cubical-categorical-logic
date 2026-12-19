{-# OPTIONS --prop --lossy-unification #-}
module Cubical.Categories.Displayed.CBPV.Unary.Instances.GenElt.Model where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Prop

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Algebra.Theory.Base

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.TotalCategory using (∫C)
open import Cubical.Categories.Instances.WalkingArrow
  renaming (l to 𝒱; r to 𝒞)

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.Algebra.Model
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.CBPV.Unary.Additive
open import Cubical.Categories.Displayed.CBPV.Unary.MultiplicativeAdditive
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Enrichment.Model
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Model.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.GenElt.FromU

module _ {ℓO ℓA ℓE ℓEA} (T : Theory ℓO ℓA ℓE ℓEA) where
  open Theory T

  private
    L = ModelLevel T
    U = MODELForget T {ℓ = L}
    ∫MC = ∫C (ModelCBPV T .fst)

  ModelGenElt : ChosenReindCategoryᴰ ∫MC (ℓ-suc L) L
  ModelGenElt = UGenElt U

  private
    module Tᴰ = ChosenReindNotation ModelGenElt

  ModelGenEltModel : ModelEnrichmentᴰ T (ModelCBPVModel T) ModelGenElt
  ModelGenEltModel .fst {A} {B} Aᴰ Bᴰ = eff , effEq
    where
    P = PowerModel ⟨ A ⟩ B
    Hom = λ (M : ⟨ A ⟩ → ⟨ B .fst ⟩)
      → Tᴰ.Hom[_][_,_] {x = 𝒱 , A} {y = 𝒞 , B} (ı tt , M) Aᴰ Bᴰ
    eff : AlgebraᴰWithCarrier (Model→Algebra P) Hom
    eff op γ γᴰ op⟨γ⟩ p .fst =
      ı tt , λ z → Bᴰ .fst .snd .fst op (λ v → γᴰ v .fst .snd z)
    eff op γ γᴰ op⟨γ⟩ p .snd i = ı tt , λ z →
      (sym (Bᴰ .snd .snd op (λ v → γᴰ v .fst .snd z) _ refl)
        ∙ (λ j → B .snd .fst op (λ v → γᴰ v .snd j .snd z))
        ∙ (λ j → p j (Aᴰ .snd z))) i
    interpEff : ∀ {ℓV} {V : Type ℓV} (ρ : V → ⟨ A ⟩ → ⟨ B .fst ⟩)
      (ρᴰ : ∀ v → Hom (ρ v)) t z
      → interpᴰ (Hom , eff) ρ ρᴰ t .fst .snd z
        ≡ interp (Model→Algebra (Bᴰ .fst)) (λ v → ρᴰ v .fst .snd z) t
    interpEff ρ ρᴰ (var v) z = refl
    interpEff ρ ρᴰ (app op γ) z =
      cong (Bᴰ .fst .snd .fst op) (funExt λ v → interpEff ρ ρᴰ (γ v) z)
    effEq : IsModelᴰ P (Hom , eff)
    effEq e ρ ρᴰ = GENELT≡ ∫MC (λ i → ı tt , P .snd .snd e ρ i)
      (ΣPathP (refl , funExt λ z →
        interpEff ρ ρᴰ (lhs e) z
        ∙ Bᴰ .fst .snd .snd e (λ v → ρᴰ v .fst .snd z)
        ∙ sym (interpEff ρ ρᴰ (rhs e) z)))
  ModelGenEltModel .snd .fst Vᴰ _ _ _ _ _ _ pᴰ =
    GENELT≡ ∫MC refl λ i → (Vᴰ Tᴰ.⋆ᴰ pᴰ i) .fst
  ModelGenEltModel .snd .snd Sᴰ op _ _ _ _ _ pᴰ =
    GENELT≡ ∫MC refl
      (ΣPathP (refl , funExt λ z → Sᴰ .fst .snd .snd op _ _ refl)
      ∙ (λ i → (pᴰ i Tᴰ.⋆ᴰ Sᴰ) .fst))

  ModelGenEltAddⱽ : MultAddCBPVCatⱽ (ModelCBPV T .fst) (ℓ-suc L) L
  ModelGenEltAddⱽ = UGenEltAddⱽ U (MODELFree T) (PullbacksMODEL T)
