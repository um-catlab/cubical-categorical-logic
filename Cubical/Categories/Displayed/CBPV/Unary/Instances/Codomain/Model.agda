{-# OPTIONS --prop --lossy-unification #-}
module Cubical.Categories.Displayed.CBPV.Unary.Instances.Codomain.Model where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Prop

open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Data.Unit

open import Cubical.Algebra.Theory.Base

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.TotalCategory using (∫C)
open import Cubical.Categories.Instances.WalkingArrow
  renaming (l to 𝒱; r to 𝒞)

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects
open import Cubical.Categories.Displayed.Instances.Opposite
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Sets
open import Cubical.Categories.Displayed.Instances.Algebra.Model
open import Cubical.Categories.Displayed.Instances.Algebra.DisplayedModel
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.CBPV.Unary.Additive
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Enrichment.Model
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Model.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Codomain.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Codomain.FromU

module _ {ℓO ℓA ℓE ℓEA} (T : Theory ℓO ℓA ℓE ℓEA) where
  open Theory T

  private
    L = ModelLevel T
    MOD = MODEL T L
    module MOD = Category MOD
    module Mᴰ = Categoryᴰ (ModelCBPVᴰ T)
    U = MODELForget T {ℓ = L}
    Uᴰ = MODELForgetᴰ T {ℓ = L} {ℓᴰ = L}

  ∫MC : Category (ℓ-suc L) L
  ∫MC = ∫C (ModelCBPV T .fst)

  projHomo : ∀ {B : MOD.ob} (Bᴰ : Mᴰ.ob[ 𝒞 , B ])
    → MOD [ ∫Model {M = B} Bᴰ , B ]
  projHomo Bᴰ .fst = fst
  projHomo Bᴰ .snd op γ op⟨γ⟩ p = cong fst p

  ∫ModelCmp : ∀ {B} → Categoryᴰ.ob[_] (MODELᴰ T L L) B
    → Categoryᴰ.ob[_] (Codomain MOD) B
  ∫ModelCmp {B} Bᴰ = ∫Model {M = B} Bᴰ , projHomo Bᴰ

  ModelCod : CBPVCatᴰ (ModelCBPV T .fst) (ℓ-suc L) L
  ModelCod = UCod U Uᴰ ∫ModelCmp

  ModelCodReind : ChosenReind ModelCod
  ModelCodReind = UCodReind U Uᴰ ∫ModelCmp

  private
    module Tᴰ = Categoryᴰ ModelCod
    module Tᴰop = Categoryᴰ (ModelCod ^opᴰᴰ)

  module _ {A : hSet L} {B : MOD.ob} (f : ⟨ A ⟩ → ⟨ B .fst ⟩)
    (Aᴰ : Mᴰ.ob[ 𝒱 , A ]) where
    private
      ΣA = Σ ⟨ A ⟩ λ a → ⟨ Aᴰ a ⟩

      fᶠ : ∫C (ModelCBPV T .fst ^opᴰ) [ (𝒞 , B) , (𝒱 , A) ]
      fᶠ = ı tt , f

    module PushᶠNotation where
      ∫Aᴰ : hSet L
      ∫Aᴰ = ΣA , isSetΣ (A .snd) λ a → Aᴰ a .snd

      Free∫ : MOD.ob
      Free∫ = FreeModel ΣA

      h : MOD [ Free∫ , B ]
      h = recFM ΣA B (λ x → f (x .fst))

    open PushᶠNotation

    Pushᶠ : Mᴰ.ob[ 𝒞 , B ]
    Pushᶠ = FiberModelᴰ {M = Free∫} {N = B} h

    pushᶠσ : Tᴰop.Hom[ fᶠ ][ Pushᶠ , Aᴰ ]
    pushᶠσ .fst = ı tt , λ z → f (z .fst) , var z , refl
    pushᶠσ .snd = refl

    private
      module _ {C : MOD.ob} (Cᴰ : Mᴰ.ob[ 𝒞 , C ])
        (g : ΣA → ⟨ ∫Model {M = C} Cᴰ .fst ⟩) where
        outM : MOD [ Free∫ , ∫Model {M = C} Cᴰ ]
        outM = recFM ΣA (∫Model {M = C} Cᴰ) g

        outF : ⟨ ∫Model {M = B} Pushᶠ .fst ⟩ → ⟨ ∫Model {M = C} Cᴰ .fst ⟩
        outF x = outM .fst (x .snd .fst)

        outH : MOD [ ∫Model {M = B} Pushᶠ , ∫Model {M = C} Cᴰ ]
        outH .fst = outF
        outH .snd op γ op⟨γ⟩ p = cong outF p

        out-sq : (ψ : MOD [ B , C ])
          → (∀ z → g z .fst ≡ ψ .fst (f (z .fst)))
          → ∀ x → outF x .fst ≡ ψ .fst (x .fst)
        out-sq ψ sq x =
          funExt⁻ lem (x .snd .fst) ∙ cong (ψ .fst) (x .snd .snd)
          where
          φ₁ φ₂ : MOD [ Free∫ , C ]
          φ₁ = outM ⋆⟨ MOD ⟩ projHomo Cᴰ
          φ₂ = h ⋆⟨ MOD ⟩ ψ
          lem : φ₁ .fst ≡ φ₂ .fst
          lem = recFM-uniq ΣA C φ₁
            ∙ cong (λ k → recFM ΣA C k .fst) (funExt sq)
            ∙ sym (recFM-uniq ΣA C φ₂)

      ιF : ⟨ Free∫ .fst ⟩ → ⟨ ∫Model {M = B} Pushᶠ .fst ⟩
      ιF t = h .fst t , t , refl

      ιH : MOD [ Free∫ , ∫Model {M = B} Pushᶠ ]
      ιH .fst = ιF
      ιH .snd op γ op⟨γ⟩ p =
        ΣPathP (refl , ΣPathP (refl , B .fst .snd _ _ _ _)) ∙ cong ιF p

      η-pt : ∀ {C : MOD.ob} (Cᴰ : Mᴰ.ob[ 𝒞 , C ])
        (k : MOD [ ∫Model {M = B} Pushᶠ , ∫Model {M = C} Cᴰ ]) x
        → k .fst x ≡ outF Cᴰ (λ z → k .fst (pushᶠσ .fst .snd z)) x
      η-pt Cᴰ k x = cong (k .fst) xP
        ∙ funExt⁻ (recFM-uniq ΣA (∫Model Cᴰ) (ιH ⋆⟨ MOD ⟩ k)) (x .snd .fst)
        where
        xP : x ≡ ιF (x .snd .fst)
        xP i = x .snd .snd (~ i) , x .snd .fst , λ j → x .snd .snd (~ i ∧ j)

      out : ∀ {z} {c : Mᴰ.ob[ z ]}
        {g : ∫C (ModelCBPV T .fst ^opᴰ) [ z , (𝒞 , B) ]}
        → Tᴰop.Hom[ g ⋆⟨ ∫C (ModelCBPV T .fst ^opᴰ) ⟩ fᶠ ][ c , Aᴰ ]
        → Tᴰop.Hom[ g ][ c , Pushᶠ ]
      out {𝒞 , C} {Cᴰ} {_ , ψ} gᴰ .fst = ı tt , outH Cᴰ (gᴰ .fst .snd)
      out {𝒞 , C} {Cᴰ} {_ , ψ} gᴰ .snd = ΣPathP (refl ,
        isFaithfulMODELForget T _ _ _ _
          (funExt (out-sq Cᴰ (gᴰ .fst .snd) ψ λ z i → gᴰ .snd i .snd z)))
      out {𝒱 , _} {g = ı () , _}

      out-β : ∀ {z} {c : Mᴰ.ob[ z ]}
        {g : ∫C (ModelCBPV T .fst ^opᴰ) [ z , (𝒞 , B) ]}
        (gᴰ : Tᴰop.Hom[ g ⋆⟨ ∫C (ModelCBPV T .fst ^opᴰ) ⟩ fᶠ ][
          c , Aᴰ ])
        → out gᴰ Tᴰop.⋆ᴰ pushᶠσ ≡ gᴰ
      out-β {𝒞 , C} {Cᴰ} {_ , ψ} gᴰ = Codomain≡ ∫MC refl refl
      out-β {𝒱 , _} {g = ı () , _}

      out-η : ∀ {z} {c : Mᴰ.ob[ z ]}
        {g : ∫C (ModelCBPV T .fst ^opᴰ) [ z , (𝒞 , B) ]}
        (hᴰ : Tᴰop.Hom[ g ][ c , Pushᶠ ])
        → out (hᴰ Tᴰop.⋆ᴰ pushᶠσ) ≡ hᴰ
      out-η {𝒞 , C} {Cᴰ} {_ , ψ} hᴰ = Codomain≡ ∫MC refl (ΣPathP (refl ,
        isFaithfulMODELForget T _ _ _ _ (funExt λ x →
          sym (η-pt Cᴰ (hᴰ .fst .snd) x))))
      out-η {𝒱 , _} {g = ı () , _}

    ModelCod-Fⱽ : CartesianLift (ModelCod ^opᴰᴰ) fᶠ Aᴰ
    ModelCod-Fⱽ = mkCartesianLift (ModelCod ^opᴰᴰ) pushᶠσ out out-β out-η

  ModelCodⱽ : MultCBPVCatⱽ (ModelCBPV T .fst) (ℓ-suc L) L
  ModelCodⱽ .fst = ModelCod
  ModelCodⱽ .snd .fst f Bᴰ = UCod-Uⱽ U Uᴰ ∫ModelCmp f Bᴰ
  ModelCodⱽ .snd .snd f Aᴰ = ModelCod-Fⱽ f Aᴰ

  ModelCodModel : ModelEnrichmentᴰ T (ModelCBPVModel T) ModelCod
  ModelCodModel .fst {A} {B} Aᴰ Bᴰ = eff , effEq
    where
    ∫Bop = ∫Model {M = B} Bᴰ .snd .fst
    P = PowerModel ⟨ A ⟩ B
    Hom = λ (M : ⟨ A ⟩ → ⟨ B .fst ⟩)
      → Tᴰ.Hom[_][_,_] {x = 𝒱 , A} {y = 𝒞 , B} (ı tt , M) Aᴰ Bᴰ
    eff : AlgebraᴰWithCarrier (Model→Algebra P) Hom
    eff op γ γᴰ op⟨γ⟩ p .fst =
      ı tt , λ z → ∫Bop op (λ v → γᴰ v .fst .snd z)
    eff op γ γᴰ op⟨γ⟩ p .snd i = ı tt , λ z →
      ((λ j → B .snd .fst op (λ v → γᴰ v .snd j .snd z))
        ∙ (λ j → p j (z .fst))) i
    interpEff : ∀ {ℓV} {V : Type ℓV} (ρ : V → ⟨ A ⟩ → ⟨ B .fst ⟩)
      (ρᴰ : ∀ v → Hom (ρ v)) t z
      → interpᴰ (Hom , eff) ρ ρᴰ t .fst .snd z
        ≡ interp (Model→Algebra (∫Model {M = B} Bᴰ))
            (λ v → ρᴰ v .fst .snd z) t
    interpEff ρ ρᴰ (var v) z = refl
    interpEff ρ ρᴰ (app op γ) z =
      cong (∫Bop op) (funExt λ v → interpEff ρ ρᴰ (γ v) z)
    effEq : IsModelᴰ P (Hom , eff)
    effEq e ρ ρᴰ = Codomain≡ ∫MC (λ i → ı tt , P .snd .snd e ρ i)
      (ΣPathP (refl , funExt λ z →
        interpEff ρ ρᴰ (lhs e) z
        ∙ ∫Model {M = B} Bᴰ .snd .snd e (λ v → ρᴰ v .fst .snd z)
        ∙ sym (interpEff ρ ρᴰ (rhs e) z)))
  ModelCodModel .snd .fst Vᴰ _ _ _ _ _ _ pᴰ =
    Codomain≡ ∫MC refl λ i → (Vᴰ Tᴰ.⋆ᴰ pᴰ i) .fst
  ModelCodModel .snd .snd Sᴰ op _ _ _ _ _ pᴰ =
    Codomain≡ ∫MC refl
      (ΣPathP (refl , funExt λ z → Sᴰ .fst .snd .snd op _ _ refl)
      ∙ (λ i → (pᴰ i Tᴰ.⋆ᴰ Sᴰ) .fst))

  module _ {M B : MOD.ob} (h : MOD [ M , B ]) where
    private
      Fh : Mᴰ.ob[ 𝒞 , B ]
      Fh = FiberModelᴰ {M = M} {N = B} h

      out : MOD [ ∫Model {M = B} Fh , M ]
      out .fst z = z .snd .fst
      out .snd op γ op⟨γ⟩ p = cong (λ z → z .snd .fst) p

      into : MOD [ M , ∫Model {M = B} Fh ]
      into .fst m = h .fst m , m , refl
      into .snd op γ op⟨γ⟩ p = ΣPathP (h .snd op γ op⟨γ⟩ p
        , ΣPathP (p , isProp→PathP (λ i → B .fst .snd _ _) _ _))

    FiberModelIso : Σ[ e ∈ CatIso MOD (∫Model {M = B} Fh) M ]
      e .fst ⋆⟨ MOD ⟩ h ≡ projHomo Fh
    FiberModelIso .fst .fst = out
    FiberModelIso .fst .snd .isIso.inv = into
    FiberModelIso .fst .snd .isIso.sec =
      isFaithfulMODELForget T _ _ _ _ refl
    FiberModelIso .fst .snd .isIso.ret =
      isFaithfulMODELForget T _ _ _ _ (funExt λ z i →
        z .snd .snd i , z .snd .fst , λ j → z .snd .snd (i ∧ j))
    FiberModelIso .snd =
      isFaithfulMODELForget T _ _ _ _ (funExt λ z → z .snd .snd)

  ModelCodAddⱽ : AddCBPVCatⱽ (ModelCBPV T .fst) (ℓ-suc L) L
  ModelCodAddⱽ .fst = ModelCodⱽ
  ModelCodAddⱽ .snd .fst = ValueTerminalsⱽUCod U Uᴰ ∫ModelCmp
  ModelCodAddⱽ .snd .snd .fst = ValueBinProductsⱽUCod U Uᴰ ∫ModelCmp
  ModelCodAddⱽ .snd .snd .snd .fst = ValueCartesianLiftsUCod U Uᴰ ∫ModelCmp
  ModelCodAddⱽ .snd .snd .snd .snd .fst = ValueInitialsⱽUCod U Uᴰ ∫ModelCmp
  ModelCodAddⱽ .snd .snd .snd .snd .snd .fst =
    ValueBinCoProductsⱽUCod U Uᴰ ∫ModelCmp
  ModelCodAddⱽ .snd .snd .snd .snd .snd .snd .fst =
    ValueOpcartesianLiftsUCod U Uᴰ ∫ModelCmp
  ModelCodAddⱽ .snd .snd .snd .snd .snd .snd .snd .fst =
    ComputationTerminalsⱽUCod U Uᴰ ∫ModelCmp (MODELFree T) (PullbacksMODEL T)
      (λ h → FiberModelᴰ h) FiberModelIso
  ModelCodAddⱽ .snd .snd .snd .snd .snd .snd .snd .snd .fst =
    ComputationBinProductsⱽUCod U Uᴰ ∫ModelCmp (MODELFree T) (PullbacksMODEL T)
      (λ h → FiberModelᴰ h) FiberModelIso
  ModelCodAddⱽ .snd .snd .snd .snd .snd .snd .snd .snd .snd =
    ComputationCartesianLiftsUCod U Uᴰ ∫ModelCmp (MODELFree T)
      (PullbacksMODEL T) (λ h → FiberModelᴰ h) FiberModelIso
