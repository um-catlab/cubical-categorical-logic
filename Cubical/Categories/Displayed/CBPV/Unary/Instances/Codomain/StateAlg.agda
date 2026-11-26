{-# OPTIONS --prop --lossy-unification #-}
module Cubical.Categories.Displayed.CBPV.Unary.Instances.Codomain.StateAlg where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Structure

open import Cubical.Prop

open import Cubical.Data.Bool
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Algebra.State
open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Fiber hiding (fiber)
open import Cubical.Categories.Instances.TotalCategory using (∫C)
open import Cubical.Categories.Instances.WalkingArrow
  renaming (l to 𝒱; r to 𝒞)

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Sets
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.CBPV.Unary.Additive
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.StateAlgEnrichment
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.StateAlg.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Codomain.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Codomain.FromU

module _ (ℓ : Level) where
  ∫SA : Category (ℓ-suc ℓ) ℓ
  ∫SA = ∫C (StateAlgCBPV {ℓ = ℓ} .fst)

  private
    U = StateAlgForget {ℓ = ℓ}
    Uᴰ = StateAlgForgetᴰ {ℓ = ℓ} {ℓᴰ = ℓ}
    module SAᴰ = Categoryᴰ (StateAlgCBPVᴰ ℓ ℓ)

  ∫Alg : ∀ {B : StateAlgebra ℓ} → SAᴰ.ob[ 𝒞 , B ] → StateAlgebra ℓ
  ∫Alg {B} Bᴰ .fst .fst = Σ ⟨ B .fst ⟩ λ b → ⟨ Bᴰ .fst b ⟩
  ∫Alg {B} Bᴰ .fst .snd = isSetΣ (B .fst .snd) λ b → Bᴰ .fst b .snd
  ∫Alg {B} Bᴰ .snd = StateAlgᴰ.∫ (Bᴰ .snd)

  projHomo : ∀ {B : StateAlgebra ℓ} (Bᴰ : SAᴰ.ob[ 𝒞 , B ])
    → Homo fst (∫Alg Bᴰ .snd) (B .snd)
  projHomo Bᴰ .Homo.rd-hom _ _ _ p = cong fst p
  projHomo Bᴰ .Homo.wt-hom _ _ _ p = cong fst p

  ∫AlgCmp : ∀ {B} → Categoryᴰ.ob[_] (STATEALGᴰ ℓ ℓ) B
    → Categoryᴰ.ob[_] (Codomain (STATEALG ℓ)) B
  ∫AlgCmp Bᴰ = ∫Alg Bᴰ , fst , projHomo Bᴰ

  StateAlgCod : CBPVCatᴰ (StateAlgCBPV {ℓ = ℓ} .fst) (ℓ-suc ℓ) ℓ
  StateAlgCod = UCod U Uᴰ ∫AlgCmp

  StateAlgCodReind : ChosenReind StateAlgCod
  StateAlgCodReind = UCodReind U Uᴰ ∫AlgCmp

  private
    module Tᴰ = Categoryᴰ StateAlgCod

  module _ {M B : StateAlgebra ℓ} (h : StateAlgHom M B) where
    private
      module M = StateAlg (M .snd)
      module B = StateAlg (B .snd)
      module h = Homo (h .snd)
      isSetB = B .fst .snd

    FibAlg : StateAlgᴰ (B .snd) (fiber (h .fst))
    FibAlg .StateAlgᴰ.rdᴰ u v =
      M.rd (u .fst) (v .fst) , h.rd-hom' _ _ ∙ cong₂ B.rd (u .snd) (v .snd)
    FibAlg .StateAlgᴰ.wtᴰ b u =
      M.wt b (u .fst) , h.wt-hom' _ _ ∙ cong (B.wt b) (u .snd)
    FibAlg .StateAlgᴰ.wt-rdᴰ false _ _ u v =
      ΣPathP (M.wt-rd false _ _ , isProp→PathP (λ i → isSetB _ _) _ _)
    FibAlg .StateAlgᴰ.wt-rdᴰ true _ _ u v =
      ΣPathP (M.wt-rd true _ _ , isProp→PathP (λ i → isSetB _ _) _ _)
    FibAlg .StateAlgᴰ.rd-wtᴰ _ u =
      ΣPathP (M.rd-wt _ , isProp→PathP (λ i → isSetB _ _) _ _)
    FibAlg .StateAlgᴰ.wt-wtᴰ _ _ _ u =
      ΣPathP (M.wt-wt _ _ _ , isProp→PathP (λ i → isSetB _ _) _ _)

    FibStateAlgᴰ : SAᴰ.ob[ 𝒞 , B ]
    FibStateAlgᴰ .fst b .fst = fiber (h .fst) b
    FibStateAlgᴰ .fst b .snd =
      isSetΣ (M .fst .snd) λ _ → isProp→isSet (isSetB _ _)
    FibStateAlgᴰ .snd = FibAlg

    private
      out : StateAlgHom (∫Alg FibStateAlgᴰ) M
      out .fst z = z .snd .fst
      out .snd .Homo.rd-hom _ _ _ p = cong (λ z → z .snd .fst) p
      out .snd .Homo.wt-hom _ _ _ p = cong (λ z → z .snd .fst) p

      into : StateAlgHom M (∫Alg FibStateAlgᴰ)
      into .fst m = h .fst m , m , refl
      into .snd .Homo.rd-hom _ _ _ p = ΣPathP (h.rd-hom _ _ _ p
        , ΣPathP (p , isProp→PathP (λ i → isSetB _ _) _ _))
      into .snd .Homo.wt-hom _ _ _ p = ΣPathP (h.wt-hom _ _ _ p
        , ΣPathP (p , isProp→PathP (λ i → isSetB _ _) _ _))

    FibStateAlgIso : Σ[ e ∈ CatIso (STATEALG ℓ) (∫Alg FibStateAlgᴰ) M ]
      e .fst ⋆⟨ STATEALG ℓ ⟩ h ≡ ∫AlgCmp FibStateAlgᴰ .snd
    FibStateAlgIso .fst .fst = out
    FibStateAlgIso .fst .snd .isIso.inv = into
    FibStateAlgIso .fst .snd .isIso.sec = ∫Homo≡ _ _ (M .fst .snd) refl
    FibStateAlgIso .fst .snd .isIso.ret =
      ∫Homo≡ _ _ (∫Alg FibStateAlgᴰ .fst .snd) (funExt λ z i →
        z .snd .snd i , z .snd .fst , λ j → z .snd .snd (i ∧ j))
    FibStateAlgIso .snd =
      ∫Homo≡ _ _ isSetB (funExt λ z → z .snd .snd)

  StateAlgCodⱽ : MultCBPVCatⱽ (StateAlgCBPV {ℓ = ℓ} .fst) (ℓ-suc ℓ) ℓ
  StateAlgCodⱽ .fst = StateAlgCod
  StateAlgCodⱽ .snd .fst f Bᴰ = UCod-Uⱽ U Uᴰ ∫AlgCmp f Bᴰ
  StateAlgCodⱽ .snd .snd f Aᴰ =
    UCod-Fⱽ U Uᴰ ∫AlgCmp StateAlgFree FibStateAlgᴰ FibStateAlgIso f Aᴰ

  StateAlgCodState : StateAlgEnrichmentᴰ (StateAlgCBPVState {ℓ = ℓ}) StateAlgCod
  StateAlgCodState .fst {A} {B} Aᴰ Bᴰ = eff
    where
    module B = StateAlg (B .snd)
    module ∫B = StateAlg (∫Alg Bᴰ .snd)
    eff : StateAlgᴰ (StateAlgCBPVState .fst A B)
      (λ M → Tᴰ.Hom[_][_,_] {x = 𝒱 , A} {y = 𝒞 , B} (ı tt , M) Aᴰ Bᴰ)
    eff .StateAlgᴰ.rdᴰ mt mf .fst =
      ı tt , λ z → ∫B.rd (mt .fst .snd z) (mf .fst .snd z)
    eff .StateAlgᴰ.rdᴰ mt mf .snd i =
      ı tt , λ z → B.rd (mt .snd i .snd z) (mf .snd i .snd z)
    eff .StateAlgᴰ.wtᴰ b m .fst = ı tt , λ z → ∫B.wt b (m .fst .snd z)
    eff .StateAlgᴰ.wtᴰ b m .snd i = ı tt , λ z → B.wt b (m .snd i .snd z)
    eff .StateAlgᴰ.wt-rdᴰ false _ _ _ _ =
      Codomain≡ ∫SA _ (ΣPathP (refl , funExt λ _ → ∫B.wt-rd false _ _))
    eff .StateAlgᴰ.wt-rdᴰ true _ _ _ _ =
      Codomain≡ ∫SA _ (ΣPathP (refl , funExt λ _ → ∫B.wt-rd true _ _))
    eff .StateAlgᴰ.rd-wtᴰ _ _ =
      Codomain≡ ∫SA _ (ΣPathP (refl , funExt λ _ → ∫B.rd-wt _))
    eff .StateAlgᴰ.wt-wtᴰ _ _ _ _ =
      Codomain≡ ∫SA _ (ΣPathP (refl , funExt λ _ → ∫B.wt-wt _ _ _))
  StateAlgCodState .snd .fst Vᴰ .Homoᴰ.rd-homᴰ _ _ _ _ _ _ _ pᴰ =
    Codomain≡ ∫SA _ λ i → (Vᴰ Tᴰ.⋆ᴰ pᴰ i) .fst
  StateAlgCodState .snd .fst Vᴰ .Homoᴰ.wt-homᴰ _ _ _ _ _ _ pᴰ =
    Codomain≡ ∫SA _ λ i → (Vᴰ Tᴰ.⋆ᴰ pᴰ i) .fst
  StateAlgCodState .snd .snd Sᴰ .Homoᴰ.rd-homᴰ _ _ _ _ _ _ _ pᴰ =
    Codomain≡ ∫SA _ ((λ i → (pᴰ i Tᴰ.⋆ᴰ Sᴰ) .fst)
      ∙ ΣPathP (refl , funExt λ _ → Homo.rd-hom' (Sᴰ .fst .snd .snd) _ _))
  StateAlgCodState .snd .snd Sᴰ .Homoᴰ.wt-homᴰ _ _ _ _ _ _ pᴰ =
    Codomain≡ ∫SA _ ((λ i → (pᴰ i Tᴰ.⋆ᴰ Sᴰ) .fst)
      ∙ ΣPathP (refl , funExt λ _ → Homo.wt-hom' (Sᴰ .fst .snd .snd) _ _))

  StateAlgCodAddⱽ : AddCBPVCatⱽ (StateAlgCBPV {ℓ = ℓ} .fst) (ℓ-suc ℓ) ℓ
  StateAlgCodAddⱽ .fst = StateAlgCodⱽ
  StateAlgCodAddⱽ .snd .fst = ValueTerminalsⱽUCod U Uᴰ ∫AlgCmp
  StateAlgCodAddⱽ .snd .snd .fst = ValueBinProductsⱽUCod U Uᴰ ∫AlgCmp
  StateAlgCodAddⱽ .snd .snd .snd .fst = ValueCartesianLiftsUCod U Uᴰ ∫AlgCmp
  StateAlgCodAddⱽ .snd .snd .snd .snd .fst = ValueInitialsⱽUCod U Uᴰ ∫AlgCmp
  StateAlgCodAddⱽ .snd .snd .snd .snd .snd .fst =
    ValueBinCoProductsⱽUCod U Uᴰ ∫AlgCmp
  StateAlgCodAddⱽ .snd .snd .snd .snd .snd .snd .fst =
    ValueOpcartesianLiftsUCod U Uᴰ ∫AlgCmp
  StateAlgCodAddⱽ .snd .snd .snd .snd .snd .snd .snd .fst =
    ComputationTerminalsⱽUCod U Uᴰ ∫AlgCmp StateAlgFree PullbacksSTATEALG
      FibStateAlgᴰ FibStateAlgIso
  StateAlgCodAddⱽ .snd .snd .snd .snd .snd .snd .snd .snd .fst =
    ComputationBinProductsⱽUCod U Uᴰ ∫AlgCmp StateAlgFree PullbacksSTATEALG
      FibStateAlgᴰ FibStateAlgIso
  StateAlgCodAddⱽ .snd .snd .snd .snd .snd .snd .snd .snd .snd =
    ComputationCartesianLiftsUCod U Uᴰ ∫AlgCmp StateAlgFree PullbacksSTATEALG
      FibStateAlgᴰ FibStateAlgIso
