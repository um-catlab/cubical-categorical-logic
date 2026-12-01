{-# OPTIONS --prop --lossy-unification #-}
module Cubical.Categories.Displayed.CBPV.Unary.Instances.Codomain.StateAlg where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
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
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.CBPV.Unary.Additive
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.StateAlgEnrichment
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.StateAlg.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Codomain.FromU

module _ (ℓ : Level) where
  ∫SA : Category (ℓ-suc ℓ) ℓ
  ∫SA = ∫C (StateAlgCBPV {ℓ = ℓ} .fst)

  private
    U = StateAlgForget {ℓ = ℓ}

  StateAlgCod : CBPVCatᴰ (StateAlgCBPV {ℓ = ℓ} .fst) (ℓ-suc ℓ) ℓ
  StateAlgCod = UCod U

  StateAlgCodReind : ChosenReind StateAlgCod
  StateAlgCodReind = UCodReind U

  private
    module Tᴰ = Categoryᴰ StateAlgCod

  StateAlgCodⱽ : MultCBPVCatⱽ (StateAlgCBPV {ℓ = ℓ} .fst) (ℓ-suc ℓ) ℓ
  StateAlgCodⱽ .fst = StateAlgCod
  StateAlgCodⱽ .snd .fst f Bᴰ = UCod-Uⱽ U f Bᴰ
  StateAlgCodⱽ .snd .snd f Aᴰ = UCod-Fⱽ U StateAlgFree f Aᴰ

  StateAlgCodState : StateAlgEnrichmentᴰ (StateAlgCBPVState {ℓ = ℓ}) StateAlgCod
  StateAlgCodState .fst {A} {B} Aᴰ Bᴰ = eff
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
      Codomain≡ ∫SA _ (ΣPathP (refl , funExt λ _ → B'.wt-rd false _ _))
    eff .StateAlgᴰ.wt-rdᴰ true _ _ _ _ =
      Codomain≡ ∫SA _ (ΣPathP (refl , funExt λ _ → B'.wt-rd true _ _))
    eff .StateAlgᴰ.rd-wtᴰ _ _ =
      Codomain≡ ∫SA _ (ΣPathP (refl , funExt λ _ → B'.rd-wt _))
    eff .StateAlgᴰ.wt-wtᴰ _ _ _ _ =
      Codomain≡ ∫SA _ (ΣPathP (refl , funExt λ _ → B'.wt-wt _ _ _))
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
  StateAlgCodAddⱽ .snd .fst = ValueTerminalsⱽUCod U
  StateAlgCodAddⱽ .snd .snd .fst = ValueBinProductsⱽUCod U
  StateAlgCodAddⱽ .snd .snd .snd .fst = ValueCartesianLiftsUCod U
  StateAlgCodAddⱽ .snd .snd .snd .snd .fst = ValueInitialsⱽUCod U
  StateAlgCodAddⱽ .snd .snd .snd .snd .snd .fst = ValueBinCoProductsⱽUCod U
  StateAlgCodAddⱽ .snd .snd .snd .snd .snd .snd .fst =
    ValueOpcartesianLiftsUCod U
  StateAlgCodAddⱽ .snd .snd .snd .snd .snd .snd .snd .fst =
    ComputationTerminalsⱽUCod U StateAlgFree PullbacksSTATEALG
  StateAlgCodAddⱽ .snd .snd .snd .snd .snd .snd .snd .snd .fst =
    ComputationBinProductsⱽUCod U StateAlgFree PullbacksSTATEALG
  StateAlgCodAddⱽ .snd .snd .snd .snd .snd .snd .snd .snd .snd =
    ComputationCartesianLiftsUCod U StateAlgFree PullbacksSTATEALG
