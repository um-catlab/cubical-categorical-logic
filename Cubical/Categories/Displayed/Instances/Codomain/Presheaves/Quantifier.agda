{-# OPTIONS --lossy-unification #-}
module
  Cubical.Categories.Displayed.Instances.Codomain.Presheaves.Quantifier where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.CCC
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Instances.Terminal.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.UniversalQuantifier
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Fibration
open import Cubical.Categories.Displayed.Instances.Codomain.Quantifier
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects
open import Cubical.Categories.Presheaf.LocallyCartesianClosed
  using (Pullbacks𝓟; SliceExponentials𝓟)
open import Cubical.Categories.Displayed.Instances.Codomain.Presheaves.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Presheaves.Closed
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Limits.CartesianClosedV

private
  variable
    ℓC ℓC' : Level

open Functor
open NatTrans
open UniversalElement

module _ {C : Category ℓC ℓC'} (ℓ₀ : Level) where
  private
    ℓ = ℓ-max (ℓ-max ℓC ℓC') ℓ₀
    𝓟 = PSH {C = C} ℓ
    pb = Pullbacks𝓟 C ℓ

  module _ {X : Presheaf C ℓ} (Y : Categoryᴰ.ob[_] (Codomain 𝓟) X) where
    private
      module X = PresheafNotation X
      module Y = PresheafNotation (Y .fst)

    FibersPSH : Presheafᴰ X (Unitᴰ C) ℓ
    FibersPSH .F-ob (Θ , _ , x) =
      (Σ[ y ∈ Y.p[ Θ ] ] Y .snd .N-ob Θ y ≡ x)
      , isSetΣ Y.isSetPsh λ _ → isProp→isSet (X.isSetPsh _ _)
    FibersPSH .F-hom (ρ , _ , e) (y , p) =
      ρ Y.⋆ y , funExt⁻ (Y .snd .N-hom ρ) y ∙ cong (ρ X.⋆_) p ∙ e
    FibersPSH .F-id = funExt λ u →
      ΣPathPProp (λ _ → X.isSetPsh _ _) (funExt⁻ (Y .fst .F-id) (u .fst))
    FibersPSH .F-seq g g' = funExt λ u →
      ΣPathPProp (λ _ → X.isSetPsh _ _)
        (funExt⁻ (Y .fst .F-seq (g .fst) (g' .fst)) (u .fst))

    FibersIsoPSH : CatIsoⱽ (Codomain 𝓟) (ΣPsh ℓ FibersPSH) Y
    FibersIsoPSH = CatIsoⱽCodomain 𝓟
      (pshIso {P = ∫ᴾ ℓ FibersPSH} {Q = Y .fst}
        (λ _ z → z .snd .fst)
        (λ Θ y → Y .snd .N-ob Θ y , y , refl)
        (λ _ → refl)
        (λ _ _ → refl)
        (λ _ z i → z .snd .snd i , z .snd .fst , λ j → z .snd .snd (i ∧ j)))
      (makeNatTransPath (funExt λ _ → funExt λ z → z .snd .snd))

  UniversalQuantifiersPSHCod :
    UniversalQuantifiers (PSHCod {C = C} ℓ) (×𝓟 C ℓ) isFibrationPSHCod
  UniversalQuantifiersPSHCod {A = A} Aᴰ =
    UniversalQuantifierChangeOfObjects (Codomain 𝓟) (ΣPsh ℓ)
      (λ c → ×𝓟 C ℓ (c , A))
      (λ Δ yᴰ → isFibrationCodomain pb yᴰ _ (×𝓟 C ℓ (Δ , A) .element .fst))
      (Pull _) (PullIsoPSH _)
      (UniversalQuantifiersCodomain pb (SliceExponentials𝓟 C ℓ₀) (×𝓟 C ℓ)
        (ΣPsh ℓ Aᴰ))
      (FibersPSH _) (FibersIsoPSH _)

PSHCodCCCⱽ : {C : Category ℓC ℓC'} (ℓ₀ : Level)
  → CartesianClosedCategoryⱽ (𝓟-CC C ℓ₀) _ _
PSHCodCCCⱽ ℓ₀ .CartesianClosedCategoryⱽ.CCⱽ =
  cartesiancategoryⱽ (PSHCod _) TerminalsⱽPSHCod BinProductsⱽPSHCod
    isFibrationPSHCod
PSHCodCCCⱽ ℓ₀ .CartesianClosedCategoryⱽ.lrⱽ = AllLRⱽPSHCod
PSHCodCCCⱽ ℓ₀ .CartesianClosedCategoryⱽ.expⱽ = ExponentialsⱽPSHCod ℓ₀
PSHCodCCCⱽ ℓ₀ .CartesianClosedCategoryⱽ.forallⱽ = UniversalQuantifiersPSHCod ℓ₀
