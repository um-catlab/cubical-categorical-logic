{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Presheaves.Closed where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.LocallyCartesianClosed
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Instances.Terminal.Base
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.Exponential
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Limits
open import Cubical.Categories.Displayed.Instances.Codomain.Fibration
open import Cubical.Categories.Displayed.Instances.Codomain.Closed
open import Cubical.Categories.Displayed.Instances.Codomain.Presheaves.Base

private
  variable
    ℓC ℓC' : Level

open Functor
open NatTrans

module _ {C : Category ℓC ℓC'} {ℓ : Level} where
  private
    𝓟 = PSH {C = C} ℓ
    pb = Pullbacks𝓟 C ℓ

  module _ {X : Presheaf C ℓ} (a : Presheafᴰ X (Unitᴰ C) ℓ) where
    private
      module X = PresheafNotation X

    lrPSH : isLRⱽObᴰ (Codomain 𝓟) (ΣPsh ℓ a)
    lrPSH = BinProductsⱽ+Fibration→AllLRⱽ (Codomain 𝓟)
      (BinProductsⱽCodomain pb) (isFibrationCodomain pb) (ΣPsh ℓ a)

    LRⱽIsoPSHCod : ∀ {Γ} (c : Presheafᴰ Γ (Unitᴰ C) ℓ) (k : 𝓟 [ Γ , X ])
      → CatIsoⱽ (Codomain 𝓟) (ΣPsh ℓ (c ×ᴾ Pull k a))
          (lrPSH (ΣPsh ℓ c) k .fst)
    LRⱽIsoPSHCod {Γ} c k = CatIsoⱽCodomain 𝓟
      (pshIso {P = ∫ᴾ ℓ (c ×ᴾ Pull k a)}
        (λ _ z → ( z .snd .fst .fst
                 , (z .snd .snd .fst .snd .fst , z .snd .snd .fst .fst)
                   , z .snd .snd .fst .snd .snd)
               , z .snd .fst .snd ∙ sym (z .snd .snd .snd))
        (λ _ w → w .fst .fst .fst
          , (w .fst .fst , refl)
          , ((w .fst .snd .fst .snd , w .fst .snd .fst .fst , w .fst .snd .snd)
            , sym (w .snd)))
        (λ _ → funExt λ _ →
          ΣPathPProp (λ _ → Γ.isSetPsh _ _)
            (≡-× refl (ΣPathPProp (λ _ → X.isSetPsh _ _) refl)))
        (λ _ _ → ΣPathPProp (λ _ → Γ.isSetPsh _ _) refl)
        (λ _ z → ΣPathP
          ( z .snd .fst .snd
          , ΣPathP
            ( ΣPathPProp (λ _ → Γ.isSetPsh _ _) refl
            , ΣPathPProp (λ _ → Γ.isSetPsh _ _) refl))))
      (makeNatTransPath (funExt λ _ → funExt λ z → z .snd .fst .snd))
      where
      module Γ = PresheafNotation Γ

  AllLRⱽPSHCod : AllLRⱽ (PSHCod {C = C} ℓ)
  AllLRⱽPSHCod a = LRⱽChangeOfObjects (Codomain 𝓟) (ΣPsh ℓ) (lrPSH a)
    (λ c k → c ×ᴾ Pull k a) (LRⱽIsoPSHCod a)

module _ {C : Category ℓC ℓC'} (ℓ₀ : Level) where
  private
    ℓ = ℓ-max (ℓ-max ℓC ℓC') ℓ₀
    𝓟 = PSH {C = C} ℓ
    pb = Pullbacks𝓟 C ℓ
    exps = SliceExponentials𝓟 C ℓ₀

  module _ {X : Presheaf C ℓ} where
    infixr 5 _⇒ᴾ_

    _⇒ᴾ_ : Presheafᴰ X (Unitᴰ C) ℓ → Presheafᴰ X (Unitᴰ C) ℓ
      → Presheafᴰ X (Unitᴰ C) ℓ
    a ⇒ᴾ b = SliceExpPsh C ℓ₀ (ΣPsh ℓ a) (ΣPsh ℓ b)

  ExponentialsⱽPSHCod : Exponentialsⱽ (PSHCod {C = C} ℓ) AllLRⱽPSHCod
  ExponentialsⱽPSHCod a b = ExponentialⱽChangeOfObjects (Codomain 𝓟) (ΣPsh ℓ)
    (lrPSH a) (λ c k → c ×ᴾ Pull k a) (LRⱽIsoPSHCod a)
    (ExponentialsⱽCodomain pb exps (ΣPsh ℓ a) (ΣPsh ℓ b))
    (a ⇒ᴾ b)
    (CatIsoⱽCodomain 𝓟 idCatIso (makeNatTransPath refl))
