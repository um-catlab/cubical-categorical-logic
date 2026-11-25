{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Sets.Closed where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Sets hiding (PullbacksSET)
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.Sets.Base
  hiding (_[-][-,_])
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.Exponential
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.UniversalQuantifier
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Limits.BiCartesianClosedV
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects.Representable
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Fibration
open import Cubical.Categories.Displayed.Instances.Codomain.Closed
open import Cubical.Categories.Displayed.Instances.Codomain.Quantifier
open import Cubical.Categories.Displayed.Instances.Codomain.Sets.Base

module _ {ℓ : Level} where
  private
    module SETᴰ = Categoryᴰ (SETᴰ ℓ ℓ)
    F = Σcmp ℓ .Functorᴰ.F-obᴰ
    lrCod = AllLRⱽCodomain (PullbacksSET {ℓ}) SliceExponentialsSET

  module _ {X : hSet ℓ} where
    infixr 5 _⇒Cod_

    _⇒Cod_ : SETᴰ.ob[ X ] → SETᴰ.ob[ X ] → SETᴰ.ob[ X ]
    (a ⇒Cod b) x = (Fib ℓ a x → Fib ℓ b x) , isSet→ (isSetFib ℓ b x)

    Fibers : Categoryᴰ.ob[_] (Codomain (SET ℓ)) X → SETᴰ.ob[ X ]
    Fibers Y x = fiber (Y .snd) x
      , isSetΣ (Y .fst .snd) λ _ → isProp→isSet (X .snd _ _)

    FibersIso : (Y : Categoryᴰ.ob[_] (Codomain (SET ℓ)) X)
      → CatIsoⱽ (Codomain (SET ℓ)) (F (Fibers Y)) Y
    FibersIso Y = CatIsoⱽCodomain (SET ℓ)
      ( (λ z → z .snd .fst)
      , isiso (λ v → Y .snd v , v , refl) refl
          (funExt λ z → ΣPathP
            (z .snd .snd , ΣPathPProp (λ _ → X .snd _ _) refl)))
      (funExt λ z → z .snd .snd)

  module _ {X W : hSet ℓ} (a : SETᴰ.ob[ X ]) (c : SETᴰ.ob[ W ])
    (k : ⟨ W ⟩ → ⟨ X ⟩) where
    ×PullIso : CatIsoⱽ (Codomain (SET ℓ)) (F (c ×Cod Pull k a))
      (lrCod (F a) (F c) k .fst)
    ×PullIso = CatIsoⱽCodomain (SET ℓ)
      ( (λ z → ( z .snd .fst .fst
               , (z .snd .snd .fst .snd .fst , z .snd .snd .fst .fst)
               , z .snd .snd .fst .snd .snd)
             , z .snd .fst .snd ∙ sym (z .snd .snd .snd))
      , isiso
          (λ v → v .fst .fst .fst
            , (v .fst .fst , refl)
            , (v .fst .snd .fst .snd , v .fst .snd .fst .fst , v .fst .snd .snd)
            , sym (v .snd))
          (funExt λ v → ΣPathPProp (λ _ → W .snd _ _) refl)
          (funExt λ z → ΣPathP
            ( z .snd .fst .snd
            , ΣPathP
              ( ΣPathPProp (λ _ → W .snd _ _) refl
              , ΣPathPProp (λ _ → W .snd _ _) refl))))
      (funExt λ z → z .snd .fst .snd)

  AllLRⱽSETCod : AllLRⱽ (SETCod ℓ)
  AllLRⱽSETCod a = LRⱽChangeOfObjects (Codomain (SET ℓ)) F (lrCod (F a))
    (λ c k → c ×Cod Pull k a) (×PullIso a)

  ExponentialsⱽSETCod : Exponentialsⱽ (SETCod ℓ) AllLRⱽSETCod
  ExponentialsⱽSETCod a b = ExponentialⱽChangeOfObjects (Codomain (SET ℓ)) F
    (lrCod (F a)) (λ c k → c ×Cod Pull k a) (×PullIso a)
    (ExponentialsⱽCodomain PullbacksSET SliceExponentialsSET (F a) (F b))
    (a ⇒Cod b)
    (CatIsoⱽCodomain (SET ℓ) ((λ z → z) , isiso (λ z → z) refl refl) refl)

  UniversalQuantifiersSETCod :
    UniversalQuantifiers (SETCod ℓ) BinProductsSET isFibrationSETCod
  UniversalQuantifiersSETCod {A = A} Aᴰ =
    UniversalQuantifierChangeOfObjects (Codomain (SET ℓ)) F
      (λ c → BinProductsSET (c , A))
      (λ Δ yᴰ → isFibrationCodomain PullbacksSET yᴰ _ fst)
      (Pull fst) (PullIso fst)
      (UniversalQuantifiersCodomain PullbacksSET SliceExponentialsSET
        BinProductsSET (F Aᴰ))
      (Fibers _) (FibersIso _)

SETCodCCCⱽ : ∀ {ℓ} → CartesianClosedCategoryⱽ (SETCC {ℓ}) (ℓ-suc ℓ) ℓ
SETCodCCCⱽ .CartesianClosedCategoryⱽ.CCⱽ = SETCodCCⱽ
SETCodCCCⱽ .CartesianClosedCategoryⱽ.lrⱽ = AllLRⱽSETCod
SETCodCCCⱽ .CartesianClosedCategoryⱽ.expⱽ = ExponentialsⱽSETCod
SETCodCCCⱽ .CartesianClosedCategoryⱽ.forallⱽ = UniversalQuantifiersSETCod

SETCodBCCCⱽ : ∀ {ℓ} → BiCartesianClosedCategoryⱽ (SETCC {ℓ}) (ℓ-suc ℓ) ℓ
SETCodBCCCⱽ .BiCartesianClosedCategoryⱽ.CCCⱽ = SETCodCCCⱽ
SETCodBCCCⱽ .BiCartesianClosedCategoryⱽ.initⱽ = InitialsⱽSETCod
SETCodBCCCⱽ .BiCartesianClosedCategoryⱽ.bcpⱽ = BinCoProductsⱽSETCod
SETCodBCCCⱽ .BiCartesianClosedCategoryⱽ.opcartesianLifts = isOpfibrationSETCod
