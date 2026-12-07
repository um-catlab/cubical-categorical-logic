{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Sets.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Instances.Sets hiding (PullbacksSET)
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Limits.BiCartesianClosedV
open import Cubical.Categories.Displayed.Instances.Codomain.Base public
  using (Codomain; Codomain≡; CodomainReind; CodomainReindInst)
open import Cubical.Categories.Displayed.Instances.Codomain.Cartesian

module _ {ℓ : Level} where
  SETCodCCⱽ : CartesianCategoryⱽ (SET ℓ) (ℓ-suc ℓ) ℓ
  SETCodCCⱽ = CartesianCategoryⱽCodomain PullbacksSET

  SETCodCCCⱽ : CartesianClosedCategoryⱽ (SETCC {ℓ}) (ℓ-suc ℓ) ℓ
  SETCodCCCⱽ =
    CartesianClosedCategoryⱽCodomain SETCC PullbacksSET SliceExponentialsSET

  SETCodBCCCⱽ : BiCartesianClosedCategoryⱽ (SETCC {ℓ}) (ℓ-suc ℓ) ℓ
  SETCodBCCCⱽ =
    BiCartesianClosedCategoryⱽCodomain SETCC PullbacksSET SliceExponentialsSET
      InitialSET BinCoProductsSET

module _ {ℓ : Level} {X Y : hSet ℓ} {h : ⟨ X ⟩ → ⟨ Y ⟩}
  {a : Categoryᴰ.ob[ Codomain (SET ℓ) ] X}
  {b : Categoryᴰ.ob[ Codomain (SET ℓ) ] Y} where
  mapFiber : Codomain (SET ℓ) [ h ][ a , b ]
    → ∀ {x} → fiber (a .snd) x → fiber (b .snd) (h x)
  mapFiber φ (z , p) = φ .fst z , funExt⁻ (φ .snd) z ∙ cong h p
