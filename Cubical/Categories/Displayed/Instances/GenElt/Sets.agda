{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.GenElt.Sets where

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
open import Cubical.Categories.Displayed.Instances.GenElt.Base public
  using (GENELT; GENELT≡; GENELTReind)
open import Cubical.Categories.Displayed.Instances.GenElt.Cartesian
open import Cubical.Categories.Displayed.Instances.Comma.Properties
open import Cubical.Categories.Functor.Base using (Id)
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Limits.LocallyCartesianClosed
  using (SliceExponentials→DependentProducts)

module _ {ℓ : Level} where
  SETGenEltCCⱽ : CartesianCategoryⱽ (SET ℓ) (ℓ-suc ℓ) ℓ
  SETGenEltCCⱽ = CartesianCategoryⱽGENELT PullbacksSET

  private
    SETComma : BiCartesianClosedCategoryⱽ (SETCC {ℓ}) (ℓ-suc ℓ) ℓ
    SETComma = BiCartesianClosedCategoryⱽComma SETCC Id IdentityAdjunction
      PullbacksSET SliceExponentialsSET
      (SliceExponentials→DependentProducts (SET ℓ) PullbacksSET
        SliceExponentialsSET)
      InitialSET BinCoProductsSET
    module SETComma = BiCartesianClosedCategoryⱽ SETComma

  SETGenEltCCCⱽ : CartesianClosedCategoryⱽ (SETCC {ℓ}) (ℓ-suc ℓ) ℓ
  SETGenEltCCCⱽ .CartesianClosedCategoryⱽ.CCⱽ = SETComma.CCⱽ
  SETGenEltCCCⱽ .CartesianClosedCategoryⱽ.lrⱽ = SETComma.lrⱽ
  SETGenEltCCCⱽ .CartesianClosedCategoryⱽ.expⱽ = SETComma.expⱽ
  SETGenEltCCCⱽ .CartesianClosedCategoryⱽ.forallⱽ = SETComma.forallⱽ

  SETGenEltBCCCⱽ : BiCartesianClosedCategoryⱽ (SETCC {ℓ}) (ℓ-suc ℓ) ℓ
  SETGenEltBCCCⱽ .BiCartesianClosedCategoryⱽ.CCCⱽ = SETGenEltCCCⱽ
  SETGenEltBCCCⱽ .BiCartesianClosedCategoryⱽ.initⱽ = SETComma.initⱽ
  SETGenEltBCCCⱽ .BiCartesianClosedCategoryⱽ.bcpⱽ = SETComma.bcpⱽ
  SETGenEltBCCCⱽ .BiCartesianClosedCategoryⱽ.opcartesianLifts =
    SETComma.opcartesianLifts

module _ {ℓ : Level} {X Y : hSet ℓ} {h : ⟨ X ⟩ → ⟨ Y ⟩}
  {a : Categoryᴰ.ob[ GENELT (SET ℓ) ] X}
  {b : Categoryᴰ.ob[ GENELT (SET ℓ) ] Y} where
  mapFiber : GENELT (SET ℓ) [ h ][ a , b ]
    → ∀ {x} → fiber (a .snd) x → fiber (b .snd) (h x)
  mapFiber φ (z , p) = φ .fst z , funExt⁻ (φ .snd) z ∙ cong h p
