{-
  A family of modalities with elimination into reflected types at
  other levels. Ordinary Modality.◯-rec stays in a single universe.
-}
module Cubical.Modalities.Family where

open import Cubical.Foundations.Prelude
open import Cubical.Modalities.Modality
open import Cubical.Modalities.Instances.Identity
open import Cubical.Modalities.Instances.PropositionalTruncation
import Cubical.HITs.PropositionalTruncation as PT

open Modality

record ModalFamily : Typeω where
  field
    at : ∀ {ℓ} → Modality ℓ
    bind : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} →
      ◯ at X → (X → ◯ at Y) → ◯ at Y
    bind-η : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'}
      (x : X) (f : X → ◯ at Y) → bind (η at x) f ≡ f x

  fmap : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} →
    (X → Y) → ◯ at X → ◯ at Y
  fmap f x = bind x (λ a → η at (f a))

open ModalFamily

split mere : ModalFamily
split .at = identityModality
split .bind x f = f x
split .bind-η _ _ = refl
mere .at = propTruncModality
mere .bind x f = PT.rec PT.squash₁ f x
mere .bind-η _ _ = refl
