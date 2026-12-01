{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Sets.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv using (fiber)

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.Sets hiding (PullbacksSET)
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Functor.More using (FullyFaithfulᴰ)
open import Cubical.Categories.Displayed.Instances.Sets.Base
  hiding (_[-][-,_])
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Limits.BiCartesianClosedV
open import Cubical.Categories.Displayed.Instances.Codomain.Base public
  using (Codomain; Codomain≡; CodomainReind; CodomainReindInst)
open import Cubical.Categories.Displayed.Instances.Codomain.Cartesian

module _ (ℓ : Level) where
  private
    module Cod = Categoryᴰ (Codomain (SET ℓ))

  Σcmp : {X : hSet ℓ} → (⟨ X ⟩ → hSet ℓ) → Cod.ob[ X ]
  Σcmp {X} P .fst .fst = Σ ⟨ X ⟩ λ x → ⟨ P x ⟩
  Σcmp {X} P .fst .snd = isSetΣ (X .snd) λ x → P x .snd
  Σcmp {X} P .snd = fst

  Fib : {Y : hSet ℓ} → Cod.ob[ Y ] → ⟨ Y ⟩ → Type ℓ
  Fib Q y = fiber (Q .snd) y

  Pointwise : {X Y : hSet ℓ} (h : ⟨ X ⟩ → ⟨ Y ⟩) (P : Cod.ob[ X ])
    (Q : Cod.ob[ Y ]) → Type ℓ
  Pointwise h P Q = (z : ⟨ P .fst ⟩) → Fib Q (h (P .snd z))

  module _ {X Y : hSet ℓ} {h : ⟨ X ⟩ → ⟨ Y ⟩} {P : Cod.ob[ X ]}
    {Q : Cod.ob[ Y ]} where
    pt : Cod.Hom[ h ][ P , Q ] → Pointwise h P Q
    pt φ z .fst = φ .fst z
    pt φ z .snd i = φ .snd i z

    mk : Pointwise h P Q → Cod.Hom[ h ][ P , Q ]
    mk g .fst z = g z .fst
    mk g .snd i z = g z .snd i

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

module _ (ℓ : Level) where
  open Functorᴰ

  FamilyDisplayMap : Functorⱽ (SETᴰ ℓ ℓ) (Codomain (SET ℓ))
  FamilyDisplayMap .F-obᴰ = Σcmp ℓ
  FamilyDisplayMap .F-homᴰ {f = h} φ .fst z = h (z .fst) , φ (z .fst) (z .snd)
  FamilyDisplayMap .F-homᴰ φ .snd = refl
  FamilyDisplayMap .F-idᴰ = Codomain≡ (SET ℓ) refl refl
  FamilyDisplayMap .F-seqᴰ φ ψ = Codomain≡ (SET ℓ) refl refl

  isFullyFaithfulFamilyDisplayMap : FullyFaithfulᴰ FamilyDisplayMap
  isFullyFaithfulFamilyDisplayMap h P Q .fst ψ x p =
    subst (λ y → ⟨ Q y ⟩) (funExt⁻ (ψ .snd) (x , p)) (ψ .fst (x , p) .snd)
  isFullyFaithfulFamilyDisplayMap h P Q .snd .fst ψ =
    Codomain≡ (SET ℓ) refl (funExt λ z → ΣPathP
      ( sym (funExt⁻ (ψ .snd) z)
      , symP (subst-filler (λ y → ⟨ Q y ⟩) (funExt⁻ (ψ .snd) z)
          (ψ .fst z .snd))))
  isFullyFaithfulFamilyDisplayMap h P Q .snd .snd φ =
    funExt λ x → funExt λ p → transportRefl (φ x p)
