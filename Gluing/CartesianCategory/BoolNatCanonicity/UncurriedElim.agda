{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianCategory.BoolNatCanonicity.UncurriedElim where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels

open import Cubical.Data.Bool
open import Cubical.Data.Nat
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit
open import Cubical.Data.Quiver.Base

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets hiding (PullbacksSET)
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.Terminal.More

open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Sets

open import Cubical.Categories.Instances.Free.CartesianCategory.ProductQuiver
open import Cubical.Categories.Instances.Free.CartesianCategory.Base as FreeCC
open import Cubical.Categories.Instances.Free.CartesianCategory.UncurriedElim as FreeCC

open import Gluing.Canonicity

open Category
open Functor
open Section
open QuiverOver

module _ where
  data OB : Type where
    bool nat : OB

  data MOR : Type ℓ-zero where
    tr fl ze su : MOR

  ×QUIVER : ×Quiver ℓ-zero ℓ-zero
  ×QUIVER .×Quiver.ob = OB
  ×QUIVER .×Quiver.Q .mor = MOR
  ×QUIVER .×Quiver.Q .dom tr = ⊤
  ×QUIVER .×Quiver.Q .dom fl = ⊤
  ×QUIVER .×Quiver.Q .dom ze = ⊤
  ×QUIVER .×Quiver.Q .dom su = ↑ nat
  ×QUIVER .×Quiver.Q .cod tr = ↑ bool
  ×QUIVER .×Quiver.Q .cod fl = ↑ bool
  ×QUIVER .×Quiver.Q .cod ze = ↑ nat
  ×QUIVER .×Quiver.Q .cod su = ↑ nat

  private
    FREECC = FreeCartesianCategory ×QUIVER
    module FREECC = CartesianCategory FREECC

  [bool] : Type _
  [bool] = FREECC.Hom[ ⊤ , ↑ bool ]

  [t] [f] : [bool]
  [t] = ↑ₑ tr
  [f] = ↑ₑ fl

  [nat] : Type _
  [nat] = FREECC.Hom[ ⊤ , ↑ nat ]

  [ze] : [nat]
  [ze] = ↑ₑ ze

  [su] : FREECC.Hom[ ↑ nat , ↑ nat ]
  [su] = ↑ₑ su

  ＂_＂ : ℕ → [nat]
  ＂ zero ＂ = [ze]
  ＂ suc n ＂ = ＂ n ＂ ⋆ₑ [su]

  CanonicalForm : OB → hSet ℓ-zero
  CanonicalForm bool = Bool , isSetBool
  CanonicalForm nat = ℕ , isSetℕ

  quoteCanonicalForm : ∀ {o} → ⟨ CanonicalForm o ⟩ → FREECC.Hom[ ⊤ , ↑ o ]
  quoteCanonicalForm {bool} true = [t]
  quoteCanonicalForm {bool} false = [f]
  quoteCanonicalForm {nat} n = ＂ n ＂

  private
    constOnTop : ∀ {o} (e : FREECC.Hom[ ⊤ , ⊤ ]) (g : FREECC.Hom[ ⊤ , o ])
      → e ⋆ₑ g ≡ g
    constOnTop e g =
      cong₂ _⋆ₑ_ (⊤→⊤IsId FREECC.term e) refl ∙ FREECC.⋆IdL _

  S : Section (FREECC.C [ ⊤ ,-]) (GENELT (SET ℓ-zero))
  S = FreeCC.elimLocalComma ×QUIVER Id (FREECC.C [ ⊤ ,-]) IdentityAdjunction
    PullbacksSET (mkInterpᴰ
    (λ o → CanonicalForm o , quoteCanonicalForm)
    λ { tr → (λ _ → true) , funExt λ z → sym (constOnTop z [t])
      ; fl → (λ _ → false) , funExt λ z → sym (constOnTop z [f])
      ; ze → (λ _ → 0) , funExt λ z → sym (constOnTop z [ze])
      ; su → suc , refl
      })

  can : ∀ {o} (e : FREECC.Hom[ ⊤ , ↑ o ]) → fiber quoteCanonicalForm e
  can = canonicalize ⊤ S (_ , refl)

  evalNat-＂_＂ : ∀ n → can ＂ n ＂ .fst ≡ n
  evalNat-＂_＂ zero = refl
  evalNat-＂_＂ (suc n) = cong suc (evalNat-＂_＂ n)

  canonicity-bool : Iso [bool] Bool
  canonicity-bool .Iso.fun e = can e .fst
  canonicity-bool .Iso.inv = quoteCanonicalForm
  canonicity-bool .Iso.sec false = refl
  canonicity-bool .Iso.sec true = refl
  canonicity-bool .Iso.ret e = can e .snd

  canonicity-nat : Iso [nat] ℕ
  canonicity-nat .Iso.fun e = can e .fst
  canonicity-nat .Iso.inv = quoteCanonicalForm
  canonicity-nat .Iso.sec = evalNat-＂_＂
  canonicity-nat .Iso.ret e = can e .snd

  private
    module Examples where
      _ : can (((＂ 1 ＂ FREECC.,p [t]) ⋆ₑ FREECC.π₁) ⋆ₑ [su]) .fst ≡ 2
      _ = refl

      _ : can (([f] FREECC.,p ＂ 0 ＂) ⋆ₑ FREECC.π₁) .fst ≡ false
      _ = refl
