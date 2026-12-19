{-# OPTIONS --lossy-unification #-}
module Gluing.BiCartesianClosedCategory.BoolNatCanonicity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure hiding (⟨_⟩)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels

open import Cubical.Data.Bool
open import Cubical.Data.Nat hiding (_+_)
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Sum.Properties
open import Cubical.Data.Unit
open import Cubical.Data.Sigma as Sigma hiding (_×_)
open import Cubical.Data.Quiver.Base
import Cubical.Data.Equality as Eq

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Instances.Sets hiding (PullbacksSET)
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Instances.TotalCategory as ∫C
open import Cubical.Categories.Limits.BiCartesianClosed.Base
open import Cubical.Categories.Displayed.Instances.Weaken.UncurriedProperties
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Limits.LocallyCartesianClosed
  using (SliceExponentials→DependentProducts)
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Sets
open import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Base as
  FreeBiCCC

open import Gluing.Canonicity

open Category hiding (_⋆_; id; ⋆IdL; ⋆IdR; ⋆Assoc; isSetHom)
open Functor
open Section

module _ where
  data OB : Type where
    bool nat : OB

  data MOR : Type ℓ-zero where
    tr fl ze su : MOR

  open QuiverOver

  QUIVER : QuiverOver (Ob OB) ℓ-zero
  QUIVER .mor = MOR
  QUIVER .dom tr = ⊤
  QUIVER .dom fl = ⊤
  QUIVER .dom ze = ⊤
  QUIVER .dom su = ↑ nat
  QUIVER .cod tr = ↑ bool
  QUIVER .cod fl = ↑ bool
  QUIVER .cod ze = ↑ nat
  QUIVER .cod su = ↑ nat

  private
    module FREEBICCC =
      BiCartesianClosedCategory (FreeBiCartesianClosedCategory OB QUIVER)

  [bool] : Type _
  [bool] = FREEBICCC.Hom[ ⊤ , ↑ bool ]

  [t] [f] : [bool]
  [t] = gen tr
  [f] = gen fl

  [nat] : Type _
  [nat] = FREEBICCC.Hom[ ⊤ , ↑ nat ]

  [ze] : [nat]
  [ze] = gen ze

  [su] : FREEBICCC.Hom[ ↑ nat , ↑ nat ]
  [su] = gen su

  ＂_＂ : ℕ → [nat]
  ＂ zero ＂ = [ze]
  ＂ suc n ＂ = ＂ n ＂ ⋆ [su]

  CanonicalForm : OB → hSet ℓ-zero
  CanonicalForm bool = Bool , isSetBool
  CanonicalForm nat = ℕ , isSetℕ

  quoteCanonicalForm : ∀ {o} → CanonicalForm o .fst → FREEBICCC.Hom[ ⊤ , ↑ o ]
  quoteCanonicalForm {bool} = if_then [t] else [f]
  quoteCanonicalForm {nat} = ＂_＂

  private
    constOnTop : ∀ {o} (e : FREEBICCC.Hom[ ⊤ , ⊤ ]) (g : FREEBICCC.Hom[ ⊤ , o ])
      → g ≡ e ⋆ g
    constOnTop e g = sym $
      cong₂ _⋆_ (⊤→⊤IsId FREEBICCC.term e) refl ∙ FREEBICCC.⋆IdL _

  S : Section (FREEBICCC.C [ ⊤ ,-]) (GENELT (SET ℓ-zero))
  S = FreeBiCCC.elimLocalComma OB QUIVER SETCC Id
    (CorepCartesian FREEBICCC.CC ⊤) IdentityAdjunction PullbacksSET
    SliceExponentialsSET
      (SliceExponentials→DependentProducts (SET ℓ-zero) PullbacksSET
        SliceExponentialsSET)
    InitialSET BinCoProductsSET
    (λ o → CanonicalForm o , quoteCanonicalForm)
    λ { tr → (λ _ → true) , funExt λ _ → constOnTop _ _
      ; fl → (λ _ → false) , funExt λ _ → constOnTop _ _
      ; ze → (λ _ → 0) , funExt λ _ → constOnTop _ _
      ; su → suc , refl
      }

  can : ∀ {o} (e : FREEBICCC.Hom[ ⊤ , o ])
    → fiber (S .F-obᴰ o .snd) e
  can e = canonicalize ⊤ S (FREEBICCC.id , refl) e

  evalClosedTerm : ∀ {o} → (FREEBICCC.C [ ⊤ , ↑ o ]) → CanonicalForm o .fst
  evalClosedTerm e = can e .fst

  evalNat-＂_＂ : ∀ n → evalClosedTerm ＂ n ＂ ≡ n
  evalNat-＂ zero ＂ = refl
  evalNat-＂ suc n ＂ = cong suc (evalNat-＂_＂ n)

  canonicity-bool : Iso [bool] Bool
  canonicity-bool .Iso.fun = evalClosedTerm
  canonicity-bool .Iso.inv = quoteCanonicalForm
  canonicity-bool .Iso.sec false = refl
  canonicity-bool .Iso.sec true = refl
  canonicity-bool .Iso.ret e = can e .snd

  canonicity-nat : Iso [nat] ℕ
  canonicity-nat .Iso.fun = evalClosedTerm
  canonicity-nat .Iso.inv = quoteCanonicalForm
  canonicity-nat .Iso.sec = evalNat-＂_＂
  canonicity-nat .Iso.ret e = can e .snd

  private
    module Examples where
      E = FREEBICCC.Hom[_,_]

      app : ∀ {Γ a b} → E Γ (a ⇒ b) → E Γ a → E Γ b
      app f a = ⟨_,_⟩ f a ⋆ eval

      sucF : E ⊤ (↑ nat ⇒ ↑ nat)
      sucF = lam (π₂ ⋆ gen su)

      twice : ∀ {Γ} → E Γ ((↑ nat ⇒ ↑ nat) ⇒ (↑ nat ⇒ ↑ nat))
      twice = lam (lam (app (π₁ ⋆ π₂) (app (π₁ ⋆ π₂) π₂)))

      _ : can ((⟨_,_⟩ (＂ 1 ＂) (gen tr) ⋆ π₁) ⋆ gen su) .fst ≡ 2
      _ = refl

      _ : can (app sucF (＂ 2 ＂)) .fst ≡ 3
      _ = refl

      _ : can (app (app twice sucF) (＂ 0 ＂)) .fst ≡ 2
      _ = refl

      case : ∀ {Γ} → E Γ (↑ nat + ↑ bool) → E Γ (↑ nat)
      case x = x ⋆ ⦅_,_⦆ (gen su) (! ⋆ ＂ 7 ＂)

      _ : can (case (＂ 2 ＂ ⋆ ι₁)) .fst ≡ 3
      _ = refl

      _ : can (case (gen tr ⋆ ι₂)) .fst ≡ 7
      _ = refl
