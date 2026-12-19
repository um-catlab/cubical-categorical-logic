{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.BoolNatCanonicity.Forded where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure hiding (⟨_⟩)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels

open import Cubical.Data.Bool
open import Cubical.Data.Nat
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.Data.Quiver.Base
import Cubical.Data.Equality as Eq

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets hiding (PullbacksSET)
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.CartesianClosed.Base
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More

open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Limits.LocallyCartesianClosed
  using (SliceExponentials→DependentProducts)
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Sets
open import Cubical.Categories.Displayed.Instances.Sets.Properties

open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver as FreeCCC
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Forded as FreeCCC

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

  ×⇒QUIVER : ×⇒Quiver ℓ-zero ℓ-zero
  ×⇒QUIVER .×⇒Quiver.ob = OB
  ×⇒QUIVER .×⇒Quiver.Q .mor = MOR
  ×⇒QUIVER .×⇒Quiver.Q .dom tr = ⊤
  ×⇒QUIVER .×⇒Quiver.Q .dom fl = ⊤
  ×⇒QUIVER .×⇒Quiver.Q .dom ze = ⊤
  ×⇒QUIVER .×⇒Quiver.Q .dom su = ↑ nat
  ×⇒QUIVER .×⇒Quiver.Q .cod tr = ↑ bool
  ×⇒QUIVER .×⇒Quiver.Q .cod fl = ↑ bool
  ×⇒QUIVER .×⇒Quiver.Q .cod ze = ↑ nat
  ×⇒QUIVER .×⇒Quiver.Q .cod su = ↑ nat

  private
    FREECCC = FreeCartesianClosedCategory ×⇒QUIVER
    module FREECCC = CartesianClosedCategory FREECCC

  [bool] : Type _
  [bool] = FREECCC.Hom[ ⊤ , ↑ bool ]

  [t] [f] : [bool]
  [t] = ↑ₑ ×⇒QUIVER tr
  [f] = ↑ₑ ×⇒QUIVER fl

  [nat] : Type _
  [nat] = FREECCC.Hom[ ⊤ , ↑ nat ]

  [ze] : [nat]
  [ze] = ↑ₑ ×⇒QUIVER ze

  [su] : FREECCC.Hom[ ↑ nat , ↑ nat ]
  [su] = ↑ₑ ×⇒QUIVER su

  ＂_＂ : ℕ → [nat]
  ＂ zero ＂ = [ze]
  ＂ suc n ＂ = ＂ n ＂ ⋆ₑ [su]

  CanonicalForm : OB → hSet ℓ-zero
  CanonicalForm bool = Bool , isSetBool
  CanonicalForm nat = ℕ , isSetℕ

  quoteCanonicalForm : ∀ {o} → CanonicalForm o .fst → FREECCC.Hom[ ⊤ , ↑ o ]
  quoteCanonicalForm {bool} true = [t]
  quoteCanonicalForm {bool} false = [f]
  quoteCanonicalForm {nat} n = ＂ n ＂

  private
    constOnTop : ∀ {o} (e : FREECCC.Hom[ ⊤ , ⊤ ]) (g : FREECCC.Hom[ ⊤ , o ])
      → e ⋆ₑ g ≡ g
    constOnTop e g =
      cong₂ _⋆ₑ_ (⊤→⊤IsId FREECCC.term e) refl ∙ FREECCC.⋆IdL _

  S : Section (FREECCC.C [ ⊤ ,-]) (GENELT (SET ℓ-zero))
  S = FreeCCC.elimLocalComma ×⇒QUIVER SETCC Id (CorepCartesian FREECCC.CC ⊤)
    IdentityAdjunction PullbacksSET SliceExponentialsSET
    (SliceExponentials→DependentProducts (SET ℓ-zero) PullbacksSET SliceExponentialsSET)
    (mkElimInterpᴰ
    (λ o → CanonicalForm o , quoteCanonicalForm)
    λ { tr → (λ _ → true) , funExt λ z → sym (constOnTop z [t])
      ; fl → (λ _ → false) , funExt λ z → sym (constOnTop z [f])
      ; ze → (λ _ → 0) , funExt λ z → sym (constOnTop z [ze])
      ; su → suc , refl
      })

  can : ∀ {o} (e : FREECCC.Hom[ ⊤ , ↑ o ]) → fiber quoteCanonicalForm e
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
      app : ∀ {Γ A B} → Expr ×⇒QUIVER Γ (A ⇒ B) → Expr ×⇒QUIVER Γ A
        → Expr ×⇒QUIVER Γ B
      app f a = ⟨ f , a ⟩ Eq.refl ⋆ₑ eval Eq.refl Eq.refl

      sucF : Expr ×⇒QUIVER ⊤ ((↑ nat) ⇒ (↑ nat))
      sucF = lam (π₂ Eq.refl Eq.refl ⋆ₑ [su]) Eq.refl

      twice : ∀ {Γ}
        → Expr ×⇒QUIVER Γ (((↑ nat) ⇒ (↑ nat)) ⇒ ((↑ nat) ⇒ (↑ nat)))
      twice = lam (lam (app (π₁ Eq.refl Eq.refl ⋆ₑ π₂ Eq.refl Eq.refl)
        (app (π₁ Eq.refl Eq.refl ⋆ₑ π₂ Eq.refl Eq.refl) (π₂ Eq.refl Eq.refl)))
        Eq.refl) Eq.refl

      _ : can (app sucF (＂ 2 ＂)) .fst ≡ 3
      _ = refl

      _ : can (app (app twice sucF) (＂ 0 ＂)) .fst ≡ 2
      _ = refl
