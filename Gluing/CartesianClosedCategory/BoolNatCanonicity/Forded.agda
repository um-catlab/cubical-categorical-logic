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
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.CartesianClosed.Base
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More

open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Sets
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

  CanonicalFormBool : [bool] → hSet ℓ-zero
  CanonicalFormBool e =
    ((e ≡ [t]) ⊎ (e ≡ [f])) ,
    isSet⊎ (isProp→isSet (FREECCC.isSetHom _ _))
           (isProp→isSet (FREECCC.isSetHom _ _))

  CanonicalFormNat : [nat] → hSet ℓ-zero
  CanonicalFormNat e =
    fiber ＂_＂ e ,
    isSetΣ isSetℕ (λ _ → isProp→isSet (FREECCC.isSetHom _ _))

  private
    constOnTop : ∀ {o} (e : FREECCC.Hom[ ⊤ , ⊤ ]) (g : FREECCC.Hom[ ⊤ , o ])
      → e ⋆ₑ g ≡ g
    constOnTop e g =
      cong₂ _⋆ₑ_ (⊤→⊤IsId FREECCC.term e) refl ∙ FREECCC.⋆IdL _

  S : Section (FREECCC.C [ ⊤ ,-]) (Codomain (SET ℓ-zero))
  S = FreeCCC.elimLocal ×⇒QUIVER
    (CorepCartesian FREECCC.CC ⊤)
    SETCodCCCⱽ (mkElimInterpᴰ
    (λ { bool → Σcmp ℓ-zero CanonicalFormBool
       ; nat → Σcmp ℓ-zero CanonicalFormNat })
    λ { tr → mk ℓ-zero λ z → (_ , inl (constOnTop z [t])) , refl
      ; fl → mk ℓ-zero λ z → (_ , inr (constOnTop z [f])) , refl
      ; ze → mk ℓ-zero λ z →
          (_ , 0 , sym (constOnTop z [ze])) , refl
      ; su → mk ℓ-zero λ z →
          (_ , suc (z .snd .fst) , cong₂ _⋆ₑ_ (z .snd .snd) refl) , refl
      })

  can : ∀ {o} (e : FREECCC.Hom[ ⊤ , o ])
    → Fib ℓ-zero {Y = (FREECCC.C [ ⊤ ,-]) ⟅ o ⟆} (S .F-obᴰ o) e
  can = canonicalize ⊤ S (_ , refl)

  canonNat : [nat] → ℕ
  canonNat e = can e .fst .snd .fst

  ⟦-⟧SET : Functor FREECCC.C (SET ℓ-zero)
  ⟦-⟧SET = FreeCCC.rec ×⇒QUIVER SETCCC (mkElimInterpᴰ
    (λ { bool → Bool , isSetBool ; nat → ℕ , isSetℕ })
    λ { tr → λ _ → true ; fl → λ _ → false
      ; ze → λ _ → 0 ; su → suc })

  evalBool : [bool] → Bool
  evalBool e = ⟦-⟧SET .F-hom e tt*

  evalNat : [nat] → ℕ
  evalNat e = ⟦-⟧SET .F-hom e tt*

  evalNat-＂_＂ : ∀ n → evalNat ＂ n ＂ ≡ n
  evalNat-＂_＂ zero = refl
  evalNat-＂_＂ (suc n) = cong suc (evalNat-＂_＂ n)

  canonicity-bool : Iso [bool] Bool
  canonicity-bool = BoolIso.canonicity-bool [t] [f] evalBool refl refl
    (λ e → Fib→⊎ (can e))

  canonicity-nat : Iso [nat] ℕ
  canonicity-nat = NatIso.canonicity-nat ＂_＂ evalNat evalNat-＂_＂
    (λ e → Fib→fiber ＂_＂ (can e))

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

      _ : canonNat (app sucF (＂ 2 ＂)) ≡ 3
      _ = refl

      _ : canonNat (app (app twice sucF) (＂ 0 ＂)) ≡ 2
      _ = refl
