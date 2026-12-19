{-# OPTIONS --lossy-unification #-}
module Gluing.BiCartesianClosedCategory.BoolNatCanonicity.Forded where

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
open import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Forded as FreeBiCCC
  renaming ([_,_] to [_,+_])
open import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Quiver

open import Gluing.Canonicity

open Category
open Functor
open Section

module _ where
  data OB : Type where
    bool nat : OB

  data MOR : Type ℓ-zero where
    tr fl ze su : MOR

  open QuiverOver

  +×⇒QUIVER : +×⇒Quiver ℓ-zero ℓ-zero
  +×⇒QUIVER .+×⇒Quiver.ob = OB
  +×⇒QUIVER .+×⇒Quiver.Q .mor = MOR
  +×⇒QUIVER .+×⇒Quiver.Q .dom tr = ⊤
  +×⇒QUIVER .+×⇒Quiver.Q .dom fl = ⊤
  +×⇒QUIVER .+×⇒Quiver.Q .dom ze = ⊤
  +×⇒QUIVER .+×⇒Quiver.Q .dom su = ↑ nat
  +×⇒QUIVER .+×⇒Quiver.Q .cod tr = ↑ bool
  +×⇒QUIVER .+×⇒Quiver.Q .cod fl = ↑ bool
  +×⇒QUIVER .+×⇒Quiver.Q .cod ze = ↑ nat
  +×⇒QUIVER .+×⇒Quiver.Q .cod su = ↑ nat

  private
    module FREEBICCC = BiCartesianClosedCategory (FreeBiCartesianClosedCategory +×⇒QUIVER)

  [bool] : Type _
  [bool] = FREEBICCC.Hom[ ⊤ , ↑ bool ]

  [t] [f] : [bool]
  [t] = ↑ₑ +×⇒QUIVER tr
  [f] = ↑ₑ +×⇒QUIVER fl

  [nat] : Type _
  [nat] = FREEBICCC.Hom[ ⊤ , ↑ nat ]

  [ze] : [nat]
  [ze] = ↑ₑ +×⇒QUIVER ze

  [su] : FREEBICCC.Hom[ ↑ nat , ↑ nat ]
  [su] = ↑ₑ +×⇒QUIVER su

  ＂_＂ : ℕ → [nat]
  ＂ zero ＂ = [ze]
  ＂ suc n ＂ = ＂ n ＂ ⋆ₑ [su]

  CanonicalForm : OB → hSet ℓ-zero
  CanonicalForm bool = Bool , isSetBool
  CanonicalForm nat = ℕ , isSetℕ

  quoteCanonicalForm : ∀ {o} → CanonicalForm o .fst → FREEBICCC.Hom[ ⊤ , ↑ o ]
  quoteCanonicalForm {bool} = if_then [t] else [f]
  quoteCanonicalForm {nat} = ＂_＂

  private
    constOnTop : ∀ {o} (e : FREEBICCC.Hom[ ⊤ , ⊤ ]) (g : FREEBICCC.Hom[ ⊤ , o ])
      → g ≡ e ⋆ₑ g
    constOnTop e g = sym $
      cong₂ _⋆ₑ_ (⊤→⊤IsId FREEBICCC.term e) refl ∙ FREEBICCC.⋆IdL _

  S : Section (FREEBICCC.C [ ⊤ ,-]) (GENELT (SET ℓ-zero))
  S = FreeBiCCC.elimLocalComma +×⇒QUIVER SETCC Id
    (CorepCartesian FREEBICCC.CC ⊤) IdentityAdjunction PullbacksSET
    SliceExponentialsSET (SliceExponentials→DependentProducts (SET ℓ-zero) PullbacksSET SliceExponentialsSET)
    InitialSET BinCoProductsSET
    (mkElimInterpᴰ
    (λ o → CanonicalForm o , quoteCanonicalForm)
    λ { tr → (λ _ → true) , funExt λ _ → constOnTop _ _
      ; fl → (λ _ → false) , funExt λ _ → constOnTop _ _
      ; ze → (λ _ → 0) , funExt λ _ → constOnTop _ _
      ; su → suc , refl
      })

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
