{-# OPTIONS --lossy-unification #-}
module Gluing.Category.BoolNatCanonicity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function hiding (_∘_)
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels

open import Cubical.Data.Bool
open import Cubical.Data.Nat
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit
open import Cubical.Data.Quiver.Base
import Cubical.Data.Equality as Eq

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.UnderlyingGraph hiding (Interp)
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.TotalCategory
open import Cubical.Categories.Instances.Sets.More
open import Cubical.Categories.Instances.Free.Category.Forded as Free

open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Sets

open import Gluing.Canonicity

open Category
open Section
open QuiverOver

module _ where
  data OB : Type where
    ⊤ bool nat : OB

  data MOR : Type ℓ-zero where
    tr fl ze su : MOR

  QUIVER : Quiver ℓ-zero ℓ-zero
  QUIVER .fst = OB
  QUIVER .snd .mor = MOR
  QUIVER .snd .dom tr = ⊤
  QUIVER .snd .dom fl = ⊤
  QUIVER .snd .dom ze = ⊤
  QUIVER .snd .dom su = nat
  QUIVER .snd .cod tr = bool
  QUIVER .snd .cod fl = bool
  QUIVER .snd .cod ze = nat
  QUIVER .snd .cod su = nat

  private
    FQ = FreeCat QUIVER
    module FQ = Category FQ

  [bool] : Type _
  [bool] = FQ [ ⊤ , bool ]

  [t] [f] : [bool]
  [t] = ⇑ QUIVER tr
  [f] = ⇑ QUIVER fl

  [nat] : Type _
  [nat] = FQ [ ⊤ , nat ]

  [ze] : [nat]
  [ze] = ⇑ QUIVER ze

  [su] : FQ [ nat , nat ]
  [su] = ⇑ QUIVER su

  ＂_＂ : ℕ → [nat]
  ＂ zero ＂ = [ze]
  ＂ suc n ＂ = ＂ n ＂ ⋆⟨ FQ ⟩ [su]

  CanonicalFormBool : [bool] → hSet ℓ-zero
  CanonicalFormBool e =
    ((e ≡ [t]) ⊎ (e ≡ [f])) ,
    isSet⊎ (isProp→isSet (FQ.isSetHom _ _))
           (isProp→isSet (FQ.isSetHom _ _))

  CanonicalFormNat : [nat] → hSet ℓ-zero
  CanonicalFormNat e =
    fiber ＂_＂ e ,
    isSetΣ isSetℕ (λ _ → isProp→isSet (FQ.isSetHom _ _))

  CanonicalForm : OB → hSet ℓ-zero
  CanonicalForm ⊤ = Unit , isSetUnit
  CanonicalForm bool = Bool , isSetBool
  CanonicalForm nat = ℕ , isSetℕ

  quoteCanonicalForm : ∀ {o} → ⟨ CanonicalForm o ⟩ → FQ [ ⊤ , o ]
  quoteCanonicalForm {⊤} e = FQ.id
  quoteCanonicalForm {bool} false = [f]
  quoteCanonicalForm {bool} true = [t]
  quoteCanonicalForm {nat} n = ＂ n ＂

  S : Section (FQ [ ⊤ ,-]) (Codomain (SET ℓ-zero))
  S = elimLocal QUIVER (CodomainReind (SET ℓ-zero)) _ (record
    { _$gᴰ_ = λ o → CanonicalForm o , quoteCanonicalForm
    ; _<$g>ᴰ_ = λ
      { tr → (λ _ → true) , funExt λ _ → sym $ FQ.⋆IdL _
      ; fl → (λ _ → false) , funExt λ _ → sym $ FQ.⋆IdL _
      ; ze → (λ _ → 0), funExt λ _ → sym $ FQ.⋆IdL _
      ; su → suc , funExt λ f → refl
      } })

  can : ∀ {o} (e : FQ [ ⊤ , o ]) → fiber (quoteCanonicalForm {o}) e
  can e = canonicalize ⊤ S (_ , refl) e

  eval : ∀ {o} → FQ [ ⊤ , o ] → ⟨ CanonicalForm o ⟩
  eval e = can e .fst

  evalNat-＂_＂ : ∀ n → eval ＂ n ＂ ≡ n
  evalNat-＂_＂ zero = refl
  evalNat-＂_＂ (suc n) = cong suc (evalNat-＂_＂ n)

  canonicity-bool : Iso [bool] Bool
  canonicity-bool .Iso.fun = eval
  canonicity-bool .Iso.inv = quoteCanonicalForm
  canonicity-bool .Iso.sec false = refl
  canonicity-bool .Iso.sec true = refl
  canonicity-bool .Iso.ret e = can e .snd
  
  canonicity-nat : Iso [nat] ℕ
  canonicity-nat .Iso.fun = eval
  canonicity-nat .Iso.inv = quoteCanonicalForm
  canonicity-nat .Iso.sec = evalNat-＂_＂
  canonicity-nat .Iso.ret e = can e .snd

  private
    module Examples where
      _ : can ((FQ.id ⋆⟨ FQ ⟩ ＂ 2 ＂) ⋆⟨ FQ ⟩ (FQ.id ⋆⟨ FQ ⟩ [su])) .fst ≡ 3
      _ = refl

      _ : can (FQ.id ⋆⟨ FQ ⟩ [f]) .fst ≡ false
      _ = refl

  -- Equivalence with the old definition of canonicity
  can-bool-equiv : ∀ e → Iso (fiber (quoteCanonicalForm {bool}) e) (([t] ≡ e) ⊎ ([f] ≡ e))
  can-bool-equiv e .Iso.fun (true , pf) = inl pf
  can-bool-equiv e .Iso.fun (false , pf) = inr pf
  can-bool-equiv e .Iso.inv (inl pf) = true , pf
  can-bool-equiv e .Iso.inv (inr pf) = false , pf
  can-bool-equiv e .Iso.sec (inl _) = refl
  can-bool-equiv e .Iso.sec (inr _) = refl
  can-bool-equiv e .Iso.ret (false , _) = refl
  can-bool-equiv e .Iso.ret (true , _) = refl
