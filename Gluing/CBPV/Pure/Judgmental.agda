{-# OPTIONS --prop --lossy-unification #-}
module Gluing.CBPV.Pure.Judgmental where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)

open import Cubical.Prop

open import Cubical.Data.Bool
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Empty as Empty
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.TotalCategory hiding (elim)
open import Cubical.Categories.Instances.WalkingArrow
  renaming (WalkingArrow to KIND; Vertex to Kind; l to 𝓥; r to 𝓒; ≤Vertex to ≤Kind)

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Free.Pure.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Sets
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Sets
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.GenElt.Sets

open Category
open Section

private
  variable
    ℓ ℓ' ℓ'' ℓᴰ ℓᴰ' ℓD ℓD' ℓCᴰ ℓCᴰ' : Level

open Functorᴰ

-- A CBPV model
module UnaryGluing
  (Ob : Kind → Type ℓ)
  (Fun : ∀ {k1 k2} → ≤Kind k1 k2 → Ob k1 → Ob k2 → Type ℓ')
  (𝟙 : Ob 𝓥)
  where
  VTy = Ob 𝓥
  CTy = Ob 𝓒

  open CBPV Ob Fun

  -- TODO: make this a general definition?
  closed : Functorⱽ CBPV (SetCBPV (ℓ-max ℓ ℓ'))
  closed .F-obᴰ Γ = CBPV.Hom[ _ ][ 𝟙 , Γ ] , isSetTm
  closed .F-homᴰ f g = seqS g f
  closed .F-idᴰ i g = IdRS g i
  closed .F-seqᴰ f g i h = AssocS h f g (~ i)

  module FundLem
    (ı-Ob : ∀ {k} → (Γ : Ob k)
      → Categoryᴰ.ob[ GENELT (SET (ℓ-max ℓ ℓ')) ] (Tm tt 𝟙 Γ , isSetTm))
    (ı-Fun : ∀ {k1 k2 Γ Δ}{k≤ : ≤Kind k1 k2} (f : Fun k≤ Γ Δ)
      → ChosenReindCategoryᴰ.Cᴰ (SetCBPVGenElt (ℓ-max ℓ ℓ'))
          [ ı k≤ , closed .F-homᴰ (gen f) ][
          ı-Ob Γ , ı-Ob Δ ])
    where
    fund-lemma :
      Section _ (ChosenReindCategoryᴰ.Cᴰ (SetCBPVGenElt (ℓ-max ℓ ℓ')))
    fund-lemma =
      LocalElim.localElim closed (SetCBPVGenElt (ℓ-max ℓ ℓ')) ı-Ob ı-Fun

    canonical : ∀ (M : Tm tt 𝟙 Γ)
      → fiber (ı-Ob 𝟙 .snd) idS → fiber (ı-Ob Γ .snd) M
    canonical M lem .fst = fund-lemma .F-homᴰ (_ , M) .fst (lem .fst)
    canonical M lem .snd =
      funExt⁻ (fund-lemma .F-homᴰ (_ , M) .snd) (lem .fst)
      ∙ cong (λ N → seqS N M) (lem .snd)
      ∙ IdLS M

module EZ-Can where
  OB : Kind → Type ℓ-zero
  OB k = Unit

  𝟙 : OB 𝓥
  𝟙 = tt

  Ans : OB 𝓒
  Ans = tt

  FUN : {k1 k2 : Kind} → ≤Kind k1 k2 → OB k1 → OB k2 → Type ℓ-zero
  FUN {𝓥} {𝓥} _ Γ Δ = Empty.⊥
  FUN {𝓥} {𝓒} _ Γ Δ = Bool
  FUN {𝓒} {k2} _ Γ Δ = Empty.⊥

  open CBPV OB FUN

  tru fls : Tm {k1 = 𝓥}{k2 = 𝓒} _ 𝟙 Ans
  tru = gen true
  fls = gen false

  CanonicalForm : Kind → hSet ℓ-zero
  CanonicalForm 𝓥 = Unit , isSetUnit
  CanonicalForm 𝓒 = Bool , isSetBool

  quoteCanonicalForm : ∀ {k} {Γ : OB k} → CanonicalForm k .fst
    → Tm {k1 = 𝓥}{k2 = k} _ 𝟙 Γ
  quoteCanonicalForm {𝓥} _ = idS
  quoteCanonicalForm {𝓒} b = if b then tru else fls

  private
    ı-Ob : ∀ {k} (Γ : OB k)
      → Categoryᴰ.ob[ GENELT (SET ℓ-zero) ] (Tm {k1 = 𝓥} _ 𝟙 Γ , isSetTm)
    ı-Ob {k} Γ = CanonicalForm k , quoteCanonicalForm

  open UnaryGluing.FundLem OB FUN 𝟙 ı-Ob
    (λ { {𝓥} {𝓒} true → (λ _ → true) , funExt λ _ → sym (IdLS tru)
       ; {𝓥} {𝓒} false → (λ _ → false) , funExt λ _ → sym (IdLS fls) })

  AllCanonical : ∀ ((_ , M) : (∫C CBPV) [ (𝓥 , 𝟙) , (𝓒 , Ans) ])
    → fiber quoteCanonicalForm M
  AllCanonical (_ , M) = canonical M (tt , refl)

private
  module Examples where
    open EZ-Can
    open CBPV OB FUN

    _ : AllCanonical (_ , seqS idS (seqS tru idS)) .fst ≡ true
    _ = refl

    _ : AllCanonical (_ , seqS (seqS idS idS) fls) .fst ≡ false
    _ = refl
