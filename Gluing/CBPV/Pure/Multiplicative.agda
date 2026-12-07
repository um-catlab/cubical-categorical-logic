{-# OPTIONS --prop --lossy-unification #-}
module Gluing.CBPV.Pure.Multiplicative where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Structure

open import Cubical.Prop

open import Cubical.Data.Bool using (Bool ; true ; false ; if_then_else_ ; isSetBool)
open import Cubical.Data.Unit
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.TotalCategory hiding (elim)
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.WalkingArrow
  renaming (WalkingArrow to KIND; Vertex to Kind; l to 𝓥; r to 𝓒; ≤Vertex to ≤Kind)

open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.Opposite
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Sets
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Codomain.Sets
open import Cubical.Categories.Displayed.Instances.Codomain.Sets
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Free.Pure.Multiplicative

open Category
open Functor
open Functorᴰ
open Section

private
  variable
    ℓ ℓ' : Level

module MultiplicativeGluing
  (BaseTy : Kind → Type ℓ)
  (Fun : ∀ {k1 k2} → ≤Kind k1 k2
    → CBPV.Ob BaseTy k1 → CBPV.Ob BaseTy k2 → Type ℓ')
  (𝟙 : BaseTy 𝓥)
  where
  open CBPV BaseTy
  open Terms Fun

  private
    L = ℓ-max ℓ ℓ'

  pts : Functorⱽ CBPV (SetCBPV L)
  pts = points CBPV (gen 𝟙)

  module FundLem
    (ı-Ob : ∀ {k} (X : BaseTy k)
      → Categoryᴰ.ob[ Codomain (SET L) ]
          (Tm {k1 = 𝓥} {k2 = k} tt (gen {k = 𝓥} 𝟙) (gen {k = k} X) , isSetTm))
    where
    LR : ∀ {k} (Γ : Ob k) → Categoryᴰ.ob[ Codomain (SET L) ] (_ , isSetTm)
    LR = LocalElim.local-obᴰ pts (SetCBPVCodⱽ L) ı-Ob

    module _
      (ı-Fun : ∀ {k1 k2 Γ Δ}{k≤ : ≤Kind k1 k2} (f : Fun k≤ Γ Δ)
        → ChosenReindCategoryᴰ.Cᴰ (SetCBPVCod L)
            [ ı k≤ , pts .F-homᴰ (gen f) ][ LR Γ , LR Δ ])
      where
      fund-lemma : Section (∫F pts) (ChosenReindCategoryᴰ.Cᴰ (SetCBPVCod L))
      fund-lemma =
        LocalElim.localElim pts (SetCBPVCodⱽ L) ı-Ob ı-Fun

      canonical : ∀ (M : Tm tt (gen 𝟙) Γ)
        → fiber (LR (gen 𝟙) .snd) idS → fiber (LR Γ .snd) M
      canonical M lem .fst = fund-lemma .F-homᴰ (_ , M) .fst (lem .fst)
      canonical M lem .snd =
        funExt⁻ (fund-lemma .F-homᴰ (_ , M) .snd) (lem .fst)
        ∙ cong (λ N → seqS N M) (lem .snd)
        ∙ IdLS M

module EZ-Can where
  data BaseTy : Kind → Type ℓ-zero where
    𝟙 Ans : BaseTy 𝓥

  open CBPV BaseTy

  data FUN : ∀ {k1 k2} → ≤Kind k1 k2
    → Ob k1 → Ob k2 → Type ℓ-zero where
    true false : FUN {k1 = 𝓥} {k2 = 𝓥} tt
      (gen {k = 𝓥} 𝟙) (gen {k = 𝓥} Ans)

  open Terms FUN

  tru fls : Tm {k1 = 𝓥} {k2 = 𝓥} tt
    (gen {k = 𝓥} 𝟙) (gen {k = 𝓥} Ans)
  tru = gen true
  fls = gen false

  CanonicalForm : ∀ {k} → BaseTy k → hSet ℓ-zero
  CanonicalForm 𝟙 = Unit , isSetUnit
  CanonicalForm Ans = Bool , isSetBool

  quoteCanonicalForm : ∀ {k} {X : BaseTy k} → CanonicalForm X .fst
    → Tm {k1 = 𝓥} {k2 = k} tt (gen {k = 𝓥} 𝟙) (gen {k = k} X)
  quoteCanonicalForm {X = 𝟙} _ = idS
  quoteCanonicalForm {X = Ans} b = if b then tru else fls

  module G = MultiplicativeGluing BaseTy FUN 𝟙

  open G.FundLem (λ X → CanonicalForm X , quoteCanonicalForm)

  private
    [ret]' : Tm tt (gen Ans) ([F] (gen Ans))
    [ret]' = CartesianLiftNotation.πⱽ (CBPV ^opᴰ)
      (MultCBPV .snd .snd (gen Ans))

    [ret]'≡ret : [ret]' ≡ [ret]
    [ret]'≡ret = cong snd
      (CBPV^op.reind-filler⁻ _
      ∙ CBPV^op.≡in {pth = refl} (IdRS [ret]))

  quoteBool : Bool → Tm tt (gen 𝟙) ([F] (gen Ans))
  quoteBool b = seqS (if b then tru else fls) [ret]

  AllCanonical : ∀ ((_ , M) :
    (∫C (MultCBPV .fst)) [ (𝓥 , gen 𝟙) , (𝓒 , [F] (gen Ans)) ])
    → fiber quoteBool M
  AllCanonical (_ , M) =
    can .fst , cong (seqS _) (sym [ret]'≡ret) ∙ can .snd
    where
    can = canonical
      (λ { true → (λ _ → true) , funExt λ _ → sym (IdLS tru)
         ; false → (λ _ → false) , funExt λ _ → sym (IdLS fls) })
      M (tt , refl)

private
  module Examples where
    open EZ-Can
    open CBPV BaseTy
    open Terms FUN

    _ : AllCanonical (_ , seqS tru [ret]) .fst ≡ true
    _ = refl

    _ : AllCanonical (_ , seqS fls (seqS [ret] ([bind] [ret]))) .fst
      ≡ false
    _ = refl

    _ : AllCanonical (_ , seqS ([thunk] (seqS tru [ret])) [force]) .fst
      ≡ true
    _ = refl
