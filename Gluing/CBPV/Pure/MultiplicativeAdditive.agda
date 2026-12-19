-- Canonicity for Full Multiplicative Additive Unary Pure CBPV
{-# OPTIONS --prop --lossy-unification #-}
module Gluing.CBPV.Pure.MultiplicativeAdditive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Prop

open import Cubical.Data.Bool using (Bool ; true ; false ; if_then_else_)
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.TotalCategory hiding (elim)
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.WalkingArrow
  renaming (WalkingArrow to KIND; Vertex to Kind; l to 𝒱; r to 𝒞; ≤Vertex to ≤Kind)

open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.Opposite
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.CBPV.Unary.Additive
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Sets
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.GenElt.Sets
open import Cubical.Categories.Displayed.Instances.GenElt.Sets
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Free.Pure.MultiplicativeAdditive

open Category
open Functor
open Functorᴰ
open Section

private
  variable
    ℓ ℓ' : Level

module MultAddGluing
  (BaseTy : Kind → Type ℓ)
  (Fun : ∀ {k1 k2} → ≤Kind k1 k2
    → CBPV.Ob BaseTy k1 → CBPV.Ob BaseTy k2 → Type ℓ')
  (I : CBPV.Ob BaseTy 𝒱)
  where
  open CBPV BaseTy
  open Terms Fun

  private
    L = ℓ-max ℓ ℓ'

  pts : Functorⱽ (MultAddCBPV .fst .fst) (SetCBPV L)
  pts = points (MultAddCBPV .fst .fst) I

  module FundLem
    (ı-Ob : ∀ {k} (X : BaseTy k)
      → Categoryᴰ.ob[ GENELT (SET L) ]
          (Tm {k₁ = 𝒱} {k₂ = k} tt I (gen X) , isSetTm))
    where
    LR : ∀ {k} (Γ : Ob k) → Categoryᴰ.ob[ GENELT (SET L) ] (_ , isSetTm)
    LR = LocalElim.local-obᴰ pts (SetMultAddCBPVGenEltⱽ L) ı-Ob

    module _
      (ı-Fun : ∀ {k1 k2 Γ Δ}{k≤ : ≤Kind k1 k2} (f : Fun k≤ Γ Δ)
        → ChosenReindCategoryᴰ.Cᴰ (SetCBPVGenElt L)
            [ ı k≤ , pts .F-homᴰ (gen f) ][ LR Γ , LR Δ ])
      where
      fund-lemma : Section (∫F pts) (ChosenReindCategoryᴰ.Cᴰ (SetCBPVGenElt L))
      fund-lemma =
        LocalElim.localElim pts (SetMultAddCBPVGenEltⱽ L) ı-Ob ı-Fun

module EZ-Can where
  data BaseTy (k : Kind) : Type ℓ-zero where

  open CBPV BaseTy

  data FUN : ∀ {k1 k2} → ≤Kind k1 k2
    → Ob k1 → Ob k2 → Type ℓ-zero where

  open Terms FUN

  BoolTy : VTy
  BoolTy = [1] [+] [1]

  private
    inl' inr' : Tm tt [1] BoolTy
    inl' = [+I1]
    inr' = [+I2]

  tru fls : Tm tt [1] BoolTy
  tru = inl'
  fls = inr'

  quoteBool : Bool → Tm tt [1] BoolTy
  quoteBool b = if b then tru else fls

  module G = MultAddGluing BaseTy FUN [1]

  open G.FundLem (λ ())

  fundamentalAt : ∀ {k} {Γ : Ob k} (M : Tm tt [1] Γ)
    → fiber (LR Γ .snd) M
  fundamentalAt M =
    canonicalize (MultAddCBPV .fst .fst) [1] (fund-lemma (λ ())) M (idS , refl)

  private
    [ret]' : Tm tt BoolTy ([F] BoolTy)
    [ret]' = CartesianLiftNotation.πⱽ (TransportReind (CBPV ^opᴰ))
      (MultCBPV .snd .snd BoolTy)

    [ret]'≡ret : [ret]' ≡ [ret]
    [ret]'≡ret = cong snd
      (CBPV^op.reind-∫≡ _ _
      ∙ CBPV^op.≡in {pth = refl} (IdRS [ret]))

  private
    value-σ₁≡[+I1] :
      BinProductⱽNotation.π₁ (ChosenReind^op (TransportReind CBPV))
        (value-coproductⱽ [1] [1]) ≡ [+I1]
    value-σ₁≡[+I1] = Cop.rectifyOut {e' = refl}
      (Cop.reind-∫≡ (Category.⋆IdR (KIND ^op) _) _
      ∙ Cop.≡in {pth = refl} (IdRS [+I1]))

    value-σ₂≡[+I2] :
      BinProductⱽNotation.π₂ (ChosenReind^op (TransportReind CBPV))
        (value-coproductⱽ [1] [1]) ≡ [+I2]
    value-σ₂≡[+I2] = Cop.rectifyOut {e' = refl}
      (Cop.reind-∫≡ (Category.⋆IdR (KIND ^op) _) _
      ∙ Cop.≡in {pth = refl} (IdRS [+I2]))

    canonicalBool : ∀ V → fiber (LR BoolTy .snd) V
      → fiber quoteBool V
    canonicalBool V (inl V₁ , p) = true ,
      sym (IdLS inl')
      ∙ cong (λ W → seqS W inl') ([1η] idS ∙ sym ([1η] V₁))
      ∙ cong (seqS V₁) (sym value-σ₁≡[+I1])
      ∙ p
    canonicalBool V (inr V₂ , p) = false ,
      sym (IdLS inr')
      ∙ cong (λ W → seqS W inr') ([1η] idS ∙ sym ([1η] V₂))
      ∙ cong (seqS V₂) (sym value-σ₂≡[+I2])
      ∙ p

  AllCanonical : ∀ ((_ , M) :
    (∫C (MultAddCBPV .fst .fst)) [ (𝒱 , [1]) , (𝒞 , [F] BoolTy) ])
    → fiber (λ b → seqS (quoteBool b) [ret]) M
  AllCanonical (_ , M) =
    b .fst , cong₂ seqS (b .snd) (sym [ret]'≡ret) ∙ can .snd
    where
    can = fundamentalAt M
    b = canonicalBool _ (can .fst , refl)

private
  module Examples where
    open EZ-Can
    open CBPV BaseTy
    open Terms FUN

    _ : AllCanonical
      (_ , seqS fls ([+E] (seqS fls [ret]) (seqS tru [ret]))) .fst ≡ true
    _ = refl

    _ : AllCanonical (_ , seqS ([×I] fls tru) (seqS [×π2] [ret])) .fst
      ≡ true
    _ = refl

    _ : AllCanonical
      (_ , seqS ([&I] (seqS tru [ret]) (seqS fls [ret])) [&π2]) .fst ≡ false
    _ = refl
