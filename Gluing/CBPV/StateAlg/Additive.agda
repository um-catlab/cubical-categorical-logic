-- Canonicity for Full Multiplicative Additive Unary CBPV with a state effect
{-# OPTIONS --prop --lossy-unification #-}
module Gluing.CBPV.StateAlg.Additive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.More

open import Cubical.Prop

open import Cubical.Data.Bool as Bool hiding (elim)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit

open import Cubical.Algebra.State
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.TotalCategory hiding (elim)
open import Cubical.Categories.Instances.WalkingArrow
  renaming (WalkingArrow to KIND; Vertex to Kind; l to 𝒱; r to 𝒞; ≤Vertex to ≤Kind)

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.Opposite
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Eq.Conversion.CartesianV
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.StateAlgEnrichment
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.StateAlg.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Codomain.StateAlg
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Free.BoolState.Additive

open Category
open Functor
open Functorᴰ
open Section

private
  variable
    ℓ ℓ' : Level

module StateAlgGluing
  (BaseTy : Kind → Type ℓ)
  (Fun : ∀ {k1 k2} → ≤Kind k1 k2
    → CBPV.Ob BaseTy k1 → CBPV.Ob BaseTy k2 → Type ℓ')
  (I : CBPV.Ob BaseTy 𝒱)
  where
  open CBPV BaseTy
  open Terms Fun

  private
    L = ℓ-max ℓ ℓ'

  pts : Functorⱽ (AddCBPV .fst .fst) (StateAlgCBPV {ℓ = L} .fst)
  pts = points (AddCBPV .fst .fst) CBPVState I

  ptsPreservesState :
    PreservesStateAlgEnrichment pts CBPVState StateAlgCBPVState
  ptsPreservesState = pointsPreservesState CBPV CBPVState I

module BoolStateSyntax where
  data BaseTy (k : Kind) : Type ℓ-zero where

  open CBPV BaseTy

  data FUN : ∀ {k1 k2} → ≤Kind k1 k2
    → Ob k1 → Ob k2 → Type ℓ-zero where

  open Terms FUN public

  UnitTy BoolTy : VTy
  UnitTy = [1]
  BoolTy = UnitTy [+] UnitTy

  private
    inl' inr' : Tm tt UnitTy BoolTy
    inl' = [+I1]
    inr' = [+I2]

  tru fls : Tm tt UnitTy BoolTy
  tru = inl'
  fls = inr'

  quoteBool : Bool → Tm tt UnitTy BoolTy
  quoteBool false = fls
  quoteBool true = tru

  module G = StateAlgGluing BaseTy FUN UnitTy

  module Fundamental = LocalElim
    G.pts
    (StateAlgCodAddⱽ ℓ-zero)
    StateAlgCBPVState
    G.ptsPreservesState
    (StateAlgCodState ℓ-zero)

  baseObject : ∀ {k} (X : BaseTy k)
    → Categoryᴰ.ob[_] (ChosenReindCategoryᴰ.Cᴰ (StateAlgCod ℓ-zero))
        (k , G.pts .F-obᴰ (gen X))
  baseObject ()

  fundamentalLemma :
    Section (∫F G.pts) (ChosenReindCategoryᴰ.Cᴰ (StateAlgCod ℓ-zero))
  fundamentalLemma =
    Fundamental.localElim baseObject λ ()

  LRCarrier : ∀ {k} (Γ : Ob k) → Type ℓ-zero
  LRCarrier {k = 𝒱} Γ = ⟨ Fundamental.local-obᴰ baseObject Γ .fst ⟩
  LRCarrier {k = 𝒞} Γ = ⟨ Fundamental.local-obᴰ baseObject Γ .fst .fst ⟩

  LRTerm : ∀ {k} {Γ : Ob k} → LRCarrier Γ → Tm tt UnitTy Γ
  LRTerm {k = 𝒱} {Γ} = Fundamental.local-obᴰ baseObject Γ .snd
  LRTerm {k = 𝒞} {Γ} = Fundamental.local-obᴰ baseObject Γ .snd .fst

  canonical : ∀ {k} {Γ : Ob k} (M : Tm tt UnitTy Γ) → fiber (LRTerm {Γ = Γ}) M
  canonical {k = 𝒱} M =
    run .fst .snd idS , (λ i → run .snd i .snd idS) ∙ IdLS M
    where run = fundamentalLemma .F-homᴰ (_ , M)
  canonical {k = 𝒞} M =
    run .fst .snd idS , (λ i → run .snd i .snd idS) ∙ IdLS M
    where run = fundamentalLemma .F-homᴰ (_ , M)

  private
    [ret]' : Tm tt BoolTy ([F] BoolTy)
    [ret]' = CartesianLiftNotation.πⱽ (CBPV ^opᴰ)
      (MultCBPV .snd .snd BoolTy)

    [ret]'≡ret : [ret]' ≡ [ret]
    [ret]'≡ret = cong snd
      (Cop.reind-filler⁻ _
      ∙ Cop.≡in {pth = refl} (IdRS [ret]))

    value-σ₁≡[+I1] :
      BinProductⱽNotation.π₁ (CBPV ^opᴰ)
        (value-coproductⱽ UnitTy UnitTy) ≡ [+I1]
    value-σ₁≡[+I1] = Cop.rectifyOut {e' = refl}
      (Cop.reind-filler⁻ (Category.⋆IdR (KIND ^op) _)
      ∙ Cop.≡in {pth = refl} (IdRS [+I1]))

    value-σ₂≡[+I2] :
      BinProductⱽNotation.π₂ (CBPV ^opᴰ)
        (value-coproductⱽ UnitTy UnitTy) ≡ [+I2]
    value-σ₂≡[+I2] = Cop.rectifyOut {e' = refl}
      (Cop.reind-filler⁻ (Category.⋆IdR (KIND ^op) _)
      ∙ Cop.≡in {pth = refl} (IdRS [+I2]))

    canonicalBool : ∀ V → fiber (LRTerm {Γ = BoolTy}) V → fiber quoteBool V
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

  interpretFreeStateBool :
    ⟨ FreeStateAlgebra (Bool , isSetBool) .fst ⟩
    → Tm tt UnitTy ([F] BoolTy)
  interpretFreeStateBool = recFSA-f Bool
    (StateAlgEff UnitTy ([F] BoolTy))
    (λ b → seqS (quoteBool b) [ret])

  closed-FBool-surjective : ∀ M → fiber interpretFreeStateBool M
  closed-FBool-surjective M .fst b =
    can .fst b .fst , canonicalBool _ (can .fst b .snd , refl) .fst
    where can = canonical M
  closed-FBool-surjective M .snd =
    cong₂ [rd]
      (cong ([wt] (can .fst true .fst))
        (cong₂ seqS (canonicalBool _ (can .fst true .snd , refl) .snd)
          (sym [ret]'≡ret)))
      (cong ([wt] (can .fst false .fst))
        (cong₂ seqS (canonicalBool _ (can .fst false .snd , refl) .snd)
          (sym [ret]'≡ret)))
    ∙ can .snd
    where can = canonical M

  unquote-FBool : Tm _ UnitTy ([F] BoolTy)
    → ⟨ FreeStateAlgebra (Bool , isSetBool) .fst ⟩
  unquote-FBool M = closed-FBool-surjective M .fst

open BoolStateSyntax public

private
  module Examples where
    _ : unquote-FBool (seqS tru [ret]) true ≡ (true , true)
    _ = refl

    _ : unquote-FBool
      ([rd] ([wt] false (seqS tru [ret])) ([wt] true (seqS fls [ret]))) true
      ≡ (false , true)
    _ = refl

    _ : unquote-FBool ([wt] true (seqS fls [ret])) false ≡ (true , false)
    _ = refl
