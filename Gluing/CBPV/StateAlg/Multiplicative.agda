{-# OPTIONS --prop --lossy-unification #-}
module Gluing.CBPV.StateAlg.Multiplicative where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.More

open import Cubical.Prop

open import Cubical.Data.Unit
open import Cubical.Data.Bool as Bool hiding (elim)
open import Cubical.Data.Sigma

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
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Eq.Conversion.CartesianV
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.StateAlgEnrichment
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.StateAlg.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Codomain.StateAlg
open import Cubical.Categories.Displayed.Instances.Codomain.Sets
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Free.BoolState.Multiplicative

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
  (𝟙 : BaseTy 𝒱)
  where
  open CBPV BaseTy
  open Terms Fun

  private
    L = ℓ-max ℓ ℓ'

  pts : Functorⱽ CBPV (StateAlgCBPV {ℓ = L} .fst)
  pts = points CBPV CBPVState (gen 𝟙)

  ptsPreservesState :
    PreservesStateAlgEnrichment pts CBPVState StateAlgCBPVState
  ptsPreservesState = pointsPreservesState CBPV CBPVState (gen 𝟙)

module BoolStateSyntax where
  data BaseTy : Kind → Type ℓ-zero where
    𝟙 BoolTy : BaseTy 𝒱

  open CBPV BaseTy

  data FUN : ∀ {k1 k2} → ≤Kind k1 k2
    → Ob k1 → Ob k2 → Type ℓ-zero where
    true false : FUN tt (gen 𝟙) (gen BoolTy)

  open Terms FUN public

  tru fls : Tm tt (gen 𝟙) (gen BoolTy)
  tru = gen true
  fls = gen false

  quoteBool : Bool → Tm tt (gen 𝟙) (gen BoolTy)
  quoteBool false = fls
  quoteBool true = tru

  CanonicalForm : ∀ {k} → BaseTy k → hSet ℓ-zero
  CanonicalForm 𝟙 = Unit , isSetUnit
  CanonicalForm BoolTy = Bool , isSetBool

  quoteCanonicalForm : ∀ {k} {X : BaseTy k} → CanonicalForm X .fst
    → Tm {k1 = 𝒱} tt (gen 𝟙) (gen X)
  quoteCanonicalForm {X = 𝟙} _ = idS
  quoteCanonicalForm {X = BoolTy} = quoteBool

  module G = StateAlgGluing BaseTy FUN 𝟙

  module Fundamental = LocalElim
    G.pts
    (StateAlgCodⱽ ℓ-zero)
    StateAlgCBPVState
    G.ptsPreservesState
    (StateAlgCodState ℓ-zero)

  baseObject : ∀ {k} (X : BaseTy k)
    → Categoryᴰ.ob[_] (ChosenReindCategoryᴰ.Cᴰ (StateAlgCod ℓ-zero))
        (k , G.pts .F-obᴰ (gen X))
  baseObject 𝟙 = CanonicalForm 𝟙 , quoteCanonicalForm
  baseObject BoolTy = CanonicalForm BoolTy , quoteCanonicalForm

  fundamentalLemma :
    Section (∫F G.pts) (ChosenReindCategoryᴰ.Cᴰ (StateAlgCod ℓ-zero))
  fundamentalLemma =
    Fundamental.localElim baseObject λ where
      true → (ı tt , λ _ → true) , ΣPathP (refl , funExt λ _ → sym (IdLS tru))
      false → (ı tt , λ _ → false) , ΣPathP (refl , funExt λ _ → sym (IdLS fls))

  LRCarrier : ∀ {k} (Γ : Ob k) → Type ℓ-zero
  LRCarrier {k = 𝒱} Γ = ⟨ Fundamental.local-obᴰ baseObject Γ .fst ⟩
  LRCarrier {k = 𝒞} Γ = ⟨ Fundamental.local-obᴰ baseObject Γ .fst .fst ⟩

  LRTerm : ∀ {k} {Γ : Ob k} → LRCarrier Γ → Tm tt (gen 𝟙) Γ
  LRTerm {k = 𝒱} {Γ} = Fundamental.local-obᴰ baseObject Γ .snd
  LRTerm {k = 𝒞} {Γ} = Fundamental.local-obᴰ baseObject Γ .snd .fst

  canonical : ∀ {k} {Γ : Ob k} (M : Tm tt (gen 𝟙) Γ) → fiber (LRTerm {Γ = Γ}) M
  canonical {k = 𝒱} M =
    run .fst .snd tt , (λ i → run .snd i .snd tt) ∙ IdLS M
    where run = fundamentalLemma .F-homᴰ (_ , M)
  canonical {k = 𝒞} M =
    run .fst .snd tt , (λ i → run .snd i .snd tt) ∙ IdLS M
    where run = fundamentalLemma .F-homᴰ (_ , M)

  private
    [ret]' : Tm tt (gen BoolTy) ([F] (gen BoolTy))
    [ret]' = CartesianLiftNotation.πⱽ (CBPV ^opᴰ)
      (MultCBPV .snd .snd (gen BoolTy))

    [ret]'≡ret : [ret]' ≡ [ret]
    [ret]'≡ret = cong snd
      (CBPV^op.reind-filler⁻ _
      ∙ CBPV^op.≡in {pth = refl} (IdRS [ret]))

  interpretFreeStateBool :
    ⟨ FreeStateAlgebra (Bool , isSetBool) .fst ⟩
    → Tm tt (gen 𝟙) ([F] (gen BoolTy))
  interpretFreeStateBool = recFSA-f Bool
    (StateAlgEff (gen 𝟙) ([F] (gen BoolTy)))
    (λ b → seqS (quoteBool b) [ret])

  closed-FBool-surjective : ∀ M →
    fiber interpretFreeStateBool M
  closed-FBool-surjective M =
    canonical M .fst ,
    cong (λ r → recFSA-f Bool (StateAlgEff (gen 𝟙) ([F] (gen BoolTy)))
      (λ b → seqS (quoteBool b) r) (canonical M .fst)) (sym [ret]'≡ret)
    ∙ canonical M .snd


  unquote-FBool : Tm _ (gen 𝟙) ([F] (gen BoolTy)) → ⟨ FreeStateAlgebra (Bool , isSetBool) .fst ⟩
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
