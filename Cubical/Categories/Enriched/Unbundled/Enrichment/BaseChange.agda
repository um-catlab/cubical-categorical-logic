module Cubical.Categories.Enriched.Unbundled.Enrichment.BaseChange where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Monoidal.Base hiding (MonoidalStr)
open import Cubical.Categories.Monoidal.Functor

open import Cubical.Categories.Category hiding (isIso)
open import Cubical.Categories.Functor
open import Cubical.Categories.Monoidal.Enriched
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Monoidal.NaturalTransformation.Base
open import Cubical.Categories.Enriched.Unbundled.Enrichment
open import Cubical.Categories.Enriched.Unbundled.Enrichment.Functor
open import Cubical.Categories.Reasoning.Core
import Cubical.Categories.Monoidal.Reasoning as MonRes
import Cubical.Categories.Enriched.Unbundled.BaseChange as EnrBC

open import Cubical.Foundations.Isomorphism
open Iso

module OnObjs
  {ℓV ℓV' : Level} {V : MonoidalCategory ℓV ℓV'}
  {ℓU ℓU' : Level} {U : MonoidalCategory ℓU ℓU'}
  (Fl : LaxMonoidalFunctor V U)
  (isIsoε̂  : LaxMonoidalFunctor.preservesUnderlyingCategories Fl)
  {ℓC ℓC' : Level} {C : Category ℓC ℓC'}
  (C' : Enrichment V C)
  where
    private module C' = Enrichment C'
    open Enrichment
    open LaxMonoidalFunctor Fl

    BaseChange : Enrichment U C
    BaseChange .enrcatstr = EnrBC.OnObjs.BaseChange Fl C'.enrcatstr
    BaseChange .⇄-agree = compIso (C'.⇄-agree)
      (isIsoToIso (isIsoε̂  C'.Hom[ _ , _ ]))
    BaseChange .⌜⋆⌝ {x} {y} {z} f g = cong ε̂ (C'.⌜⋆⌝ f g) ∙ reshape
      where
        module V = MonoidalCategory V
        module U = MonoidalCategory U
        open NatTrans
        open MonRes U
        𝕗 = C'.⌜ f ⌝
        𝕘 = C'.⌜ g ⌝
        ⨾ = C'.seq x y z
        -- Proof follows UniMath's ChangeOfBase (starting at intros x y z f g ; cbn.)
        -- Proof steps:
        --   • F-seq ×2, pushing F through the V-composite
        --   • `sym (η⁻ε-law V.unit)` — expands `F η⁻¹_V = (η⁻¹_FI · (ε⊗id)) · μ⟨I,I⟩`
        --   • `sym (μ .N-hom (𝕗, 𝕘))` — μ-naturality: `(FA⊗FB) · μ = μ · F(A⊗B)`
        --   • `merge₁ˡ` — `(ε⊗id) · (FA⊗FB) = (ε·FA) ⊗ FB`
        --   • `NatIso.sqLL U.η` — `ε · η⁻¹_FI = η⁻¹_U · (id⊗ε)`
        --   • `merge₂ˡ` — `(id⊗ε) · (ε̂A⊗FB) = ε̂A ⊗ (ε·FB)`
        reshape : ε U.⋆ F-hom (V.η⁻¹⟨ V.unit ⟩ V.⋆ (𝕗 V.⊗ₕ 𝕘) V.⋆ ⨾)
                ≡ U.η⁻¹⟨ U.unit ⟩ U.⋆ (ε̂ 𝕗 U.⊗ₕ ε̂ 𝕘) U.⋆ μ̂ ⨾
        reshape =
            ε U.⋆ F-hom (V.η⁻¹⟨ V.unit ⟩ V.⋆ (𝕗 V.⊗ₕ 𝕘) V.⋆ ⨾)
          -- F-seq twice: push F through `η⁻¹ · (A⊗B) · comp`.
          ≡⟨ cong (ε U.⋆_) (F-seq _ _ ∙ cong (F-hom V.η⁻¹⟨ V.unit ⟩ U.⋆_) (F-seq _ _)) ⟩
            ε U.⋆ (F-hom V.η⁻¹⟨ V.unit ⟩ U.⋆ (F-hom (𝕗 V.⊗ₕ 𝕘) U.⋆ F-hom ⨾))
          -- Expand `F η⁻¹_V` via `sym (η⁻ε-law V.unit)` and reassociate.
          ≡⟨ cong (λ k → ε U.⋆ (k U.⋆ (F-hom (𝕗 V.⊗ₕ 𝕘) U.⋆ F-hom ⨾)))
                  (sym (η⁻ε-law V.unit))
             ∙ cong (ε U.⋆_) (U.⋆Assoc _ _ _) ⟩
            ε U.⋆ ((U.η⁻¹⟨ _ ⟩ U.⋆ (ε U.⊗ₕ U.id)) U.⋆ μ⟨ V.unit , V.unit ⟩
                   U.⋆ (F-hom (𝕗 V.⊗ₕ 𝕘) U.⋆ F-hom ⨾))
          -- μ-naturality applied to `μ⟨I,I⟩ · F(A⊗B)` inside the chain.
          ≡⟨ cong (λ k → ε U.⋆ ((U.η⁻¹⟨ _ ⟩ U.⋆ (ε U.⊗ₕ U.id)) U.⋆ k))
                  (sym (U.⋆Assoc _ _ _)
                   ∙ cong (U._⋆ F-hom ⨾) (sym (μ .N-hom (𝕗 , 𝕘)))
                   ∙ U.⋆Assoc _ _ _) ⟩
            ε U.⋆ ((U.η⁻¹⟨ _ ⟩ U.⋆ (ε U.⊗ₕ U.id))
                   U.⋆ ((F-hom 𝕗 U.⊗ₕ F-hom 𝕘) U.⋆ μ⟨ _ , _ ⟩ U.⋆ F-hom ⨾))
          -- Reassociate and fuse `(ε⊗id) · (FA⊗FB) = (ε·FA) ⊗ FB = ε̂A ⊗ FB` via `merge₁ˡ`.
          ≡⟨ cong (ε U.⋆_)
                  (U.⋆Assoc _ _ _
                   ∙ cong (U.η⁻¹⟨ _ ⟩ U.⋆_) (sym (U.⋆Assoc _ _ _))
                   ∙ cong (λ k → U.η⁻¹⟨ _ ⟩ U.⋆ (k U.⋆ (μ⟨ _ , _ ⟩ U.⋆ F-hom ⨾)))
                          merge₁ˡ) ⟩
            ε U.⋆ (U.η⁻¹⟨ _ ⟩ U.⋆ (ε̂ 𝕗 U.⊗ₕ F-hom 𝕘) U.⋆ μ⟨ _ , _ ⟩ U.⋆ F-hom ⨾)
          -- sqLL η at ε: pull `ε · η⁻¹_FI` into `η⁻¹_U · (id⊗ε)` (reassoc first).
          ≡⟨ sym (U.⋆Assoc _ _ _)
             ∙ cong (U._⋆ ((ε̂ 𝕗 U.⊗ₕ F-hom 𝕘) U.⋆ μ⟨ _ , _ ⟩ U.⋆ F-hom ⨾))
                    (NatIso.sqLL U.η)
             ∙ U.⋆Assoc _ _ _ ⟩
            U.η⁻¹⟨ U.unit ⟩ U.⋆ ((U.id U.⊗ₕ ε) U.⋆ (ε̂ 𝕗 U.⊗ₕ F-hom 𝕘)
                                 U.⋆ μ⟨ _ , _ ⟩ U.⋆ F-hom ⨾)
          -- Fuse `(id⊗ε) · (ε̂A ⊗ FB)` into `ε̂A ⊗ (ε · FB) = ε̂A ⊗ ε̂B` via `merge₂ˡ`.
          ≡⟨ cong (U.η⁻¹⟨ U.unit ⟩ U.⋆_)
                  (sym (U.⋆Assoc _ _ _)
                   ∙ cong (U._⋆ (μ⟨ _ , _ ⟩ U.⋆ F-hom ⨾)) merge₂ˡ) ⟩
            U.η⁻¹⟨ U.unit ⟩ U.⋆ (ε̂ 𝕗 U.⊗ₕ ε̂ 𝕘) U.⋆ μ̂ ⨾
          ∎
    BaseChange .⌜id⌝ = cong ε̂ C'.⌜id⌝

-- Prop 4.3.1 (Cruttwell 2008): a monoidal natural transformation
-- φ : N ⇒ M induces, for each V-enrichment X on C, a W-functor
-- φ*(X) : N*(X) ⇒ M*(X) between the base changes, whose underlying
-- functor is `Id` and whose strength at (x, y) is `φ ⟦ X(x,y) ⟧`.
-- (The second half of Prop 4.3.1 — 2-naturality — is deferred because
-- BaseChange is not yet a 2-functor here, only its action on objects.)

module OnMorphs
  {ℓC ℓC' : Level} {C : Category ℓC ℓC'}
  {ℓV ℓV' : Level} {V : MonoidalCategory ℓV ℓV'}
  (C' : Enrichment V C)
  {ℓU ℓU' : Level} {U : MonoidalCategory ℓU ℓU'}
  {Nl Ml : LaxMonoidalFunctor V U}
  (φ : MonoidalNatTrans V U Nl Ml)
  (isIsoε̂-N : LaxMonoidalFunctor.preservesUnderlyingCategories Nl)
  (isIsoε̂-M : LaxMonoidalFunctor.preservesUnderlyingCategories Ml)
  where
  private
    module φ = MonoidalNatTrans φ
    module U = MonoidalCategory U
    module C' = Enrichment C'
    open Reasoning U.C
    open FunctorEnrichment

    N* : Enrichment U C
    N* = OnObjs.BaseChange Nl isIsoε̂-N C'
    M* : Enrichment U C
    M* = OnObjs.BaseChange Ml isIsoε̂-M C'

  -- Prop 4.3.1: φ*(C') is a U-functor.
  BaseChange : FunctorEnrichment U N* M* Id
  BaseChange .enrfunctorstr = EnrBC.OnMorphs.BaseChange C'.enrcatstr φ
  BaseChange .agree f = sym (glueTriL (φ.φ .NatTrans.N-hom C'.⌜ f ⌝) φ.ε-law)
