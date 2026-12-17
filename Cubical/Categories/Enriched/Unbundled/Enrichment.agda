open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category.Base
open import Cubical.Categories.Monoidal.Base

-- Enrichment, following "Univalent Enriched Categories and the Enriched Rezk Completion" (v.d. Weide 2026)
-- Notation for homset bijection taken from "First steps …" (Birkedal et al 2012)
module Cubical.Categories.Enriched.Unbundled.Enrichment
  {ℓV ℓV' : Level}
  (V : MonoidalCategory ℓV ℓV')
   where

open import Cubical.Categories.Enriched.Unbundled.Base V
-- open import Cubical.Categories.Enriched.Unbundled.BaseChange
open import Cubical.Categories.Enriched.Unbundled.Properties

open import Cubical.Categories.Functor.Base
open import Cubical.Foundations.Isomorphism

open Category
open Functor

record Enrichment {ℓC ℓC' : Level}
  (C : Category ℓC ℓC') : Type ((ℓ-max (ℓ-max ℓV ℓV') (ℓ-suc (ℓ-max ℓC ℓC')))) where
  private
    module C = Category C
    module V = MonoidalCategory V
  field
    enrcatstr : EnrichedCategoryStr (C .ob)
  private
    module this = EnrichedCategoryStr enrcatstr
  field
    ⇄-agree : ∀ {x y} → Iso C.Hom[ x , y ] V.Hom[ V.unit , this.Hom[ x , y ] ]
    ⌜⋆⌝ : ∀ {x y z} (f : C.Hom[ x , y ]) (g : C.Hom[ y , z ]) →
          (Iso.fun (⇄-agree {x} {z}) (f C.⋆ g))
          ≡ (V.η⁻¹⟨ _ ⟩ V.⋆ (Iso.fun ⇄-agree f V.⊗ₕ Iso.fun ⇄-agree g) V.⋆ this.seq x y z)
    ⌜id⌝ : ∀ {x} →
          Iso.fun (⇄-agree {x} {x}) C.id ≡ this.id {x}
  open EnrichedCategoryStr enrcatstr public  

  private
    --validating that enrichment requirement implies `C≅Γ*EC` (iso of cats)
    --it is definitionally identity on objs in order to not talk abt equality
    C→Γ*C' : Functor C (SET-Cat→Cat (Γ* enrcatstr))
    C→Γ*C' .F-ob x = x
    C→Γ*C' .F-hom = ⇄-agree .Iso.fun
    C→Γ*C' .F-id = ⌜id⌝ ∙ sym (V.⋆IdL this.id)
    C→Γ*C' .F-seq f g = ⌜⋆⌝ f g ∙ sym (V.⋆Assoc _ _ _)

    C≅Γ*EC : isFullyFaithful C→Γ*C'
    C≅Γ*EC x y = isoToIsEquiv ⇄-agree

  module _ {x y : C.ob} where
    open Iso (⇄-agree {x = x} {y = y})

    ⌜_⌝ : C.Hom[ x , y ] → V.Hom[ V.unit , this.Hom[ x , y ] ]
    ⌜_⌝ = fun
    ⌞_⌟ : V.Hom[ V.unit , this.Hom[ x , y ] ] → C.Hom[ x , y ]
    ⌞_⌟ = inv
    ⇄-agree→ : ∀ (f : C.Hom[ x , y ]) → ⌞ ⌜ f ⌝ ⌟ ≡ f
    ⇄-agree→ = ret
    ⇄-agree← : ∀ (f : V.Hom[ V.unit , this.Hom[ x , y ] ]) → ⌜ ⌞ f ⌟ ⌝ ≡ f
    ⇄-agree← = sec
