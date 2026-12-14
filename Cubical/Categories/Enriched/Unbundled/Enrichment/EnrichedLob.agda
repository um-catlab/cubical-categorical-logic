open import Cubical.Foundations.Prelude

open import Cubical.Categories.Monoidal.GuardedTermModel
open import Cubical.Categories.Enriched.Unbundled.Enrichment
open import Cubical.Categories.Category

module Cubical.Categories.Enriched.Unbundled.Enrichment.EnrichedLob
  {ℓV ℓV' : Level} (G : GuardedTermModel ℓV ℓV')
  (let open GuardedTermModel G)
  {ℓC ℓC' : Level} {C : Category ℓC ℓC'} 
  (ℰ : Enrichment V C) where

open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Functor

open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Monoidal.Functor
open import Cubical.Categories.Monoidal.NaturalTransformation.Base

open Functor

private
  module V = MonoidalCategory V
  module C = Category C
  module ℰ = Enrichment ℰ

module _ {X Y : C.ob} (φ : V.Hom[ ▷F ℰ.Hom[ X , Y ] , ℰ.Hom[ X , Y ] ]) where
  löb : C [ X , Y ]
  löb = ℰ.⌞ fix φ ⌟

  löb-fix : ℰ.⌜ löb ⌝ ≡ (ℰ.⌜ löb ⌝ V.⋆ next⟦ ℰ.Hom[ X , Y ] ⟧) V.⋆ φ
  löb-fix =
    ℰ.⇄-agree← (fix φ)
    ∙ fix-fix φ
    ∙ cong (λ u → (u V.⋆ next⟦ ℰ.Hom[ X , Y ] ⟧) V.⋆ φ) (sym (ℰ.⇄-agree← (fix φ)))

  löb-uniq : (h : C [ X , Y ])
    → ℰ.⌜ h ⌝ ≡ (ℰ.⌜ h ⌝ V.⋆ next⟦ ℰ.Hom[ X , Y ] ⟧) V.⋆ φ
    → h ≡ löb
  löb-uniq h p = sym (ℰ.⇄-agree→ h) ∙ cong ℰ.⌞_⌟ (fix-uniq φ ℰ.⌜ h ⌝ p)
