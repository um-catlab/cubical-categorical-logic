open import Cubical.Foundations.Prelude

open import Cubical.Categories.Monoidal.GuardedTermModel
open import Cubical.Categories.Enriched.Unbundled.Enrichment
open import Cubical.Categories.Category

module Cubical.Categories.Enriched.Unbundled.Enrichment.EnrichedLob
  {ℓV ℓV' : Level} (G : GuardedTermModel ℓV ℓV')
  (let open GuardedTermModel G)
  {ℓC ℓC' : Level} {C : Category ℓC ℓC'}
  (C' : Enrichment V C) where

open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Functor

open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Monoidal.Functor
open import Cubical.Categories.Monoidal.NaturalTransformation.Base

open Functor

private
  module V = MonoidalCategory V
  module C = Category C
  module C' = Enrichment C'

module _ {X Y : C.ob} (φ : V.Hom[ ▷F C'.Hom[ X , Y ] , C'.Hom[ X , Y ] ]) where
  löb : C [ X , Y ]
  löb = C'.⌞ fix φ ⌟

  löb-fix : C'.⌜ löb ⌝ ≡ (C'.⌜ löb ⌝ V.⋆ next⟦ C'.Hom[ X , Y ] ⟧) V.⋆ φ
  löb-fix =
    C'.⇄-agree← (fix φ)
    ∙ fix-fix φ
    ∙ cong (λ u → (u V.⋆ next⟦ C'.Hom[ X , Y ] ⟧) V.⋆ φ) (sym (C'.⇄-agree← (fix φ)))

  löb-uniq : (h : C [ X , Y ])
    → C'.⌜ h ⌝ ≡ (C'.⌜ h ⌝ V.⋆ next⟦ C'.Hom[ X , Y ] ⟧) V.⋆ φ
    → h ≡ löb
  löb-uniq h p = sym (C'.⇄-agree→ h) ∙ cong C'.⌞_⌟ (fix-uniq φ C'.⌜ h ⌝ p)
