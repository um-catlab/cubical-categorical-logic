module Gluing.Canonicity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.Terminal.More

open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Limits.Cartesian.More public

open Category
open Section

private
  variable ℓC ℓC' : Level

module _
  {C : Category ℓC ℓC'}
  (base : C .ob)
  (S : Section (C [ base ,-]) (Codomain (SET ℓC')))
  (seed : fiber (S .F-obᴰ base .snd) (C .id))
  where

  canonicalize : ∀ {o} (e : C [ base , o ]) → fiber (S .F-obᴰ o .snd) e
  canonicalize e .fst = S .F-homᴰ e .fst (seed .fst)
  canonicalize e .snd =
    funExt⁻ (S .F-homᴰ e .snd) (seed .fst)
    ∙∙ cong (λ f → f ⋆⟨ C ⟩ e) (seed .snd)
    ∙∙ C .⋆IdL e

module _
  {C : Category ℓC ℓC'}
  (term : Terminal' C)
  where
  open TerminalNotation term

  ⊤→⊤IsId : ∀ (e : C [ 𝟙 , 𝟙 ]) → e ≡ C .id
  ⊤→⊤IsId _ = 𝟙extensionality
