module Gluing.Canonicity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv using (fiber)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.Terminal.More

open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Limits.Cartesian.More public
open import Cubical.Categories.Limits.Cartesian.Base

open Category
open Section

private
  variable ℓC ℓC' ℓD ℓD' : Level

module _
  (C : CartesianCategory ℓC ℓC') (D : CartesianCategory ℓD ℓD')
  (F : CartesianFunctor C (D .CartesianCategory.C))
  where
  private
    module C = CartesianCategory C
  Points : CartesianFunctor C (SET ℓD')
  Points = compCF {C = C} {D = D} (CorepCartesian D (F .fst ⟅ C.𝟙 ⟆)) F

module _
  {C : Category ℓC ℓC'} {G : Functor C (SET ℓD')}
  (S : Section G (GENELT (SET ℓD')))
  {base : C .ob} {g : ⟨ G ⟅ base ⟆ ⟩}
  (seed : fiber (S .F-obᴰ base .snd) g)
  where
  sectionPoint : ∀ {o} (e : C [ base , o ])
    → fiber (S .F-obᴰ o .snd) ((G ⟪ e ⟫) g)
  sectionPoint e .fst = S .F-homᴰ e .fst (seed .fst)
  sectionPoint e .snd =
    funExt⁻ (S .F-homᴰ e .snd) (seed .fst) ∙ cong (G ⟪ e ⟫) (seed .snd)

module _
  {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (F : Functor C D)
  (base : C .ob)
  (S : Section ((D [ F ⟅ base ⟆ ,-]) ∘F F) (GENELT (SET ℓD')))
  (seed : fiber (S .F-obᴰ base .snd) (D .id))
  where
  canonicalizeAlong : ∀ {o} (e : C [ base , o ])
    → fiber (S .F-obᴰ o .snd) (F ⟪ e ⟫)
  canonicalizeAlong e .fst = sectionPoint S seed e .fst
  canonicalizeAlong e .snd = sectionPoint S seed e .snd ∙ D .⋆IdL (F ⟪ e ⟫)

module _
  {C : Category ℓC ℓC'}
  (base : C .ob)
  (S : Section (C [ base ,-]) (GENELT (SET ℓC')))
  (seed : fiber (S .F-obᴰ base .snd) (C .id))
  where
  canonicalize : ∀ {o} (e : C [ base , o ]) → fiber (S .F-obᴰ o .snd) e
  canonicalize e .fst = sectionPoint S seed e .fst
  canonicalize e .snd = sectionPoint S seed e .snd ∙ C .⋆IdL e

module _
  {C : Category ℓC ℓC'}
  (term : Terminal' C)
  where
  open TerminalNotation term

  ⊤→⊤IsId : ∀ (e : C [ 𝟙 , 𝟙 ]) → e ≡ C .id
  ⊤→⊤IsId _ = 𝟙extensionality
