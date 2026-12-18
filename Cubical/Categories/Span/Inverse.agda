{-
  An inverse on apexes gives an inverse of span maps, including the
  commuting paths. Construct a section twice to avoid assuming that
  the two apex inverse laws satisfy an additional triangle identity.
-}
module Cubical.Categories.Span.Inverse where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Path
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Properties
open import Cubical.Categories.Span.Map
import Cubical.WildCat.Base as W

private
  variable
    ℓA ℓA' ℓB ℓB' ℓS ℓS' ℓT ℓT' : Level
    A : Category ℓA ℓA'
    B : Category ℓB ℓB'

open Span
open SpanMap
open Functor
open SpanIso

private
  cancel : ∀ {ℓ} {X : Type ℓ} {x y z : X} (p : x ≡ y) (q : x ≡ z) →
    Square (p ∙ sym p ∙ q) refl q refl
  cancel p q = subst (λ r → Square r refl q refl)
    (sym (compPathl-cancel p q))
    (λ i j → q (i ∨ j))

  module BackLeg {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'}
                 (f : SpanMap S T) (G : Functor (T .apex) (S .apex))
                 (s : f .map ∘F G ≡ 𝟙⟨ T .apex ⟩) where
    triangle : S .left ∘F G ≡ T .left
    triangle = Functor≡ {G = T .left ∘F (f .map ∘F G)}
      (λ x i → f .leg₁ (~ i) ⟅ G ⟅ x ⟆ ⟆)
      (λ h i → f .leg₁ (~ i) .F-hom (G .F-hom h)) ∙F
      Functor≡ (λ x i → T .left ⟅ s i ⟅ x ⟆ ⟆)
               (λ h i → T .left .F-hom (s i .F-hom h))

  module Section {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'}
                 (f : SpanMap S T) (G : Functor (T .apex) (S .apex))
                 (s : f .map ∘F G ≡ 𝟙⟨ T .apex ⟩) where
    back : SpanMap T S
    back = spanMap G (BackLeg.triangle f G s)
                     (BackLeg.triangle (converseMap f) G s)

    law : back ⋆S f ≡ idSpanMap T
    law = spanMapPath _ _ s
      (λ x → cancel (λ i → f .leg₁ i ⟅ G ⟅ x ⟆ ⟆)
                    (λ i → T .left ⟅ s i ⟅ x ⟆ ⟆))
      (λ x → cancel (λ i → f .leg₂ i ⟅ G ⟅ x ⟆ ⟆)
                    (λ i → T .right ⟅ s i ⟅ x ⟆ ⟆))

module Inverse {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'}
               (e : SpanIso S T) where
  open Section (isoMap e) (e .backward) (e .section) public
    renaming (back to inverse; law to sec)

  module Other = Section inverse (e .forward) (e .retract)

  ret : isoMap e ⋆S inverse ≡ idSpanMap S
  ret = cong (_⋆S inverse) (sym unique) ∙ Other.law
    where
    unique : Other.back ≡ isoMap e
    unique = sym (⋆S-idR Other.back) ∙ cong (Other.back ⋆S_) (sym sec) ∙
      sym (⋆S-assoc Other.back inverse (isoMap e)) ∙
      cong (_⋆S isoMap e) Other.law ∙ ⋆S-idL (isoMap e)

spanMapIso : {S T : Span A B ℓS ℓS'} → SpanIso S T →
  W.WildCatIso (SpanCat A B ℓS ℓS') S T
spanMapIso e = W.wildiso (isoMap e) (Inverse.inverse e)
  (Inverse.sec e) (Inverse.ret e)
