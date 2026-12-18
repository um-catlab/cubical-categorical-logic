{- Pointwise composition of paths of functors. -}
module Cubical.Categories.Functor.Path where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base

open Functor

private variable
  ℓA ℓA' ℓB ℓB' : Level
  A : Category ℓA ℓA'
  B : Category ℓB ℓB'

-- Compose pointwise so the paths on objects compute by ordinary ∙.
_∙F_ : {F G H : Functor A B} → F ≡ G → G ≡ H → F ≡ H
_∙F_ {B = B} {F} {G} {H} p q = Functor≡
  (λ x → cong (λ K → K ⟅ x ⟆) p ∙ cong (λ K → K ⟅ x ⟆) q)
  (λ {x} {y} f → subst
      (λ r → PathP (λ i → B [ r x i , r y i ]) (F .F-hom f) (H .F-hom f))
      (funExt (λ z → cong-∙ (λ K → K ⟅ z ⟆) p q))
      (λ i → (p ∙ q) i .F-hom f))
