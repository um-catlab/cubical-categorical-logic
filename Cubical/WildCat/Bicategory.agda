{-
  A wild bicategory has wild hom-categories. The unitors and associator
  are wild natural isomorphisms, with triangle and pentagon paths.
  No truncation or higher coherence of these paths is assumed.
  Composition is in diagrammatic order, with α : (fg)h → f(gh).
-}
module Cubical.WildCat.Bicategory where

open import Cubical.Foundations.Prelude
open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor
open import Cubical.WildCat.Product

open WildCat
open WildFunctor
open WildNatIso
open WildNatTrans

private
  module Triple {ℓ₀ ℓ₁ ℓ₂} {Obj : Type ℓ₀}
    (hom : Obj → Obj → WildCat ℓ₁ ℓ₂)
    (comp₁ : (a b c : Obj) → WildFunctor (hom a b × hom b c) (hom a c))
    (a b c d : Obj) where
   -- The two functors on composable triples have different intermediate
   -- hom-categories even when the three input categories share levels.
   source : WildCat ℓ₁ ℓ₂
   source = hom a b × (hom b c × hom c d)

   first : WildFunctor source (hom a d)
   first .F-ob (f , g , h) = comp₁ a c d $ (comp₁ a b c $ (f , g) , h)
   first .F-hom (f , g , h) = comp₁ a c d $→ (comp₁ a b c $→ (f , g) , h)
   first .F-id = cong (comp₁ a c d .F-hom)
     (λ i → comp₁ a b c .F-id i , hom c d .id) ∙ comp₁ a c d .F-id
   first .F-seq (f , g , h) (u , v , w) = cong (comp₁ a c d .F-hom)
     (λ i → comp₁ a b c .F-seq (f , g) (u , v) i , h ⋆⟨ hom c d ⟩ w)
     ∙ comp₁ a c d .F-seq _ _

   last : WildFunctor source (hom a d)
   last .F-ob (f , g , h) = comp₁ a b d $ (f , comp₁ b c d $ (g , h))
   last .F-hom (f , g , h) = comp₁ a b d $→ (f , comp₁ b c d $→ (g , h))
   last .F-id = cong (comp₁ a b d .F-hom)
     (λ i → hom a b .id , comp₁ b c d .F-id i) ∙ comp₁ a b d .F-id
   last .F-seq (f , g , h) (u , v , w) = cong (comp₁ a b d .F-hom)
     (λ i → f ⋆⟨ hom a b ⟩ u , comp₁ b c d .F-seq (g , h) (v , w) i)
     ∙ comp₁ a b d .F-seq _ _

record WildBicategory (ℓ₀ ℓ₁ ℓ₂ : Level) :
  Type (ℓ-suc (ℓ-max ℓ₀ (ℓ-max ℓ₁ ℓ₂))) where
  no-eta-equality
  field
    Obj : Type ℓ₀
    hom : Obj → Obj → WildCat ℓ₁ ℓ₂
    unit : (a : Obj) → hom a a .ob
    comp₁ : (a b c : Obj) →
      WildFunctor (hom a b × hom b c) (hom a c)

    unitorL : (a b : Obj) → WildNatIso (hom a b) (hom a b)
      (restrFunctorₗ (comp₁ a a b) (unit a)) (idWildFunctor (hom a b))
    unitorR : (a b : Obj) → WildNatIso (hom a b) (hom a b)
      (restrFunctorᵣ (comp₁ a b b) (unit b)) (idWildFunctor (hom a b))
    associator : (a b c d : Obj) →
      WildNatIso (Triple.source hom comp₁ a b c d) (hom a d)
        (Triple.first hom comp₁ a b c d)
        (Triple.last hom comp₁ a b c d)

  α : (a b c d : Obj) (f : hom a b .ob) (g : hom b c .ob) (h : hom c d .ob) →
    hom a d [ comp₁ a c d $ (comp₁ a b c $ (f , g) , h) ,
              comp₁ a b d $ (f , comp₁ b c d $ (g , h)) ]
  α a b c d f g h = associator a b c d .trans .N-ob (f , g , h)

  field
    triangle : (a b c : Obj) (f : hom a b .ob) (g : hom b c .ob) →
      comp₁ a b c $→ (unitorR a b .trans .N-ob f , hom b c .id) ≡
      α a b b c f (unit b) g ⋆⟨ hom a c ⟩
      (comp₁ a b c $→ (hom a b .id , unitorL b c .trans .N-ob g))

    pentagon : (a b c d e : Obj) (f : hom a b .ob) (g : hom b c .ob)
               (h : hom c d .ob) (k : hom d e .ob) →
      α a c d e (comp₁ a b c $ (f , g)) h k ⋆⟨ hom a e ⟩
        α a b c e f g (comp₁ c d e $ (h , k)) ≡
      (comp₁ a d e $→ (α a b c d f g h , hom d e .id)) ⋆⟨ hom a e ⟩
        (α a b d e f (comp₁ b c d $ (g , h)) k ⋆⟨ hom a e ⟩
          (comp₁ a b e $→ (hom a b .id , α b c d e g h k)))
