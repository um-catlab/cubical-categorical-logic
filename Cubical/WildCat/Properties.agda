{- Isomorphisms in wild categories and their images under functors. -}
module Cubical.WildCat.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor
open import Cubical.WildCat.Product

open WildCat
open WildCatIso
open WildFunctor
open WildNatIso
open WildNatTrans
open wildIsIso

private
  variable
    ℓC ℓC' ℓD ℓD' ℓE ℓE' : Level

-- A section which itself has a section is an inverse.
module _ {ℓ ℓ'} (C : WildCat ℓ ℓ') {x y : C .ob}
         (f : C [ x , y ]) (g : C [ y , x ]) (h : C [ x , y ]) where
  twoSections : g ⋆⟨ C ⟩ f ≡ C .id → h ⋆⟨ C ⟩ g ≡ C .id →
    f ⋆⟨ C ⟩ g ≡ C .id
  twoSections p q = cong (λ k → k ⋆⟨ C ⟩ g) (sym unique) ∙ q
    where
    unique : h ≡ f
    unique = sym (C .⋆IdR h) ∙ cong (λ k → h ⋆⟨ C ⟩ k) (sym p) ∙
      sym (C .⋆Assoc h g f) ∙ cong (λ k → k ⋆⟨ C ⟩ f) q ∙ C .⋆IdL f

composeIso : {C : WildCat ℓC ℓC'} {x y z : C .ob} →
  WildCatIso C x y → WildCatIso C y z → WildCatIso C x z
composeIso {C = C} f g .mor = f .mor ⋆⟨ C ⟩ g .mor
composeIso {C = C} f g .inv = g .inv ⋆⟨ C ⟩ f .inv
composeIso {C = C} f g .sec =
  C .⋆Assoc _ _ _ ∙
  cong (λ t → g .inv ⋆⟨ C ⟩ t)
    (sym (C .⋆Assoc _ _ _) ∙ cong (λ t → t ⋆⟨ C ⟩ g .mor) (f .sec) ∙
     C .⋆IdL _) ∙ g .sec
composeIso {C = C} f g .ret =
  C .⋆Assoc _ _ _ ∙
  cong (λ t → f .mor ⋆⟨ C ⟩ t)
    (sym (C .⋆Assoc _ _ _) ∙ cong (λ t → t ⋆⟨ C ⟩ f .inv) (g .ret) ∙
     C .⋆IdL _) ∙ f .ret

pairIso : {C : WildCat ℓC ℓC'} {D : WildCat ℓD ℓD'} {E : WildCat ℓE ℓE'}
          (F : WildFunctor (C × D) E)
          {x y : C .ob} {u v : D .ob} →
  WildCatIso C x y → WildCatIso D u v →
  WildCatIso E (F $ (x , u)) (F $ (y , v))
pairIso F f g .mor = F $→ (f .mor , g .mor)
pairIso F f g .inv = F $→ (f .inv , g .inv)
pairIso F f g .sec = sym (F .F-seq (f .inv , g .inv) (f .mor , g .mor)) ∙
  cong (F .F-hom) (λ i → f .sec i , g .sec i) ∙ F .F-id
pairIso F f g .ret = sym (F .F-seq (f .mor , g .mor) (f .inv , g .inv)) ∙
  cong (F .F-hom) (λ i → f .ret i , g .ret i) ∙ F .F-id

component : {C : WildCat ℓC ℓC'} {D : WildCat ℓD ℓD'}
            {F G : WildFunctor C D} →
  WildNatIso C D F G → (x : C .ob) → WildCatIso D (F $ x) (G $ x)
component η x = wildiso (η .trans .N-ob x) (η .isIs x .inv')
  (η .isIs x .sect) (η .isIs x .retr)
