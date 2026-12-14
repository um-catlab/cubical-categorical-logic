open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Categories.Monoidal.Base

module Cubical.Categories.Enriched.Unbundled.Functor {ℓV ℓV' : Level} (V : MonoidalCategory ℓV ℓV') where

open import Cubical.Categories.Enriched.Unbundled.Base V

private
  module V = MonoidalCategory V

module _ {ℓob ℓob' : Level} {ob : Type ℓob} {ob' : Type ℓob'}
  (C' : EnrichedCategoryStr ob)
  (D' : EnrichedCategoryStr ob')
  (F-ob : ob → ob') where

  record EnrichedFunctorStr : Type (ℓ-max ℓob ℓV')
      where
    private module C' = EnrichedCategoryStr C'
    private module D' = EnrichedCategoryStr D'
    field
      F-hom : {X Y : ob} → V.Hom[ C'.Hom[ X , Y ] , D'.Hom[ F-ob X , F-ob Y ] ]
      F-id : {X : ob} → (C'.id {X} V.⋆ F-hom {X} {X}) ≡ D'.id {F-ob X}
      F-seq : {X Y Z : ob} →
        (F-hom {X} {Y} V.⊗ₕ F-hom {Y} {Z}) V.⋆ D'.seq (F-ob X) (F-ob Y) (F-ob Z)
        ≡
        C'.seq X Y Z V.⋆ F-hom {X} {Z}

open import Cubical.Categories.Functor using (Functor)
open Functor

module _ {ℓob ℓob' ℓob'' : Level}
         {ob : Type ℓob} {ob' : Type ℓob'} {ob'' : Type ℓob''}
         {C' : EnrichedCategoryStr ob}
         {D' : EnrichedCategoryStr ob'}
         {E' : EnrichedCategoryStr ob''}
         {F-ob : ob → ob'} {G-ob : ob' → ob''}
         (F : EnrichedFunctorStr C' D' F-ob)
         (G : EnrichedFunctorStr D' E' G-ob) where
  private
    module F = EnrichedFunctorStr F
    module G = EnrichedFunctorStr G
  open EnrichedFunctorStr

  eseq : EnrichedFunctorStr C' E' (G-ob ∘ F-ob)
  eseq .F-hom = F.F-hom V.⋆ G.F-hom
  eseq .F-id =
    (sym (V.⋆Assoc _ _ _) ∙ cong (V._⋆ G.F-hom) F.F-id) ∙ G.F-id
  eseq .F-seq =
    ((((cong₂ V._⋆_ (V.─⊗─ .F-seq _ _) refl ∙ V.⋆Assoc _ _ _)
    ∙ cong ((F.F-hom V.⊗ₕ F.F-hom) V.⋆_ ) G.F-seq)
    ∙ sym (V.⋆Assoc _ _ _))
    ∙ cong (V._⋆ G.F-hom) F.F-seq)
    ∙ V.⋆Assoc _ _ _
