open import Cubical.Foundations.Prelude
open import Cubical.Categories.Monoidal.Base

module Cubical.Categories.Enriched.Unbundled.Enrichment.Functor
  {ℓV ℓV' : Level} (V : MonoidalCategory ℓV ℓV') where

import Cubical.Categories.Monoidal.Reasoning as MonRes
open import Cubical.Categories.Enriched.Unbundled.Functor V renaming (eseq to eseq')
open import Cubical.Categories.Enriched.Unbundled.Enrichment V

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base

module _
  {ℓC ℓC' ℓD ℓD' : Level}
  {C : Category ℓC ℓC'}
  {D : Category ℓD ℓD'}
  (EC : Enrichment C)
  (ED : Enrichment D)
  (F : Functor C D) where
    open Functor
    open Category
    private
      module C = Category C
      module EC = Enrichment EC
      module ED = Enrichment ED
      module V = MonoidalCategory V
      module F = Functor F

    FunctorEnrichmentStr : (EnrichedFunctorStr EC.enrcatstr ED.enrcatstr F.F-ob) →
      Type (ℓ-max (ℓ-max ℓV' ℓC) ℓC')
    FunctorEnrichmentStr F' =
      let module F' = EnrichedFunctorStr F' in
       ∀ {x y} → ∀ (f : C.Hom[ x , y ]) →
          ED.⌜ F.F-hom f ⌝ ≡ EC.⌜ f ⌝ V.⋆ F'.F-hom

    record FunctorEnrichment : Type (ℓ-max (ℓ-max ℓC' ℓC) ℓV') where
      field
        enrfunctorstr : EnrichedFunctorStr EC.enrcatstr ED.enrcatstr F.F-ob
        agree : FunctorEnrichmentStr enrfunctorstr
      open EnrichedFunctorStr enrfunctorstr public

module _
  {ℓC ℓC' : Level} {C : Category ℓC ℓC'}
  {ℓD ℓD' : Level} {D : Category ℓD ℓD'}
  {ℓE ℓE' : Level} {E : Category ℓE ℓE'}
  {F : Functor C D} {G : Functor D E}
  (EC : Enrichment C) (ED : Enrichment D)
  (EE : Enrichment E)
  (β : FunctorEnrichment ED EE G)
  (α : FunctorEnrichment EC ED F)
  where
  private
    module V = MonoidalCategory V
    module α = FunctorEnrichment α
    module β = FunctorEnrichment β
    module F = Functor F
    open MonRes V
    open FunctorEnrichment

  eseq : FunctorEnrichment EC EE (G ∘F F)
  eseq .enrfunctorstr = eseq' α.enrfunctorstr β.enrfunctorstr
  eseq .agree f = β.agree (F.F-hom f)
    ∙ cong (V._⋆ β.F-hom) (α.agree f)
    ∙ V.⋆Assoc _ _ _
