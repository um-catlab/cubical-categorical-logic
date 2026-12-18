{-
  Spans of functors compose by a path pullback over the common endpoint.
  Each outer leg is a projection followed by the corresponding original
  leg. The projection inherits its properties by base change.
  See Cubical.Categories.Span.Properties for the unit and associativity laws.

  SplitSurjectiveOb and SplitFull give actual preimages for constructions
  that compute with a lift. Surjectivity and fullness alone only give
  propositional truncations. No choice principle connects them here.

  The two legs of a span together give a functor from its apex to A ×C B.
-}
module Cubical.Categories.Span where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Functor.Modal public
open ModalFamily
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Limits.Pullback.Path

private
  variable
    ℓA ℓA' ℓB ℓB' ℓC ℓC' ℓS ℓS' ℓT ℓT' : Level
    A : Category ℓA ℓA'
    B : Category ℓB ℓB'
    C : Category ℓC ℓC'

record Span (A : Category ℓA ℓA') (B : Category ℓB ℓB')
            (ℓS ℓS' : Level) :
  Type (ℓ-max (ℓ-max (ℓ-max ℓA ℓA') (ℓ-max ℓB ℓB'))
              (ℓ-suc (ℓ-max ℓS ℓS'))) where
  constructor span
  field
    apex : Category ℓS ℓS'
    left : Functor apex A
    right : Functor apex B

open Span
open Functor

idSpan : (A : Category ℓA ℓA') → Span A A ℓA ℓA'
idSpan A = span A 𝟙⟨ A ⟩ 𝟙⟨ A ⟩

converseSpan : Span A B ℓS ℓS' → Span B A ℓS ℓS'
converseSpan S = span (S .apex) (S .right) (S .left)

composeSpan : {B : Category ℓB ℓB'} →
  Span A B ℓS ℓS' → Span B C ℓT ℓT' →
  Span A C (ℓ-max (ℓ-max ℓS ℓT) ℓB) (ℓ-max (ℓ-max ℓS' ℓT') ℓB')
composeSpan S T = span P.apex (S .left ∘F P.π₁) (T .right ∘F P.π₂)
  where module P = PathPullback (S .right) (T .left)

module LeftLeg (D : ModalFamily)
               (S : Span A B ℓS ℓS') (T : Span B C ℓT ℓT') where
  module P = PathPullback (S .right) (T .left)
  private
    ST = composeSpan S T

  covers₁ : ◯SurjectiveOb D (S .left) → ◯SurjectiveOb D (T .left) →
    ◯SurjectiveOb D (ST .left)
  covers₁ u v a =
    bind D (u a) λ { (x , p) →
      fmap D (λ w → P.fiber₁ x w .fst , p) (v (S .right .F-ob x)) }

  lifts₁ : ◯Full D (S .left) → ◯Full D (T .left) → ◯Full D (ST .left)
  lifts₁ u v x y h =
    bind D (u (P.π₁ ⟅ x ⟆) (P.π₁ ⟅ y ⟆) h) λ { (f , p) →
      fmap D (λ w → P.Hom.lift₁ x y f w .fst , p)
        (v _ _ (P.Hom.across₁ x y f)) }

-- The right leg is the left leg of the reversed composite after swap.
-- This also transports the chosen preimages in covers and lifts.
module SpanComposition (D : ModalFamily)
                       (S : Span A B ℓS ℓS') (T : Span B C ℓT ℓT') where
  module P = PathPullback (S .right) (T .left)
  private
    ST = composeSpan S T
    module Rev = LeftLeg D (converseSpan T) (converseSpan S)
    module Back = P.BySwap (composeSpan (converseSpan T) (converseSpan S) .left)
  open LeftLeg D S T public hiding (module P)

  covers₂ : ◯SurjectiveOb D (S .right) → ◯SurjectiveOb D (T .right) →
    ◯SurjectiveOb D (ST .right)
  covers₂ u v c = fmap D (Back.onOb c) (Rev.covers₁ v u c)

  lifts₂ : ◯Full D (S .right) → ◯Full D (T .right) →
    ◯Full D (ST .right)
  lifts₂ u v x y h = fmap D (Back.onHom x y h) (Rev.lifts₁ v u _ _ h)
