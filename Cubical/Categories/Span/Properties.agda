{-
  Unit and associativity laws for composition of spans of functors.
  The apexes may live in different universes. We give inverse functors
  with paths for both composites and both leg triangles.
  Cubical.Categories.Span.Coherence proves the triangle and pentagon.
-}
module Cubical.Categories.Span.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Limits.Pullback.Path
open import Cubical.Categories.Span

private
  variable
    ℓA ℓA' ℓB ℓB' ℓC ℓC' ℓD ℓD' ℓS ℓS' ℓT ℓT' ℓU ℓU' : Level
    A : Category ℓA ℓA'
    B : Category ℓB ℓB'
    C : Category ℓC ℓC'
    D : Category ℓD ℓD'

open Span
open Functor

-- The inverse triangles follow by precomposing with backward and using
-- section to cancel forward ∘F backward.
record SpanIso {A : Category ℓA ℓA'} {B : Category ℓB ℓB'}
               (S : Span A B ℓS ℓS') (T : Span A B ℓT ℓT') :
  Type (ℓ-max (ℓ-max (ℓ-max ℓA ℓA') (ℓ-max ℓB ℓB'))
              (ℓ-max (ℓ-max ℓS ℓS') (ℓ-max ℓT ℓT'))) where
  constructor spanIso
  field
    forward : Functor (S .apex) (T .apex)
    backward : Functor (T .apex) (S .apex)
    retract : backward ∘F forward ≡ 𝟙⟨ S .apex ⟩
    section : forward ∘F backward ≡ 𝟙⟨ T .apex ⟩
    triangle₁ : T .left ∘F forward ≡ S .left
    triangle₂ : T .right ∘F forward ≡ S .right

module _ {A : Category ℓA ℓA'} {B : Category ℓB ℓB'}
         (S : Span A B ℓS ℓS') where
  composeSpan-idL : SpanIso (composeSpan (idSpan A) S) S
  composeSpan-idL = spanIso P.π₂ insert
    (Functor≡ (λ { ((a , x) , p) i → (p (~ i) , x) , λ j → p (~ i ∨ j) })
              (λ { ((f , g) , q) i → (q (~ i) , g) , λ j → q (~ i ∨ j) }))
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (sym P.commutes)
    (Functor≡ (λ _ → refl) (λ _ → refl))
    where
    module P = PathPullback 𝟙⟨ A ⟩ (S .left)
    insert = P.Universal.pair (S .apex)
      (S .left , 𝟙⟨ S .apex ⟩ , Functor≡ (λ _ → refl) (λ _ → refl))

  composeSpan-idR : SpanIso (composeSpan S (idSpan B)) S
  composeSpan-idR = spanIso P.π₁ insert
    (Functor≡ (λ { ((x , b) , p) i → (x , p i) , λ j → p (i ∧ j) })
              (λ { ((g , f) , q) i → (g , q i) , λ j → q (i ∧ j) }))
    (Functor≡ (λ _ → refl) (λ _ → refl))
    (Functor≡ (λ _ → refl) (λ _ → refl))
    P.commutes
    where
    module P = PathPullback (S .right) 𝟙⟨ B ⟩
    insert = P.Universal.pair (S .apex)
      (𝟙⟨ S .apex ⟩ , S .right , Functor≡ (λ _ → refl) (λ _ → refl))

-- Rebracket the three objects and morphisms, retaining both matching paths.
composeSpan-assoc : (S : Span A B ℓS ℓS') (T : Span B C ℓT ℓT')
                    (U : Span C D ℓU ℓU') →
  SpanIso (composeSpan (composeSpan S T) U) (composeSpan S (composeSpan T U))
composeSpan-assoc S T U = spanIso forward backward
  (Functor≡ (λ _ → refl) (λ _ → refl))
  (Functor≡ (λ _ → refl) (λ _ → refl))
  (Functor≡ (λ _ → refl) (λ _ → refl))
  (Functor≡ (λ _ → refl) (λ _ → refl))
  where
  module ST = PathPullback (S .right) (T .left)
  module TU = PathPullback (T .right) (U .left)
  module L = PathPullback (composeSpan S T .right) (U .left)
  module R = PathPullback (S .right) (composeSpan T U .left)

  forward : Functor L.apex R.apex
  forward = R.Universal.pair L.apex
    ( ST.π₁ ∘F L.π₁
    , TU.Universal.pair L.apex (ST.π₂ ∘F L.π₁ , L.π₂ ,
        Functor≡ snd (λ f → f .snd))
    , Functor≡ (λ x → x .fst .fst .snd) (λ f → f .fst .fst .snd))

  backward : Functor R.apex L.apex
  backward = L.Universal.pair R.apex
    ( ST.Universal.pair R.apex (R.π₁ , TU.π₁ ∘F R.π₂ ,
        Functor≡ snd (λ f → f .snd))
    , TU.π₂ ∘F R.π₂
    , Functor≡ (λ x → x .fst .snd .snd) (λ f → f .fst .snd .snd))

-- Converse reverses the order of composition. The comparison exchanges
-- the pullback factors and reverses the chosen matching path.
converse-composeSpan : (S : Span A B ℓS ℓS') (T : Span B C ℓT ℓT') →
  SpanIso (converseSpan (composeSpan S T))
          (composeSpan (converseSpan T) (converseSpan S))
converse-composeSpan S T = spanIso P.swap P.unswap
  P.swap-involutive
  Q.swap-involutive
  (Functor≡ (λ _ → refl) (λ _ → refl))
  (Functor≡ (λ _ → refl) (λ _ → refl))
  where
  module P = PathPullback (S .right) (T .left)
  module Q = PathPullback (T .left) (S .right)
