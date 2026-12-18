{-
  Unique gives at most one marked representative over each state.
  A choice also supplies one. An action on marks then amounts to a
  path in each fiber of the target left leg, including the path of
  meanings. No truncation of the object types is required.
-}
module Cubical.Categories.Span.Marked.Equivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Marked

open Span
open SpanMap
open Functor
open Marked

module _ {ℓ ℓ'} {A B : Category ℓ ℓ'} where
  record Choice (X : Marked A B) : Type ℓ where
    constructor choice
    field
      rep : SplitSurjectiveOb (X .base .left)
      pick : ∀ a → X .Mark (rep a .fst)
      unique : Unique X

  open Choice

  module Evaluation {X : Marked A B} (s : Choice X)
    (D : Category.ob (X .base .apex) → Type ℓ) where
    L = X .base .left
    Values = (a : Category.ob A) → D (s .rep a .fst)
    Maps = (x : Category.ob (X .base .apex)) → X .Mark x → D x

    at : Maps → Values
    at k a = k _ (s .pick a)

    route = λ (x : Category.ob (X .base .apex)) (u : X .Mark x)
      (a : Category.ob A) (p : L ⟅ x ⟆ ≡ a) →
      s .unique a (s .rep a .fst , s .pick a , s .rep a .snd)
        (x , u , p)

    along : Values → ∀ x → X .Mark x → singl (L ⟅ x ⟆) → D x
    along z x u (a , p) =
      transport (λ i → D (route x u a p i .fst)) (z a)

    extend : Values → Maps
    extend z x u = along z x u (_ , refl)

    extend-at : ∀ k → extend (at k) ≡ k
    extend-at k = funExt λ x → funExt λ u →
      let r = route x u _ refl
      in fromPathP {A = λ i → D (r i .fst)} (λ i → k _ (r i .snd .fst))

    at-extend : ∀ z → at (extend z) ≡ z
    at-extend z = funExt λ a →
      let x = s .rep a .fst
          u = s .pick a
          h = s .rep a .snd
          loop = isProp→isSet (s .unique a) _ _ (route x u a h) refl
      in cong (along z x u) (isPropSingl (_ , refl) (a , h)) ∙
         (λ i → transport (λ j → D (loop i j .fst)) (z a)) ∙
         transportRefl (z a)

  module _ {X Y : Marked A B} (s : Choice X) (t : Choice Y) where
    module _ (m : SpanMap (X .base) (Y .base)) where
      private
        open Evaluation s (λ x → Y .Mark (m .map ⟅ x ⟆))
        image = λ (a : Category.ob A) → m .map ⟅ s .rep a .fst ⟆
        law = λ (a : Category.ob A) →
          (λ i → m .leg₁ i ⟅ s .rep a .fst ⟆) ∙ s .rep a .snd

      PreservesChoice : Type ℓ
      PreservesChoice = (a : Category.ob A) →
        (image a , law a) ≡ t .rep a

      private
        end : (a : Category.ob A) → Σ[ y ∈ Category.ob (Y .base .apex) ]
          Y .Mark y × (Y .base .left ⟅ y ⟆ ≡ a)
        end = λ (a : Category.ob A) →
          t .rep a .fst , t .pick a , t .rep a .snd
        path = λ (k : Maps) (a : Category.ob A) →
          t .unique a (image a , at k a , law a) (end a)

        read : Maps → PreservesChoice
        read k a i = path k a i .fst , path k a i .snd .snd

        value : PreservesChoice → Values
        value p a = transport (λ i → Y .Mark (p a (~ i) .fst)) (t .pick a)

        write : PreservesChoice → Maps
        write p = extend (value p)

        write-read : ∀ k → write (read k) ≡ k
        write-read k = cong extend (funExt λ a →
          fromPathP {A = λ i → Y .Mark (path k a (~ i) .fst)}
            (λ i → path k a (~ i) .snd .fst)) ∙ extend-at k

        read-write : ∀ p → read (write p) ≡ p
        read-write p i a j = sq .fst , sq .snd .snd
          where
          sq = isProp→SquareP (λ _ _ → t .unique a)
            (λ r → image a , at-extend (value p) r a , law a)
            (λ _ → end a)
            (path (write p) a)
            (λ r → p a r .fst ,
              transport-filler (λ v → Y .Mark (p a (~ v) .fst))
                (t .pick a) (~ r) , p a r .snd) i j

      actions : Action X Y m ≃ PreservesChoice
      actions = isoToEquiv (iso read write read-write write-read)

    comparisons : Hom X Y ≃
      (Σ[ m ∈ SpanMap (X .base) (Y .base) ] PreservesChoice m)
    comparisons = Σ-cong-equiv-snd actions
