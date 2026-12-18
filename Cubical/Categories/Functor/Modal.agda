{-
  Modal fibers of a functor's action on objects and morphisms.
  These can live at different universe levels. A pullback can also
  raise the level of a fiber, so we require elimination into modal
  types at other levels.

  SplitSurjectiveOb F is the pointwise form of hasSection (F .F-ob).
  Keeping the fiber inside the modality lets each input have its own lift.
-}
module Cubical.Categories.Functor.Modal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Surjection
open import Cubical.Modalities.Modality
open import Cubical.Modalities.Family public
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base

open Functor
open Modality
open ModalFamily

module _ {ℓ ℓ' k k'} {A : Category ℓ ℓ'} {B : Category k k'} where
  ◯SurjectiveOb : ModalFamily → Functor A B → Type (ℓ-max ℓ k)
  ◯SurjectiveOb M F = (y : Category.ob B) → ◯ (M .at) (fiber (F .F-ob) y)

  ◯Full : ModalFamily → Functor A B → Type (ℓ-max ℓ (ℓ-max ℓ' k'))
  ◯Full M F = (x y : Category.ob A) (g : B [ F ⟅ x ⟆ , F ⟅ y ⟆ ]) →
    ◯ (M .at) (fiber (F .F-hom {x} {y}) g)

  SplitSurjectiveOb = ◯SurjectiveOb split
  SplitFull = ◯Full split

  private
    module _ (F : Functor A B) where
      split-ob : ◯SurjectiveOb split F ≡ ((y : _) → fiber (F .F-ob) y)
      split-ob = refl

      split-hom : ◯Full split F ≡
        ((x y : _) (g : _) → fiber (F .F-hom {x} {y}) g)
      split-hom = refl

      mere-ob : ◯SurjectiveOb mere F ≡ isSurjection (F .F-ob)
      mere-ob = refl

      mere-hom : ◯Full mere F ≡ isFull F
      mere-hom = refl
