{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Functor.ChosenReind where

open import Cubical.Foundations.Prelude

open import Cubical.Foundations.Equiv.Dependent.More
open import Cubical.Foundations.Equiv.Dependent.ReindOver
open import Cubical.Foundations.Isomorphism

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Functors
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Functor.Base

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' ℓD ℓD' ℓDᴰ ℓDᴰ' : Level

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') (Dᴰ : ChosenReindCategoryᴰ D ℓDᴰ ℓDᴰ')
  where
  open ChosenReind
  open ChosenReindCategoryᴰ using (chosenReind)
  open NatTrans
  private
    module Dᴰ = ChosenReindNotation Dᴰ

  FUNCTORᴰReind : ChosenReindCategoryᴰ (FUNCTOR C D) _ _
  FUNCTORᴰReind .ChosenReindCategoryᴰ.Cᴰ = FUNCTORᴰ Cᴰ Dᴰ.Cᴰ
  FUNCTORᴰReind .chosenReind .homReind =
    IsoReindOver (λ α → invIso (NatTransIsoᴰΣ Cᴰ Dᴰ.Cᴰ))
      (ΣReindOver
        (ImplicitΠReindOver λ c → ΠReindOver λ cᴰ →
          Dᴰ.homReindOver (λ α → α .N-ob c))
        substReindOver)
