{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.GenElt.Presheaves where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.CCC
open import Cubical.Categories.Presheaf.LocallyCartesianClosed
  using (Pullbacks𝓟; SliceExponentials𝓟)
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Instances.GenElt.Base public
  using (GENELT; GENELT≡; GENELTReind)
open import Cubical.Categories.Displayed.Instances.GenElt.Cartesian

private
  variable
    ℓC ℓC' : Level

PSHGenEltCCCⱽ : {C : Category ℓC ℓC'} (ℓ : Level)
  → CartesianClosedCategoryⱽ (𝓟-CC C ℓ) _ _
PSHGenEltCCCⱽ {C = C} ℓ = CartesianClosedCategoryⱽGENELT (𝓟-CC C ℓ)
  (Pullbacks𝓟 C _) (SliceExponentials𝓟 C ℓ)

PSHGenEltCCⱽ : {C : Category ℓC ℓC'} (ℓ : Level)
  → CartesianCategoryⱽ (PresheafCategory C ℓ) _ _
PSHGenEltCCⱽ {C = C} ℓ = CartesianCategoryⱽGENELT (Pullbacks𝓟 C ℓ)
