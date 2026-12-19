module Cubical.Categories.Adjoint.Identity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Adjoint

private
  variable
    ℓC ℓC' : Level

open NaturalBijection
open _⊣_

module _ {C : Category ℓC ℓC'} where
  IdentityAdjunction : Id {C = C} ⊣ Id
  IdentityAdjunction .adjIso = idIso
  IdentityAdjunction .adjNatInD f k = refl
  IdentityAdjunction .adjNatInC g h = refl
