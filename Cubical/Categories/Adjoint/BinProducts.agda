module Cubical.Categories.Adjoint.BinProducts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Adjoint
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More

private
  variable
    ℓC ℓC' ℓE ℓE' : Level

open NaturalBijection
open _⊣_

module _ {C : Category ℓC ℓC'} {E : Category ℓE ℓE'}
  {F : Functor C E} {U : Functor E C} (adj : F ⊣ U) where
  private
    module C = Category C
    module E = Category E

  RightAdjointPreservesBinProducts : (bp : BinProducts E)
    → preservesProvidedBinProducts U bp
  RightAdjointPreservesBinProducts bp e₁ e₂ c = isoToIsEquiv (iso _
    (λ (a , b) → _♭ adj (bp.intro (_♯ adj a , _♯ adj b)))
    (λ (a , b) → ΣPathP
      ( sym (adjNatInD adj _ _) ∙ cong (_♭ adj) (cong fst bp.β)
        ∙ adj .adjIso .Iso.sec a
      , sym (adjNatInD adj _ _) ∙ cong (_♭ adj) (cong snd bp.β)
        ∙ adj .adjIso .Iso.sec b))
    (λ k → cong (_♭ adj) (bp.intro≡ (ΣPathP
        ( sym (adjNatInD' adj k _) , sym (adjNatInD' adj k _))))
      ∙ adj .adjIso .Iso.sec k))
    where module bp = UniversalElementNotation (bp (e₁ , e₂))
