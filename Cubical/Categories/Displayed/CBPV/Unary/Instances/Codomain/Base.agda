{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.CBPV.Unary.Instances.Codomain.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Presheaf.Morphism.Alt

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ

  module _ {x y} {f : C [ x , y ]} {xᴰ : Cᴰ.ob[ x ]} {yᴰ : Cᴰ.ob[ y ]}
    (π : Cᴰ [ f ][ xᴰ , yᴰ ])
    (intro : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {g : C [ Γ , x ]}
      → Cᴰ [ g C.⋆ f ][ Γᴰ , yᴰ ] → Cᴰ [ g ][ Γᴰ , xᴰ ])
    (β : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {g : C [ Γ , x ]}
      (φ : Cᴰ [ g C.⋆ f ][ Γᴰ , yᴰ ]) → intro φ Cᴰ.⋆ᴰ π ≡ φ)
    (η : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {g : C [ Γ , x ]}
      (ψ : Cᴰ [ g ][ Γᴰ , xᴰ ]) → intro (ψ Cᴰ.⋆ᴰ π) ≡ ψ)
    where
    mkCartesianLift : CartesianLift Cᴰ f yᴰ
    mkCartesianLift .fst = xᴰ
    mkCartesianLift .snd = Isos→PshIso
      (λ _ → iso (λ ψ → ψ Cᴰ.⋆ᴰ π) intro β η)
      λ _ _ _ _ → Cᴰ.rectifyOut
        (Cᴰ.⟨ Cᴰ.reind-filler⁻ _ ⟩⋆⟨⟩ ∙ Cᴰ.⋆Assoc _ _ _ ∙ Cᴰ.reind-filler _)
