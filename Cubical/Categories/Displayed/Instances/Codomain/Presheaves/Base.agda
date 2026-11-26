{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Presheaves.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.CCC
open import Cubical.Categories.Presheaf.LocallyCartesianClosed
  using (∫ᴾ; πᴾ; Pullbacks𝓟; SliceExponentials𝓟) public
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Instances.Terminal.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Base public
  using (Codomain; Codomain≡; CodomainReind; CodomainReindInst)
open import Cubical.Categories.Displayed.Instances.Codomain.Cartesian

private
  variable
    ℓC ℓC' : Level

open Functor
open NatTrans

module _ {C : Category ℓC ℓC'} (ℓ : Level) where
  private
    module C = Category C

  PSH : Category _ _
  PSH = PresheafCategory C ℓ

  private
    module Cod = Categoryᴰ (Codomain PSH)

  ΣPsh : ∀ {P} → Presheafᴰ P (Unitᴰ C) ℓ → Cod.ob[ P ]
  ΣPsh Pᴰ = ∫ᴾ ℓ Pᴰ , πᴾ ℓ Pᴰ

  module _ {X Y : Presheaf C ℓ} (h : PSH [ X , Y ]) (P : Cod.ob[ X ])
    (Q : Cod.ob[ Y ]) where
    PointwisePsh : Type _
    PointwisePsh =
      Σ[ g ∈ (∀ Γ (z : ⟨ P .fst .F-ob Γ ⟩)
        → Σ[ w ∈ ⟨ Q .fst .F-ob Γ ⟩ ]
            Q .snd .N-ob Γ w ≡ h .N-ob Γ (P .snd .N-ob Γ z)) ]
        N-hom-Type (P .fst) (Q .fst) (λ Γ z → g Γ z .fst)

  module _ {X Y : Presheaf C ℓ} {h : PSH [ X , Y ]} {P : Cod.ob[ X ]}
    {Q : Cod.ob[ Y ]} where
    ptPsh : Cod.Hom[ h ][ P , Q ] → PointwisePsh h P Q
    ptPsh φ .fst Γ z .fst = φ .fst .N-ob Γ z
    ptPsh φ .fst Γ z .snd i = φ .snd i .N-ob Γ z
    ptPsh φ .snd = φ .fst .N-hom

    mkPsh : PointwisePsh h P Q → Cod.Hom[ h ][ P , Q ]
    mkPsh g .fst .N-ob Γ z = g .fst Γ z .fst
    mkPsh g .fst .N-hom = g .snd
    mkPsh g .snd = makeNatTransPath λ i Γ z → g .fst Γ z .snd i

PSHCodCCCⱽ : {C : Category ℓC ℓC'} (ℓ₀ : Level)
  → CartesianClosedCategoryⱽ (𝓟-CC C ℓ₀) _ _
PSHCodCCCⱽ {C = C} ℓ₀ = CartesianClosedCategoryⱽCodomain (𝓟-CC C ℓ₀)
  (Pullbacks𝓟 C _) (SliceExponentials𝓟 C ℓ₀)

PSHCodCCⱽ : {C : Category ℓC ℓC'} {ℓ : Level}
  → CartesianCategoryⱽ (PSH {C = C} ℓ) _ _
PSHCodCCⱽ {C = C} {ℓ} = CartesianCategoryⱽCodomain (Pullbacks𝓟 C ℓ)
