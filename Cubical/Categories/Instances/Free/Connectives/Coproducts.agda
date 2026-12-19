module Cubical.Categories.Instances.Free.Connectives.Coproducts where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category.Base using (Category; _^op)
open import Cubical.Categories.Limits.BinProduct.More using (BinCoProducts)
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
  using (BinProductsᴰ)
open import Cubical.Categories.Instances.Free.Connectives.Category
open import Cubical.Categories.Instances.Free.Connectives.Products

module _ {ℓ} (Ob : Type ℓ) (Hom : Ob → Ob → Type ℓ)
  (C : CategoryOps Ob Hom) where
  open CategoryOps C

  record CoproductOps : Type ℓ where
    infixr 6 _+_
    field
      _+_ : Ob → Ob → Ob
      ι₁ : ∀ {A B} → Hom A (A + B)
      ι₂ : ∀ {A B} → Hom B (A + B)
      ⦅_,_⦆ : ∀ {Γ A B} → Hom A Γ → Hom B Γ → Hom (A + B) Γ
      +β₁ : ∀ {Γ A B} (f : Hom A Γ) (g : Hom B Γ) → ι₁ ⋆ ⦅ f , g ⦆ ≡ f
      +β₂ : ∀ {Γ A B} (f : Hom A Γ) (g : Hom B Γ) → ι₂ ⋆ ⦅ f , g ⦆ ≡ g
      +η : ∀ {Γ A B} (h : Hom (A + B) Γ) → h ≡ ⦅ ι₁ ⋆ h , ι₂ ⋆ h ⦆

module _ {ℓ} (C : Category ℓ ℓ) (S : CoproductOps _ _ (opsOf C)) where
  open CoproductOps S

  asProductOps : ProductOps _ _ (opsOf (C ^op))
  asProductOps = record
    { _×_ = _+_ ; π₁ = ι₁ ; π₂ = ι₂ ; ⟨_,_⟩ = ⦅_,_⦆ ; ×β₁ = +β₁ ; ×β₂ =
      +β₂ ; ×η = +η }

  binCoProducts : BinCoProducts C
  binCoProducts = binProducts (C ^op) asProductOps

  module CoproductMethods {ℓᴰ ℓᴰ'} (Cᴰ : ChosenReindCategoryᴰ C ℓᴰ ℓᴰ')
    (bcpᴰ : BinProductsᴰ (ChosenReind^op Cᴰ) binCoProducts) =
    ProductMethods (C ^op) asProductOps (ChosenReind^op Cᴰ) bcpᴰ
      renaming (_×ᴰ_ to _+ᴰ_; π₁ᴰ to ι₁ᴰ; π₂ᴰ to ι₂ᴰ; pairᴰ to caseᴰ
               ; ×β₁ᴰ to +β₁ᴰ; ×β₂ᴰ to +β₂ᴰ; ×ηᴰ to +ηᴰ)
