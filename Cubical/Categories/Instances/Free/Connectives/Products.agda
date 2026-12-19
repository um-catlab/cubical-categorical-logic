module Cubical.Categories.Instances.Free.Connectives.Products where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_,_; ΣPathP)
open import Cubical.Categories.Category.Base using (Category; _[_,_])
open import Cubical.Categories.Functor.Base using (_⟅_⟆)
open import Cubical.Categories.Presheaf.Representable.More
  using (isPshIso→isUniversal; isUniversal→UniversalElement)
open import Cubical.Categories.Limits.BinProduct.More using
  (BinProducts; BinProductProf)
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
  using (BinProductsᴰ; module BinProductsᴰNotation)
open import Cubical.Categories.Instances.Free.Connectives.Category

module _ {ℓ} (Ob : Type ℓ) (Hom : Ob → Ob → Type ℓ)
  (C : CategoryOps Ob Hom) where
  open CategoryOps C

  record ProductOps : Type ℓ where
    infixr 7 _×_
    field
      _×_ : Ob → Ob → Ob
      π₁ : ∀ {A B} → Hom (A × B) A
      π₂ : ∀ {A B} → Hom (A × B) B
      ⟨_,_⟩ : ∀ {Γ A B} → Hom Γ A → Hom Γ B → Hom Γ (A × B)
      ×β₁ : ∀ {Γ A B} (f : Hom Γ A) (g : Hom Γ B) → ⟨ f , g ⟩ ⋆ π₁ ≡ f
      ×β₂ : ∀ {Γ A B} (f : Hom Γ A) (g : Hom Γ B) → ⟨ f , g ⟩ ⋆ π₂ ≡ g
      ×η : ∀ {Γ A B} (h : Hom Γ (A × B)) → h ≡ ⟨ h ⋆ π₁ , h ⋆ π₂ ⟩

module _ {ℓ} (C : Category ℓ ℓ) (P : ProductOps _ _ (opsOf C)) where
  open ProductOps P
  private
    module C = Category C

  binProducts : BinProducts C
  binProducts (A , B) =
    isUniversal→UniversalElement (BinProductProf C ⟅ A , B ⟆)
    {v = A × B} {e = π₁ , π₂}
      (isPshIso→isUniversal (BinProductProf C ⟅ A , B ⟆) λ _ →
      (λ (f , g) → ⟨ f , g ⟩) , (λ (f , g) → ΣPathP (×β₁ f g , ×β₂ f g)) , λ h
        → sym (×η h))

  module ProductMethods {ℓᴰ ℓᴰ'} (Cᴰ : ChosenReindCategoryᴰ C ℓᴰ ℓᴰ')
    (bpᴰ : BinProductsᴰ Cᴰ binProducts) where
    open ChosenReindNotation Cᴰ using
      (ob[_]; Hom[_][_,_]; _⋆ᴰ_; _≡[_]_; rectify)

    _×ᴰ_ : ∀ {A B} → ob[ A ] → ob[ B ] → ob[ A × B ]
    Aᴰ ×ᴰ Bᴰ = bpᴰ Aᴰ Bᴰ .fst

    π₁ᴰ : ∀ {A B Aᴰ Bᴰ} → Hom[ π₁ {A} {B} ][ bpᴰ Aᴰ Bᴰ .fst , Aᴰ ]
    π₁ᴰ = BinProductsᴰNotation.πᴰ₁ Cᴰ binProducts bpᴰ

    π₂ᴰ : ∀ {A B Aᴰ Bᴰ} → Hom[ π₂ {A} {B} ][ bpᴰ Aᴰ Bᴰ .fst , Bᴰ ]
    π₂ᴰ = BinProductsᴰNotation.πᴰ₂ Cᴰ binProducts bpᴰ

    pairᴰ : ∀ {Γ A B Γᴰ Aᴰ Bᴰ} (f : C [ Γ , A ]) → Hom[ f ][ Γᴰ , Aᴰ ]
      → (g : C [ Γ , B ]) → Hom[ g ][ Γᴰ , Bᴰ ]
      → Hom[ ⟨ f , g ⟩ ][ Γᴰ , bpᴰ Aᴰ Bᴰ .fst ]
    pairᴰ _ fᴰ _ gᴰ = BinProductsᴰNotation.introᴰ Cᴰ binProducts bpᴰ (fᴰ , gᴰ)

    ×β₁ᴰ : ∀ {Γ A B Γᴰ Aᴰ Bᴰ} (f : C [ Γ , A ]) (fᴰ : Hom[ f ][ Γᴰ , Aᴰ ])
      (g : C [ Γ , B ]) (gᴰ : Hom[ g ][ Γᴰ , Bᴰ ])
      → BinProductsᴰNotation.introᴰ Cᴰ binProducts bpᴰ (fᴰ , gᴰ) ⋆ᴰ
        BinProductsᴰNotation.πᴰ₁ Cᴰ binProducts bpᴰ ≡[ ×β₁ f g ] fᴰ
    ×β₁ᴰ _ fᴰ _ gᴰ =
      rectify (BinProductsᴰNotation.×βᴰ₁ Cᴰ binProducts bpᴰ fᴰ gᴰ)

    ×β₂ᴰ : ∀ {Γ A B Γᴰ Aᴰ Bᴰ} (f : C [ Γ , A ]) (fᴰ : Hom[ f ][ Γᴰ , Aᴰ ])
      (g : C [ Γ , B ]) (gᴰ : Hom[ g ][ Γᴰ , Bᴰ ])
      → BinProductsᴰNotation.introᴰ Cᴰ binProducts bpᴰ (fᴰ , gᴰ) ⋆ᴰ
        BinProductsᴰNotation.πᴰ₂ Cᴰ binProducts bpᴰ ≡[ ×β₂ f g ] gᴰ
    ×β₂ᴰ _ fᴰ _ gᴰ =
      rectify (BinProductsᴰNotation.×βᴰ₂ Cᴰ binProducts bpᴰ fᴰ gᴰ)

    ×ηᴰ : ∀ {Γ A B Γᴰ Aᴰ Bᴰ} (h : C [ Γ , A × B ])
      (hᴰ : Hom[ h ][ Γᴰ , bpᴰ Aᴰ Bᴰ .fst ])
      → hᴰ ≡[ ×η h ] BinProductsᴰNotation.introᴰ Cᴰ binProducts bpᴰ
        (hᴰ ⋆ᴰ BinProductsᴰNotation.πᴰ₁ Cᴰ binProducts bpᴰ
          , hᴰ ⋆ᴰ BinProductsᴰNotation.πᴰ₂ Cᴰ binProducts bpᴰ)
    ×ηᴰ _ hᴰ = rectify (BinProductsᴰNotation.×ηᴰ Cᴰ binProducts bpᴰ hᴰ)
