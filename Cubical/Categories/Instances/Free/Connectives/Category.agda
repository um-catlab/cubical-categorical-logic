module Cubical.Categories.Instances.Free.Connectives.Category where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category.Base using (Category; _[_,_])
open import Cubical.Categories.Displayed.Base using (Categoryᴰ)

module _ {ℓ} (Ob : Type ℓ) (Hom : Ob → Ob → Type ℓ) where
  record CategoryOps : Type ℓ where
    infixl 15 _⋆_
    field
      id : ∀ {A} → Hom A A
      _⋆_ : ∀ {A B C} → Hom A B → Hom B C → Hom A C
      ⋆IdL : ∀ {A B} (f : Hom A B) → id ⋆ f ≡ f
      ⋆IdR : ∀ {A B} (f : Hom A B) → f ⋆ id ≡ f
      ⋆Assoc : ∀ {A B C D} (f : Hom A B) (g : Hom B C) (h : Hom C D)
        → (f ⋆ g) ⋆ h ≡ f ⋆ (g ⋆ h)

module _ {ℓ} {Ob : Type ℓ} {Hom : Ob → Ob → Type ℓ} where
  asCategory : CategoryOps Ob Hom → (∀ {A B} → isSet (Hom A B)) → Category ℓ ℓ
  asCategory C isSetHom .Category.ob = Ob
  asCategory C isSetHom .Category.Hom[_,_] = Hom
  asCategory C isSetHom .Category.id = CategoryOps.id C
  asCategory C isSetHom .Category._⋆_ = CategoryOps._⋆_ C
  asCategory C isSetHom .Category.⋆IdL = CategoryOps.⋆IdL C
  asCategory C isSetHom .Category.⋆IdR = CategoryOps.⋆IdR C
  asCategory C isSetHom .Category.⋆Assoc = CategoryOps.⋆Assoc C
  asCategory C isSetHom .Category.isSetHom = isSetHom

opsOf : ∀ {ℓ} (C : Category ℓ ℓ)
  → CategoryOps (Category.ob C) (Category.Hom[_,_] C)
opsOf C = record
  { id = C.id ; _⋆_ = C._⋆_ ; ⋆IdL = C.⋆IdL ; ⋆IdR = C.⋆IdR ; ⋆Assoc =
    C.⋆Assoc }
  where module C = Category C

module CategoryMethods {ℓ ℓᴰ ℓᴰ'} {C : Category ℓ ℓ}
  (Cᴰ : Categoryᴰ C ℓᴰ ℓᴰ') where
  private
    module C = Category C
    module Cᴰ = Categoryᴰ Cᴰ

  idᴰ : ∀ {A} {Aᴰ : Cᴰ.ob[ A ]} → Cᴰ.Hom[ C.id ][ Aᴰ , Aᴰ ]
  idᴰ = Cᴰ.idᴰ

  ⋆ᴰ : ∀ {A B D Aᴰ Bᴰ Dᴰ} (f : C [ A , B ]) → Cᴰ.Hom[ f ][ Aᴰ , Bᴰ ]
    → (g : C [ B , D ]) → Cᴰ.Hom[ g ][ Bᴰ , Dᴰ ] → Cᴰ.Hom[ f C.⋆ g ][ Aᴰ , Dᴰ ]
  ⋆ᴰ _ fᴰ _ gᴰ = fᴰ Cᴰ.⋆ᴰ gᴰ

  ⋆IdLᴰ : ∀ {A B Aᴰ Bᴰ} (f : C [ A , B ]) (fᴰ : Cᴰ.Hom[ f ][ Aᴰ , Bᴰ ])
    → Cᴰ.idᴰ Cᴰ.⋆ᴰ fᴰ Cᴰ.≡[ C.⋆IdL f ] fᴰ
  ⋆IdLᴰ _ = Cᴰ.⋆IdLᴰ

  ⋆IdRᴰ : ∀ {A B Aᴰ Bᴰ} (f : C [ A , B ]) (fᴰ : Cᴰ.Hom[ f ][ Aᴰ , Bᴰ ])
    → fᴰ Cᴰ.⋆ᴰ Cᴰ.idᴰ Cᴰ.≡[ C.⋆IdR f ] fᴰ
  ⋆IdRᴰ _ = Cᴰ.⋆IdRᴰ

  ⋆Assocᴰ : ∀ {A B D E Aᴰ Bᴰ Dᴰ Eᴰ}
    (f : C [ A , B ]) (fᴰ : Cᴰ.Hom[ f ][ Aᴰ , Bᴰ ])
    (g : C [ B , D ]) (gᴰ : Cᴰ.Hom[ g ][ Bᴰ , Dᴰ ])
    (h : C [ D , E ]) (hᴰ : Cᴰ.Hom[ h ][ Dᴰ , Eᴰ ])
    → (fᴰ Cᴰ.⋆ᴰ gᴰ) Cᴰ.⋆ᴰ hᴰ Cᴰ.≡[ C.⋆Assoc f g h ] fᴰ Cᴰ.⋆ᴰ (gᴰ Cᴰ.⋆ᴰ hᴰ)
  ⋆Assocᴰ _ fᴰ _ gᴰ _ hᴰ = Cᴰ.⋆Assocᴰ fᴰ gᴰ hᴰ

  isSetHomᴰ : ∀ {A B Aᴰ Bᴰ} (f : C [ A , B ]) → isSet Cᴰ.Hom[ f ][ Aᴰ , Bᴰ ]
  isSetHomᴰ _ = Cᴰ.isSetHomᴰ
