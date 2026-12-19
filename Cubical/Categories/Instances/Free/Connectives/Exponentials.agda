module Cubical.Categories.Instances.Free.Connectives.Exponentials where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_,_)
open import Cubical.Categories.Category.Base using (Category; _[_,_])
open import Cubical.Categories.Presheaf.Representable.More
  using (isPshIso→isUniversal; isUniversal→UniversalElement)
open import Cubical.Categories.Exponentials.Small using (AllExponentiable)
open import Cubical.Categories.Presheaf.Constructions.Exponential using
  (_⇒PshSmall_)
open import Cubical.Categories.Instances.Sets using (_[-,_])
open import Cubical.Foundations.Equiv.Dependent using (isIsoOver)
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
  using (BinProductsᴰ; module BinProductsᴰNotation)
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.ExponentialD
  using (AllExponentiableᴰ)
open import Cubical.Categories.Instances.Free.Connectives.Category
open import Cubical.Categories.Instances.Free.Connectives.Products

module _ {ℓ} (Ob : Type ℓ) (Hom : Ob → Ob → Type ℓ) (C : CategoryOps Ob Hom)
  (P : ProductOps Ob Hom C) where
  open CategoryOps C
  open ProductOps P

  record ExponentialOps : Type ℓ where
    infixr 5 _⇒_
    field
      _⇒_ : Ob → Ob → Ob
      eval : ∀ {A B} → Hom ((A ⇒ B) × A) B
      lam : ∀ {Γ A B} → Hom (Γ × A) B → Hom Γ (A ⇒ B)
      ⇒β : ∀ {Γ A B} (f : Hom (Γ × A) B) → ⟨ π₁ ⋆ lam f , π₂ ⟩ ⋆ eval ≡ f
      ⇒η : ∀ {Γ A B} (g : Hom Γ (A ⇒ B)) → g ≡ lam (⟨ π₁ ⋆ g , π₂ ⟩ ⋆ eval)

module _ {ℓ} (C : Category ℓ ℓ) (P : ProductOps _ _ (opsOf C))
  (E : ExponentialOps _ _ (opsOf C) P) where
  open ExponentialOps E

  exponentials : AllExponentiable C (binProducts C P)
  exponentials A B = isUniversal→UniversalElement psh {v = A ⇒ B} {e = eval}
    (isPshIso→isUniversal psh λ _ → lam , ⇒β , λ g → sym (⇒η g))
    where psh =
            ((C [-, A ]) , λ d → binProducts C P (d , A)) ⇒PshSmall (C [-, B ])

  module ExponentialMethods {ℓᴰ ℓᴰ'} (Cᴰ : ChosenReindCategoryᴰ C ℓᴰ ℓᴰ')
    (bpᴰ : BinProductsᴰ Cᴰ (binProducts C P))
    (expᴰ : AllExponentiableᴰ Cᴰ (binProducts C P) bpᴰ exponentials) where
    open ChosenReindNotation Cᴰ using
      (ob[_]; Hom[_][_,_]; _⋆ᴰ_; _≡[_]_; rectifyOut; reind-∫≡; ≡in)
    open ProductOps P

    _⇒ᴰ_ : ∀ {A B} → ob[ A ] → ob[ B ] → ob[ A ⇒ B ]
    Aᴰ ⇒ᴰ Bᴰ = expᴰ Aᴰ Bᴰ .fst

    evalᴰ : ∀ {A B Aᴰ Bᴰ}
      → Hom[ eval {A} {B} ][ bpᴰ (expᴰ Aᴰ Bᴰ .fst) Aᴰ .fst , Bᴰ ]
    evalᴰ {Aᴰ = Aᴰ} {Bᴰ} = expᴰ Aᴰ Bᴰ .snd .fst

    lamᴰ : ∀ {Γ A B Γᴰ Aᴰ Bᴰ} (f : C [ Γ × A , B ])
      → Hom[ f ][ bpᴰ Γᴰ Aᴰ .fst , Bᴰ ]
      → Hom[ lam f ][ Γᴰ , expᴰ Aᴰ Bᴰ .fst ]
    lamᴰ {Γᴰ = Γᴰ} {Aᴰ} {Bᴰ} f fᴰ =
      expᴰ Aᴰ Bᴰ .snd .snd _ Γᴰ .isIsoOver.inv f fᴰ

    ⇒βᴰ : ∀ {Γ A B Γᴰ Aᴰ Bᴰ} (f : C [ Γ × A , B ])
      (fᴰ : Hom[ f ][ bpᴰ Γᴰ Aᴰ .fst , Bᴰ ])
      → BinProductsᴰNotation.introᴰ Cᴰ (binProducts C P) bpᴰ
        (BinProductsᴰNotation.πᴰ₁ Cᴰ (binProducts C P) bpᴰ ⋆ᴰ lamᴰ f fᴰ
          , BinProductsᴰNotation.πᴰ₂ Cᴰ (binProducts C P) bpᴰ) ⋆ᴰ evalᴰ
            ≡[ ⇒β f ] fᴰ
    ⇒βᴰ {Γᴰ = Γᴰ} {Aᴰ} {Bᴰ} f fᴰ = rectifyOut (sym (reind-∫≡ _ _)
      ∙ ≡in (expᴰ Aᴰ Bᴰ .snd .snd _ Γᴰ .isIsoOver.rightInv f fᴰ))

    ⇒ηᴰ : ∀ {Γ A B Γᴰ Aᴰ Bᴰ} (g : C [ Γ , A ⇒ B ])
      (gᴰ : Hom[ g ][ Γᴰ , expᴰ Aᴰ Bᴰ .fst ])
      → gᴰ ≡[ ⇒η g ] lamᴰ _
        (BinProductsᴰNotation.introᴰ Cᴰ (binProducts C P) bpᴰ
          (BinProductsᴰNotation.πᴰ₁ Cᴰ (binProducts C P) bpᴰ ⋆ᴰ gᴰ
            , BinProductsᴰNotation.πᴰ₂ Cᴰ (binProducts C P) bpᴰ) ⋆ᴰ evalᴰ)
    ⇒ηᴰ {Γᴰ = Γᴰ} {Aᴰ} {Bᴰ} g gᴰ = rectifyOut
      (sym (≡in (expᴰ Aᴰ Bᴰ .snd .snd _ Γᴰ .isIsoOver.leftInv g gᴰ))
      ∙ ≡in (cong (expᴰ Aᴰ Bᴰ .snd .snd _ Γᴰ .isIsoOver.inv _)
        (rectifyOut (reind-∫≡ _ _))))
