{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Instances.Free.Connectives.MonoidalClosed where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Dependent using (isIsoOver)
open import Cubical.Categories.Category.Base using (Category; _[_,_])
open import Cubical.Categories.Functor.Base using (Functor; _∘F_)
open import Cubical.Categories.Instances.BinProduct using (linj; rinj)
open import Cubical.Categories.Presheaf.Representable.More
  using (isPshIso→isUniversal; isUniversal→UniversalElement; module
    UniversalElementNotation)
open import Cubical.Categories.Adjoint.UniversalElements using
  (RightAdjoint; RightAdjointProf)
open import Cubical.Categories.Functor.Base using (_⟅_⟆)
open import Cubical.Categories.Monoidal.Base using (TensorStr; MonoidalCategory)
open import Cubical.Categories.Presheaf.Representable using (UniversalElement)
open import Cubical.Categories.Displayed.Monoidal.Base using (MonoidalCategoryᴰ)
import Cubical.Categories.Displayed.Instances.Weaken.Monoidal as WeakenM
open import Cubical.Categories.Displayed.Base using (Categoryᴰ)
open import Cubical.Categories.Displayed.Functor using (_∘Fᴰ_)
open import Cubical.Categories.Displayed.Instances.BinProduct.More using
  (linjᴰ; rinjᴰ)
open import Cubical.Categories.Displayed.Adjoint.More using (RightAdjointᴰ)
open import Cubical.Categories.Displayed.Presheaf.Representable using
  (UniversalElementᴰ)
open import Cubical.Categories.Displayed.Monoidal.Base using
  (MonoidalStrᴰ; module TensorStrᴰ)
open import Cubical.Categories.Instances.Fiber using (module Fibers)
open import Cubical.Categories.Instances.Free.Connectives.Category
open import Cubical.Categories.Instances.Free.Connectives.Monoidal

module _ {ℓ} (Ob : Type ℓ) (Hom : Ob → Ob → Type ℓ) (C : CategoryOps Ob Hom)
  (M : MonoidalOps Ob Hom C) where
  open CategoryOps C
  open MonoidalOps M

  record RightResidualOps : Type ℓ where
    infixr 5 _⊸_
    field
      _⊸_ : Ob → Ob → Ob
      evR : ∀ {A B} → Hom ((A ⊸ B) ⊗ A) B
      lamR : ∀ {Γ A B} → Hom (Γ ⊗ A) B → Hom Γ (A ⊸ B)
      βR : ∀ {Γ A B} (f : Hom (Γ ⊗ A) B) → (lamR f ⊗ₕ id) ⋆ evR ≡ f
      ηR : ∀ {Γ A B} (g : Hom Γ (A ⊸ B)) → g ≡ lamR ((g ⊗ₕ id) ⋆ evR)

  record LeftResidualOps : Type ℓ where
    infixl 5 _⟜_
    field
      _⟜_ : Ob → Ob → Ob
      evL : ∀ {A B} → Hom (A ⊗ (B ⟜ A)) B
      lamL : ∀ {Γ A B} → Hom (A ⊗ Γ) B → Hom Γ (B ⟜ A)
      βL : ∀ {Γ A B} (f : Hom (A ⊗ Γ) B) → (id ⊗ₕ lamL f) ⋆ evL ≡ f
      ηL : ∀ {Γ A B} (g : Hom Γ (B ⟜ A)) → g ≡ lamL ((id ⊗ₕ g) ⋆ evL)

module _ {ℓ} (C : Category ℓ ℓ) (M : MonoidalOps _ _ (opsOf C)) where
  private
    module T = TensorStr (tensorStr C M)

  _⊗-at_ : Category.ob C → Functor C C
  _⊗-at_ A = T.─⊗─ ∘F linj C C A

  -at⊗_ : Category.ob C → Functor C C
  -at⊗_ A = T.─⊗─ ∘F rinj C C A

  module _ (R : RightResidualOps _ _ (opsOf C) M) where
    open RightResidualOps R

    rightResiduals : ∀ A → RightAdjoint (_⊗-at_ A)
    rightResiduals A B =
      isUniversal→UniversalElement (RightAdjointProf (_⊗-at_ A) ⟅ B ⟆)
      {v = A ⊸ B} {e = evR}
        (isPshIso→isUniversal (RightAdjointProf (_⊗-at_ A) ⟅ B ⟆) λ _ →
        lamR , βR , λ g → sym (ηR g))

    module RightResidualMethods {ℓᴰ ℓᴰ'} (Cᴰ : Categoryᴰ C ℓᴰ ℓᴰ')
      (Mᴰ : MonoidalStrᴰ (monoidalCategory C M) Cᴰ)
      (rightResidualsᴰ : ∀ {A} Aᴰ
        → RightAdjointᴰ (MonoidalStrᴰ.─⊗ᴰ─ Mᴰ ∘Fᴰ linjᴰ Cᴰ Cᴰ Aᴰ)
          (rightResiduals A))
      where
      private
        module Cᴰ = Fibers Cᴰ
        module Mᴰ = MonoidalStrᴰ Mᴰ
        module ⊸ᴰ {A B Aᴰ Bᴰ} =
          UniversalElementᴰ (rightResidualsᴰ {A} Aᴰ {B} Bᴰ)

      _⊸ᴰ_ : ∀ {A B} → Cᴰ.ob[ A ] → Cᴰ.ob[ B ] → Cᴰ.ob[ A ⊸ B ]
      Aᴰ ⊸ᴰ Bᴰ = ⊸ᴰ.vertexᴰ {Aᴰ = Aᴰ} {Bᴰ}

      evRᴰ : ∀ {A B Aᴰ Bᴰ} → Cᴰ.Hom[ evR {A} {B} ][ (Aᴰ ⊸ᴰ Bᴰ) Mᴰ.⊗ᴰ Aᴰ , Bᴰ ]
      evRᴰ = ⊸ᴰ.elementᴰ

      lamRᴰ : ∀ {Γ A B Γᴰ Aᴰ Bᴰ} (f : C [ Γ T.⊗ A , B ])
        → Cᴰ.Hom[ f ][ Γᴰ Mᴰ.⊗ᴰ Aᴰ , Bᴰ ] → Cᴰ.Hom[ lamR f ][ Γᴰ , Aᴰ ⊸ᴰ Bᴰ ]
      lamRᴰ f fᴰ = ⊸ᴰ.universalᴰ .isIsoOver.inv f fᴰ

      βRᴰ : ∀ {Γ A B Γᴰ Aᴰ Bᴰ} (f : C [ Γ T.⊗ A , B ])
        (fᴰ : Cᴰ.Hom[ f ][ Γᴰ Mᴰ.⊗ᴰ Aᴰ , Bᴰ ])
        → (lamRᴰ f fᴰ Mᴰ.⊗ₕᴰ Cᴰ.idᴰ) Cᴰ.⋆ᴰ evRᴰ Cᴰ.≡[ βR f ] fᴰ
      βRᴰ f fᴰ = Cᴰ.rectify (⊸ᴰ.universalᴰ .isIsoOver.rightInv f fᴰ)

      ηRᴰ : ∀ {Γ A B Γᴰ Aᴰ Bᴰ} (g : C [ Γ , A ⊸ B ])
        (gᴰ : Cᴰ.Hom[ g ][ Γᴰ , Aᴰ ⊸ᴰ Bᴰ ])
        → gᴰ Cᴰ.≡[ ηR g ] lamRᴰ _ ((gᴰ Mᴰ.⊗ₕᴰ Cᴰ.idᴰ) Cᴰ.⋆ᴰ evRᴰ)
      ηRᴰ g gᴰ = Cᴰ.rectify (symP (⊸ᴰ.universalᴰ .isIsoOver.leftInv g gᴰ))

  module _ (L : LeftResidualOps _ _ (opsOf C) M) where
    open LeftResidualOps L

    leftResiduals : ∀ A → RightAdjoint (-at⊗_ A)
    leftResiduals A B =
      isUniversal→UniversalElement (RightAdjointProf (-at⊗_ A) ⟅ B ⟆)
      {v = B ⟜ A} {e = evL}
        (isPshIso→isUniversal (RightAdjointProf (-at⊗_ A) ⟅ B ⟆) λ _ →
        lamL , βL , λ g → sym (ηL g))

    module LeftResidualMethods {ℓᴰ ℓᴰ'} (Cᴰ : Categoryᴰ C ℓᴰ ℓᴰ')
      (Mᴰ : MonoidalStrᴰ (monoidalCategory C M) Cᴰ)
      (leftResidualsᴰ : ∀ {A} Aᴰ
        → RightAdjointᴰ (MonoidalStrᴰ.─⊗ᴰ─ Mᴰ ∘Fᴰ rinjᴰ Cᴰ Cᴰ Aᴰ)
        (leftResiduals A))
      where
      private
        module Cᴰ = Fibers Cᴰ
        module Mᴰ = MonoidalStrᴰ Mᴰ
        module ⟜ᴰ {A B Aᴰ Bᴰ} = UniversalElementᴰ (leftResidualsᴰ {A} Aᴰ {B} Bᴰ)

      _⟜ᴰ_ : ∀ {A B} → Cᴰ.ob[ B ] → Cᴰ.ob[ A ] → Cᴰ.ob[ B ⟜ A ]
      Bᴰ ⟜ᴰ Aᴰ = ⟜ᴰ.vertexᴰ {Aᴰ = Aᴰ} {Bᴰ}

      evLᴰ : ∀ {A B Aᴰ Bᴰ} → Cᴰ.Hom[ evL {A} {B} ][ Aᴰ Mᴰ.⊗ᴰ (Bᴰ ⟜ᴰ Aᴰ) , Bᴰ ]
      evLᴰ = ⟜ᴰ.elementᴰ

      lamLᴰ : ∀ {Γ A B Γᴰ Aᴰ Bᴰ} (f : C [ A T.⊗ Γ , B ])
        → Cᴰ.Hom[ f ][ Aᴰ Mᴰ.⊗ᴰ Γᴰ , Bᴰ ] → Cᴰ.Hom[ lamL f ][ Γᴰ , Bᴰ ⟜ᴰ Aᴰ ]
      lamLᴰ f fᴰ = ⟜ᴰ.universalᴰ .isIsoOver.inv f fᴰ

      βLᴰ : ∀ {Γ A B Γᴰ Aᴰ Bᴰ} (f : C [ A T.⊗ Γ , B ])
        (fᴰ : Cᴰ.Hom[ f ][ Aᴰ Mᴰ.⊗ᴰ Γᴰ , Bᴰ ])
        → (Cᴰ.idᴰ Mᴰ.⊗ₕᴰ lamLᴰ f fᴰ) Cᴰ.⋆ᴰ evLᴰ Cᴰ.≡[ βL f ] fᴰ
      βLᴰ f fᴰ = Cᴰ.rectify (⟜ᴰ.universalᴰ .isIsoOver.rightInv f fᴰ)

      ηLᴰ : ∀ {Γ A B Γᴰ Aᴰ Bᴰ} (g : C [ Γ , B ⟜ A ])
        (gᴰ : Cᴰ.Hom[ g ][ Γᴰ , Bᴰ ⟜ᴰ Aᴰ ])
        → gᴰ Cᴰ.≡[ ηL g ] lamLᴰ _ ((Cᴰ.idᴰ Mᴰ.⊗ₕᴰ gᴰ) Cᴰ.⋆ᴰ evLᴰ)
      ηLᴰ g gᴰ = Cᴰ.rectify (symP (⟜ᴰ.universalᴰ .isIsoOver.leftInv g gᴰ))

module _ {ℓ ℓD ℓD'} (C : Category ℓ ℓ) (M : MonoidalOps _ _ (opsOf C))
  (N : MonoidalCategory ℓD ℓD') where
  private
    module N = MonoidalCategory N
    Wᴰ = WeakenM.weaken (monoidalCategory C M) N

  module _ (R : RightResidualOps _ _ (opsOf C) M)
    (rightResidualsN : ∀ A → RightAdjoint (N.─⊗─ ∘F linj N.C N.C A)) where
    weakenRightResiduals : ∀ {A} Aᴰ
      → RightAdjointᴰ (MonoidalCategoryᴰ.─⊗ᴰ─ Wᴰ ∘Fᴰ linjᴰ _ _ Aᴰ)
        (rightResiduals C M R A)
    weakenRightResiduals Aᴰ Bᴰ .UniversalElementᴰ.vertexᴰ =
      rightResidualsN Aᴰ Bᴰ .UniversalElement.vertex
    weakenRightResiduals Aᴰ Bᴰ .UniversalElementᴰ.elementᴰ =
      rightResidualsN Aᴰ Bᴰ .UniversalElement.element
    weakenRightResiduals Aᴰ Bᴰ .UniversalElementᴰ.universalᴰ .isIsoOver.inv _ f
      =
      UniversalElementNotation.intro (rightResidualsN Aᴰ Bᴰ) f
    weakenRightResiduals Aᴰ Bᴰ .UniversalElementᴰ.universalᴰ .isIsoOver.rightInv
      _ f =
      UniversalElementNotation.β (rightResidualsN Aᴰ Bᴰ)
    weakenRightResiduals Aᴰ Bᴰ .UniversalElementᴰ.universalᴰ .isIsoOver.leftInv
      _ g =
      sym (UniversalElementNotation.η (rightResidualsN Aᴰ Bᴰ))

  module _ (L : LeftResidualOps _ _ (opsOf C) M)
    (leftResidualsN : ∀ A → RightAdjoint (N.─⊗─ ∘F rinj N.C N.C A)) where
    weakenLeftResiduals : ∀ {A} Aᴰ
      → RightAdjointᴰ (MonoidalCategoryᴰ.─⊗ᴰ─ Wᴰ ∘Fᴰ rinjᴰ _ _ Aᴰ)
        (leftResiduals C M L A)
    weakenLeftResiduals Aᴰ Bᴰ .UniversalElementᴰ.vertexᴰ =
      leftResidualsN Aᴰ Bᴰ .UniversalElement.vertex
    weakenLeftResiduals Aᴰ Bᴰ .UniversalElementᴰ.elementᴰ =
      leftResidualsN Aᴰ Bᴰ .UniversalElement.element
    weakenLeftResiduals Aᴰ Bᴰ .UniversalElementᴰ.universalᴰ .isIsoOver.inv _ f =
      UniversalElementNotation.intro (leftResidualsN Aᴰ Bᴰ) f
    weakenLeftResiduals Aᴰ Bᴰ .UniversalElementᴰ.universalᴰ .isIsoOver.rightInv
      _ f =
      UniversalElementNotation.β (leftResidualsN Aᴰ Bᴰ)
    weakenLeftResiduals Aᴰ Bᴰ .UniversalElementᴰ.universalᴰ .isIsoOver.leftInv _
      g =
      sym (UniversalElementNotation.η (leftResidualsN Aᴰ Bᴰ))
