{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Instances.Free.MonoidalClosedCategory.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Quiver.Base using (QuiverOver)
open import Cubical.Reflection.DataElim
open import Cubical.Categories.Category.Base using (Category)
open import Cubical.Categories.Functor.Base using (Functor; _⟅_⟆; _⟪_⟫)
open import Cubical.Categories.Displayed.Base using (Categoryᴰ)
open import Cubical.Categories.Displayed.Section.Base using
  (Section; GlobalSection)
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
  using (reindexChosenReind; GlobalSectionReindex→Section)
open import Cubical.Categories.Instances.Free.Generate
open import Cubical.Categories.Category.Base using (_[_,_])
open import Cubical.Categories.Functor.Base using (_∘F_)
open import Cubical.Categories.Instances.BinProduct using (linj; rinj)
open import Cubical.Categories.Adjoint.UniversalElements using (RightAdjoint)
open import Cubical.Categories.Displayed.Instances.Weaken.Base using (introS⁻)
import Cubical.Categories.Displayed.Instances.Weaken.Monoidal as WeakenM
open import Cubical.Categories.Instances.Free.Connectives.Category
open import Cubical.Categories.Instances.Free.Connectives.Monoidal
open import Cubical.Categories.Instances.Free.Connectives.MonoidalClosed
open import Cubical.Categories.Monoidal.Base using (MonoidalCategory)
open import Cubical.Categories.Displayed.Functor using (_∘Fᴰ_)
open import Cubical.Categories.Displayed.Instances.BinProduct.More using
  (linjᴰ; rinjᴰ)
open import Cubical.Categories.Displayed.Adjoint.More using (RightAdjointᴰ)
open import Cubical.Categories.Displayed.Presheaf.Representable using
  (UniversalElementᴰ)
open import Cubical.Categories.Displayed.Monoidal.Base using (MonoidalCategoryᴰ)

infix 30 ↑_
infixl 15 _⋆_
infixr 18 _⊗_ _⊗ₕ_
infixr 5 _⊸_
infixl 5 _⟜_

private
  connectives = quote CategoryOps ∷ quote MonoidalOps
    ∷ quote RightResidualOps ∷ quote LeftResidualOps ∷ []

unquoteDecl data Ob constructor ↑_ unit _⊗_ _⊸_ _⟜_ =
  generateOb connectives Ob (↑_ ∷ unit ∷ _⊗_ ∷ _⊸_ ∷ _⟜_ ∷ [])

unquoteDecl data Hom constructor gen id _⋆_ ⋆IdL ⋆IdR ⋆Assoc
  _⊗ₕ_ ⊗id ⊗⋆ α α⁻ α-nat α⁻⋆α α⋆α⁻ λ⊗ λ⊗⁻ λ⊗-nat λ⊗⁻⋆λ⊗ λ⊗⋆λ⊗⁻
  ρ⊗ ρ⊗⁻ ρ⊗-nat ρ⊗⁻⋆ρ⊗ ρ⊗⋆ρ⊗⁻ pentagon triangle
  evR lamR βR ηR evL lamL βL ηL isSetHom =
  generateHom connectives (quote Ob) Hom
    (gen ∷ id ∷ _⋆_ ∷ ⋆IdL ∷ ⋆IdR ∷ ⋆Assoc
    ∷ _⊗ₕ_ ∷ ⊗id ∷ ⊗⋆ ∷ α ∷ α⁻ ∷ α-nat ∷ α⁻⋆α ∷ α⋆α⁻ ∷ λ⊗ ∷ λ⊗⁻ ∷ λ⊗-nat
      ∷ λ⊗⁻⋆λ⊗ ∷ λ⊗⋆λ⊗⁻
    ∷ ρ⊗ ∷ ρ⊗⁻ ∷ ρ⊗-nat ∷ ρ⊗⁻⋆ρ⊗ ∷ ρ⊗⋆ρ⊗⁻ ∷ pentagon ∷ triangle
    ∷ evR ∷ lamR ∷ βR ∷ ηR ∷ evL ∷ lamL ∷ βL ∷ ηL ∷ isSetHom ∷ [])

unquoteDecl elimOb = declareDataElim elimOb (quote Ob)
unquoteDecl elimHom = declareDataElim elimHom (quote Hom)

module _ {ℓ} (B : Type ℓ) (Q : QuiverOver (Ob B) ℓ) where
  private
    module Q = QuiverOver Q

  FreeCat : Category ℓ ℓ
  FreeCat = asCategory {Hom = Hom B Q} (constructorsOf Ob Hom) isSetHom

  monoidalOps : MonoidalOps _ _ (opsOf FreeCat)
  monoidalOps = constructorsOf Ob Hom

  rightResidualOps : RightResidualOps _ _ (opsOf FreeCat) monoidalOps
  rightResidualOps = constructorsOf Ob Hom

  leftResidualOps : LeftResidualOps _ _ (opsOf FreeCat) monoidalOps
  leftResidualOps = constructorsOf Ob Hom

  FreeMonoidalCategory : MonoidalCategory ℓ ℓ
  FreeMonoidalCategory = monoidalCategory FreeCat monoidalOps

  module _ {ℓᴰ ℓᴰ'} (Mᴰ : MonoidalCategoryᴰ FreeMonoidalCategory ℓᴰ ℓᴰ')
    (rightResidualsᴰ : ∀ {A} Aᴰ
      → RightAdjointᴰ (MonoidalCategoryᴰ.─⊗ᴰ─ Mᴰ ∘Fᴰ linjᴰ _ _ Aᴰ)
      (rightResiduals FreeCat monoidalOps rightResidualOps A))
    (leftResidualsᴰ : ∀ {A} Aᴰ
      → RightAdjointᴰ (MonoidalCategoryᴰ.─⊗ᴰ─ Mᴰ ∘Fᴰ rinjᴰ _ _ Aᴰ)
      (leftResiduals FreeCat monoidalOps leftResidualOps A)) where
    private
      module Mᴰ = MonoidalCategoryᴰ Mᴰ
      module Cᴰ = Categoryᴰ Mᴰ.Cᴰ
    open CategoryMethods Mᴰ.Cᴰ
    open MonoidalMethods FreeCat monoidalOps Mᴰ.Cᴰ Mᴰ.monstrᴰ
    open RightResidualMethods FreeCat monoidalOps rightResidualOps Mᴰ.Cᴰ
      Mᴰ.monstrᴰ rightResidualsᴰ
    open LeftResidualMethods FreeCat monoidalOps leftResidualOps Mᴰ.Cᴰ
      Mᴰ.monstrᴰ leftResidualsᴰ

    module _ (↑ᴰ : ∀ b → Cᴰ.ob[ ↑ b ]) where
      obᴰ : ∀ A → Cᴰ.ob[ A ]
      obᴰ = elimOb (λ A → Cᴰ.ob[ A ]) ↑ᴰ Mᴰ.unitᴰ (λ _ Aᴰ _ Bᴰ → Mᴰ._⊗ᴰ_ Aᴰ Bᴰ)
        (λ _ Aᴰ _ Bᴰ → rightResidualsᴰ Aᴰ Bᴰ .UniversalElementᴰ.vertexᴰ)
        (λ _ Bᴰ _ Aᴰ → leftResidualsᴰ Aᴰ Bᴰ .UniversalElementᴰ.vertexᴰ)

      elim : (∀ e → Cᴰ.Hom[ gen e ][ obᴰ (Q.dom e) , obᴰ (Q.cod e) ])
        → GlobalSection Mᴰ.Cᴰ
      elim genᴰ .Section.F-obᴰ = obᴰ
      elim genᴰ .Section.F-homᴰ =
        elimHom (λ {A} {A'} f → Cᴰ.Hom[ f ][ obᴰ A , obᴰ A' ])
        genᴰ idᴰ ⋆ᴰ ⋆IdLᴰ ⋆IdRᴰ ⋆Assocᴰ
        ⊗ₕᴰ ⊗idᴰ ⊗⋆ᴰ αᴰ α⁻ᴰ α-natᴰ α⁻⋆αᴰ α⋆α⁻ᴰ λ⊗ᴰ λ⊗⁻ᴰ λ⊗-natᴰ λ⊗⁻⋆λ⊗ᴰ λ⊗⋆λ⊗⁻ᴰ
        ρ⊗ᴰ ρ⊗⁻ᴰ ρ⊗-natᴰ ρ⊗⁻⋆ρ⊗ᴰ ρ⊗⋆ρ⊗⁻ᴰ pentagonᴰ triangleᴰ
        evRᴰ lamRᴰ βRᴰ ηRᴰ evLᴰ lamLᴰ βLᴰ ηLᴰ isSetHomᴰ
      elim genᴰ .Section.F-idᴰ = refl
      elim genᴰ .Section.F-seqᴰ _ _ = refl

  module _ {ℓD ℓD'} (D : MonoidalCategory ℓD ℓD')
    (rightResidualsD : ∀ A
      → RightAdjoint (MonoidalCategory.─⊗─ D ∘F linj _ _ A))
    (leftResidualsD : ∀ A → RightAdjoint (MonoidalCategory.─⊗─ D ∘F rinj _ _ A))
    (↑D : B → MonoidalCategory.ob D)
    (let Wᴰ = WeakenM.weaken FreeMonoidalCategory D)
    (let ⊸ᴰ = weakenRightResiduals FreeCat monoidalOps D
                 rightResidualOps rightResidualsD)
    (let ⟜ᴰ = weakenLeftResiduals FreeCat monoidalOps D
                 leftResidualOps leftResidualsD) where

    recOb : Ob B → MonoidalCategory.ob D
    recOb = obᴰ Wᴰ ⊸ᴰ ⟜ᴰ ↑D

    rec : (∀ e → MonoidalCategory.C D [ recOb (Q.dom e) , recOb (Q.cod e) ])
      → Functor FreeCat (MonoidalCategory.C D)
    rec genD = introS⁻ (elim Wᴰ ⊸ᴰ ⟜ᴰ ↑D genD)
