{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Instances.Free.CartesianCategory.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Quiver.Base using (QuiverOver)
open import Cubical.Reflection.DataElim
open import Cubical.Categories.Category.Base using (Category)
open import Cubical.Categories.Functor.Base using (Functor; _⟅_⟆; _⟪_⟫)
open import Cubical.Categories.Limits.Cartesian.Base using (CartesianCategory)
open import Cubical.Categories.Displayed.Section.Base using
  (Section; GlobalSection)
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.Cartesian
open import Cubical.Categories.Instances.Free.Connectives.Category
open import Cubical.Categories.Instances.Free.Connectives.Terminal
open import Cubical.Categories.Instances.Free.Connectives.Products
open import Cubical.Categories.Instances.Free.Generate
open import Cubical.Categories.Displayed.Functor using (Functorᴰ)
open import Cubical.Categories.Displayed.Base using (Categoryᴰ)
open import Cubical.Categories.Displayed.Section.Base using
  (compFunctorᴰGlobalSection)
open import Cubical.Categories.Displayed.Instances.Comma.Base using (Commaᴰ)
open import Cubical.Categories.Displayed.Instances.Comma.Properties
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryL using
  (∫Cᴰsl)
open import Cubical.Categories.Functor.Base using (Id)
open import Cubical.Categories.Adjoint using (module NaturalBijection)
open import Cubical.Categories.Limits.Pullback.Alt using (Pullbacks)
open import Cubical.Categories.Limits.Cartesian.Base using (CartesianFunctor)
open import Cubical.Categories.Presheaf.Representable using (UniversalElement)
open import Cubical.Categories.Displayed.Instances.Weaken.Base using
  (weaken; introS⁻)
open import Cubical.Categories.Displayed.Instances.Weaken.UncurriedProperties
open import Cubical.Categories.Category.Base using (_[_,_])

infixr 7 _×_
infix 30 ↑_
infixl 15 _⋆_

private
  connectives = quote CategoryOps ∷ quote TerminalOps ∷ quote ProductOps ∷ []

unquoteDecl data Ob constructor ↑_ ⊤ _×_ =
  generateOb connectives Ob (↑_ ∷ ⊤ ∷ _×_ ∷ [])

unquoteDecl data Hom constructor
  gen id _⋆_ ⋆IdL ⋆IdR ⋆Assoc ! !η π₁ π₂ ⟨_,_⟩ ×β₁ ×β₂ ×η isSetHom =
  generateHom connectives (quote Ob) Hom
    (gen ∷ id ∷ _⋆_ ∷ ⋆IdL ∷ ⋆IdR ∷ ⋆Assoc ∷ ! ∷ !η
    ∷ π₁ ∷ π₂ ∷ ⟨_,_⟩ ∷ ×β₁ ∷ ×β₂ ∷ ×η ∷ isSetHom ∷ [])

unquoteDecl elimOb = declareDataElim elimOb (quote Ob)
unquoteDecl elimHom = declareDataElim elimHom (quote Hom)

module _ {ℓ} (B : Type ℓ) (Q : QuiverOver (Ob B) ℓ) where
  private
    module Q = QuiverOver Q

  FreeCat : Category ℓ ℓ
  FreeCat = asCategory {Hom = Hom B Q} (constructorsOf Ob Hom) isSetHom

  terminalOps : TerminalOps _ _ (opsOf FreeCat)
  terminalOps = constructorsOf Ob Hom

  productOps : ProductOps _ _ (opsOf FreeCat)
  productOps = constructorsOf Ob Hom

  FreeCartesianCategory : CartesianCategory ℓ ℓ
  FreeCartesianCategory .CartesianCategory.C = FreeCat
  FreeCartesianCategory .CartesianCategory.term = terminal FreeCat terminalOps
  FreeCartesianCategory .CartesianCategory.bp = binProducts FreeCat productOps

  module _ {ℓᴰ ℓᴰ'}
    (CCᴰ : CartesianCategoryᴰ FreeCartesianCategory ℓᴰ ℓᴰ') where
    private
      module CCᴰ = CartesianCategoryᴰ CCᴰ
      module Cᴰ = CCᴰ.Cᴰ
    open CategoryMethods Cᴰ.Cᴰ
    open TerminalMethods FreeCat terminalOps CCᴰ.chosenReindCᴰ CCᴰ.termᴰ
    open ProductMethods FreeCat productOps CCᴰ.chosenReindCᴰ CCᴰ.bpᴰ

    module _ (↑ᴰ : ∀ b → Cᴰ.ob[ ↑ b ]) where

      obᴰ : ∀ A → Cᴰ.ob[ A ]
      obᴰ = elimOb (λ A → Cᴰ.ob[ A ]) ↑ᴰ (CartesianCategoryᴰ.termᴰ CCᴰ .fst)
        λ _ Aᴰ _ Bᴰ → CartesianCategoryᴰ.bpᴰ CCᴰ Aᴰ Bᴰ .fst

      elim : (∀ e → Cᴰ.Hom[ gen e ][ obᴰ (Q.dom e) , obᴰ (Q.cod e) ])
        → GlobalSection Cᴰ.Cᴰ
      elim genᴰ .Section.F-obᴰ = obᴰ
      elim genᴰ .Section.F-homᴰ =
        elimHom (λ {A} {A'} f → Cᴰ.Hom[ f ][ obᴰ A , obᴰ A' ])
        genᴰ idᴰ ⋆ᴰ ⋆IdLᴰ ⋆IdRᴰ ⋆Assocᴰ !ᴰ !ηᴰ π₁ᴰ π₂ᴰ pairᴰ ×β₁ᴰ ×β₂ᴰ ×ηᴰ
          isSetHomᴰ
      elim genᴰ .Section.F-idᴰ = refl
      elim genᴰ .Section.F-seqᴰ _ _ = refl

  elimLocalMotive : ∀ {ℓD ℓD' ℓᴰ ℓᴰ'} {D : Category ℓD ℓD'}
    → Functor FreeCat D → CartesianCategoryⱽ D ℓᴰ ℓᴰ'
    → CartesianCategoryᴰ FreeCartesianCategory ℓᴰ ℓᴰ'
  elimLocalMotive F Dᴰ =
    CartesianCategoryⱽ→CartesianCategoryᴰ FreeCartesianCategory
      (CartesianCategoryⱽReindex Dᴰ F)

  module _ {ℓD ℓD' ℓᴰ ℓᴰ'} {D : Category ℓD ℓD'} (F : Functor FreeCat D)
    (Dᴰ : CartesianCategoryⱽ D ℓᴰ ℓᴰ')
    (let Fᴰ = elimLocalMotive F Dᴰ) where
    private
      module Dᴰ = CartesianCategoryⱽ Dᴰ

    module _ (↑ᴰ : ∀ b → Dᴰ.Cᴰ.ob[ F ⟅ ↑ b ⟆ ]) where
      elimLocal :
        (∀ e → Dᴰ.Cᴰ.Hom[ F ⟪ gen e ⟫ ][ obᴰ Fᴰ ↑ᴰ (Q.dom e)
          , obᴰ Fᴰ ↑ᴰ (Q.cod e) ])
        → Section F Dᴰ.Cᴰ
      elimLocal genᴰ =
        GlobalSectionReindex→Section Dᴰ.chosenReindCᴰ F (elim Fᴰ ↑ᴰ genᴰ)

  module _ {ℓD ℓD'} (D : CartesianCategory ℓD ℓD')
    (↑D : B → CartesianCategory.ob D) where
    recOb : Ob B → CartesianCategory.ob D
    recOb = obᴰ (weakenCartesianCategory FreeCartesianCategory D) ↑D

    rec : (∀ e → CartesianCategory.C D [ recOb (Q.dom e) , recOb (Q.cod e) ])
      → Functor FreeCat (CartesianCategory.C D)
    rec genD =
      introS⁻ (elim (weakenCartesianCategory FreeCartesianCategory D) ↑D genD)

  module _ {ℓᴰ ℓᴰ'} (CCᴰ : CartesianCategoryᴰ FreeCartesianCategory ℓᴰ ℓᴰ')
    {ℓE ℓE' ℓEᴰ ℓEᴰ'} {E : Category ℓE ℓE'} {F : Functor FreeCat E}
      {Eᴰ : Categoryᴰ E ℓEᴰ ℓEᴰ'}
    (πᴰ : Functorᴰ F (CartesianCategoryᴰ.Cᴰ CCᴰ) Eᴰ)
    (↑ᴰ : ∀ b → CartesianCategoryᴰ.Cᴰ.ob[_] CCᴰ (↑ b)) where
    elimAlong : (∀ e → CartesianCategoryᴰ.Cᴰ.Hom[_][_,_] CCᴰ (gen e)
        (obᴰ CCᴰ ↑ᴰ (Q.dom e)) (obᴰ CCᴰ ↑ᴰ (Q.cod e)))
      → Section F Eᴰ
    elimAlong genᴰ = compFunctorᴰGlobalSection πᴰ (elim CCᴰ ↑ᴰ genᴰ)

  module _ {ℓC ℓC' ℓE ℓE'} {C : Category ℓC ℓC'} {E : Category ℓE ℓE'}
    (F : Functor C E) (G : Functor FreeCat E)
    {U : Functor E C} (adj : NaturalBijection._⊣_ F U) (pb : Pullbacks C) where
    elimLocalCommaMotive : CartesianCategoryᴰ FreeCartesianCategory _ _
    elimLocalCommaMotive =
      CartesianCategoryⱽ→CartesianCategoryᴰ FreeCartesianCategory
      (CartesianCategoryⱽComma F G adj pb)

    elimLocalComma :
      (↑ᴰ : ∀ b → CartesianCategoryᴰ.Cᴰ.ob[_] elimLocalCommaMotive (↑ b))
      → (∀ e → CartesianCategoryᴰ.Cᴰ.Hom[_][_,_] elimLocalCommaMotive (gen e)
          (obᴰ elimLocalCommaMotive ↑ᴰ (Q.dom e))
            (obᴰ elimLocalCommaMotive ↑ᴰ (Q.cod e)))
      → Section G (∫Cᴰsl (Commaᴰ F Id))
    elimLocalComma = elimAlong elimLocalCommaMotive (CommaLegπ F G)

  module _ {ℓD ℓD'} (D : CartesianCategory ℓD ℓD')
    (↑D : B → CartesianCategory.ob D) where
    recCartesian :
      (∀ e → CartesianCategory.C D
        [ recOb D ↑D (Q.dom e) , recOb D ↑D (Q.cod e) ])
      → CartesianFunctor FreeCartesianCategory (CartesianCategory.C D)
    recCartesian genD = rec D ↑D genD , λ c c' →
      CartesianCategory.bp D
        (rec D ↑D genD .Functor.F-ob c , rec D ↑D genD .Functor.F-ob c')
        .UniversalElement.universal
