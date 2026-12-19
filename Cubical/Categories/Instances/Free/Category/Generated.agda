{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Instances.Free.Category.Generated where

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
open import Cubical.Categories.Instances.BinProduct as BP using ()
open import Cubical.Categories.Displayed.Instances.Path using
  (PathC; PathReflection)
open import Cubical.Categories.Displayed.Functor using (Functorᴰ)
open import Cubical.Categories.Displayed.Section.Base using
  (compFunctorᴰGlobalSection)
open import Cubical.Categories.Displayed.Instances.Comma.Base using (Commaᴰ)
open import Cubical.Categories.Displayed.Instances.Comma.Properties
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryL using
  (∫Cᴰsl)
open import Cubical.Categories.Functor.Base using (Id)
open import Cubical.Categories.Displayed.Instances.Weaken.Base using
  (weaken; introS⁻)
open import Cubical.Categories.Category.Base using (_[_,_])
open import Cubical.Categories.Instances.Free.Connectives.Category

infixl 15 _⋆_

private
  connectives = quote CategoryOps ∷ []

Ob : ∀ {ℓ} → Type ℓ → Type ℓ
Ob B = B

unquoteDecl data Hom constructor gen id _⋆_ ⋆IdL ⋆IdR ⋆Assoc isSetHom =
  generateHom connectives (quote Ob) Hom
    (gen ∷ id ∷ _⋆_ ∷ ⋆IdL ∷ ⋆IdR ∷ ⋆Assoc ∷ isSetHom ∷ [])

unquoteDecl elimHom = declareDataElim elimHom (quote Hom)

module _ {ℓ} (B : Type ℓ) (Q : QuiverOver (Ob B) ℓ) where
  private
    module Q = QuiverOver Q

  FreeCat : Category ℓ ℓ
  FreeCat = asCategory {Hom = Hom B Q} (constructorsOf Ob Hom) isSetHom

  module _ {ℓᴰ ℓᴰ'} (Cᴰ : Categoryᴰ FreeCat ℓᴰ ℓᴰ')
    (↑ᴰ : ∀ b → Categoryᴰ.ob[_] Cᴰ b) where
    private
      module Cᴰ = Categoryᴰ Cᴰ
    open CategoryMethods Cᴰ

    obᴰ : ∀ A → Cᴰ.ob[ A ]
    obᴰ = ↑ᴰ

    elim : (∀ e → Cᴰ.Hom[ gen e ][ obᴰ (Q.dom e) , obᴰ (Q.cod e) ])
      → GlobalSection Cᴰ
    elim genᴰ .Section.F-obᴰ = obᴰ
    elim genᴰ .Section.F-homᴰ =
      elimHom (λ {A} {A'} f → Cᴰ.Hom[ f ][ obᴰ A , obᴰ A' ])
      genᴰ idᴰ ⋆ᴰ ⋆IdLᴰ ⋆IdRᴰ ⋆Assocᴰ isSetHomᴰ
    elim genᴰ .Section.F-idᴰ = refl
    elim genᴰ .Section.F-seqᴰ _ _ = refl

  module _ {ℓD ℓD' ℓᴰ ℓᴰ'} {D : Category ℓD ℓD'} (F : Functor FreeCat D)
    (Dᴰ : ChosenReindCategoryᴰ D ℓᴰ ℓᴰ')
    (↑ᴰ : ∀ b → ChosenReindNotation.ob[_] Dᴰ (F ⟅ b ⟆))
    (let Fᴰ = ChosenReindCategoryᴰ.Cᴰ (reindexChosenReind Dᴰ F)) where
    private
      module Dᴰ = ChosenReindNotation Dᴰ

    elimLocal :
      (∀ e → Dᴰ.Hom[ F ⟪ gen e ⟫ ][ obᴰ Fᴰ ↑ᴰ (Q.dom e) , obᴰ Fᴰ ↑ᴰ (Q.cod e) ])
      → Section F Dᴰ.Cᴰ
    elimLocal genᴰ = GlobalSectionReindex→Section Dᴰ F (elim Fᴰ ↑ᴰ genᴰ)

  module _ {ℓD ℓD'} (D : Category ℓD ℓD') (↑D : B → Category.ob D) where
    recOb : Ob B → Category.ob D
    recOb = obᴰ (weaken FreeCat D) ↑D

    rec : (∀ e → D [ recOb (Q.dom e) , recOb (Q.cod e) ]) → Functor FreeCat D
    rec genD = introS⁻ (elim (weaken FreeCat D) ↑D genD)

  module _ {ℓᴰ ℓᴰ'} (Cᴰ : Categoryᴰ FreeCat ℓᴰ ℓᴰ')
    {ℓE ℓE' ℓEᴰ ℓEᴰ'} {E : Category ℓE ℓE'} {F : Functor FreeCat E}
      {Eᴰ : Categoryᴰ E ℓEᴰ ℓEᴰ'}
    (πᴰ : Functorᴰ F Cᴰ Eᴰ) (↑ᴰ : ∀ b → Categoryᴰ.ob[_] Cᴰ b) where
    elimAlong :
      (∀ e → Categoryᴰ.Hom[_][_,_] Cᴰ (gen e) (obᴰ Cᴰ ↑ᴰ (Q.dom e))
        (obᴰ Cᴰ ↑ᴰ (Q.cod e)))
      → Section F Eᴰ
    elimAlong genᴰ = compFunctorᴰGlobalSection πᴰ (elim Cᴰ ↑ᴰ genᴰ)

  module _ {ℓC ℓC' ℓE ℓE'} {C : Category ℓC ℓC'} {E : Category ℓE ℓE'}
    (F : Functor C E) (G : Functor FreeCat E) where
    elimLocalComma : (↑ᴰ : ∀ b → Categoryᴰ.ob[_] (∫Cᴰsl (Commaᴰ F G)) b)
      → (∀ e → Categoryᴰ.Hom[_][_,_] (∫Cᴰsl (Commaᴰ F G)) (gen e)
          (obᴰ (∫Cᴰsl (Commaᴰ F G)) ↑ᴰ (Q.dom e))
            (obᴰ (∫Cᴰsl (Commaᴰ F G)) ↑ᴰ (Q.cod e)))
      → Section G (∫Cᴰsl (Commaᴰ F Id))
    elimLocalComma = elimAlong (∫Cᴰsl (Commaᴰ F G)) (CommaLegπ F G)

  module _ {ℓC ℓC'} {C : Category ℓC ℓC'} (F G : Functor FreeCat C)
    (agree-ob : ∀ b → Categoryᴰ.ob[_] (PathC C) ((F BP.,F G) ⟅ b ⟆))
    (agree-hom : ∀ e → Categoryᴰ.Hom[_][_,_] (PathC C) ((F BP.,F G) ⟪ gen e ⟫)
      (agree-ob (Q.dom e)) (agree-ob (Q.cod e))) where
    FreeCatFunctor≡ : F ≡ G
    FreeCatFunctor≡ = PathReflection
      (elimLocal (F BP.,F G) (TransportReind (PathC C)) agree-ob agree-hom)
