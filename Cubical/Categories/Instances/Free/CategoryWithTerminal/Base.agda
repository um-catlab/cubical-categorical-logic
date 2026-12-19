{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Instances.Free.CategoryWithTerminal.Base where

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
open import Cubical.Categories.Displayed.Instances.Weaken.Base using
  (weaken; introS⁻)
open import Cubical.Categories.Displayed.Instances.Weaken.ChosenReind using
  (weakenReind)
open import Cubical.Categories.Displayed.Instances.Weaken.UncurriedProperties
open import Cubical.Categories.Category.Base using (_[_,_])
open import Cubical.Categories.Instances.Free.Connectives.Category
open import Cubical.Categories.Instances.Free.Connectives.Terminal
open import Cubical.Categories.Limits.Terminal.More using (Terminal')
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
  using (Terminalᴰ; Terminalsⱽ; Terminalⱽ→ᴰ)
open import Cubical.Categories.Displayed.Instances.Reindex.Cartesian using
  (TerminalsⱽReindex)

infix 30 ↑_
infixl 15 _⋆_

private
  connectives = quote CategoryOps ∷ quote TerminalOps ∷ []

unquoteDecl data Ob constructor ↑_ ⊤ = generateOb connectives Ob (↑_ ∷ ⊤ ∷ [])

unquoteDecl data Hom constructor gen id _⋆_ ⋆IdL ⋆IdR ⋆Assoc ! !η isSetHom =
  generateHom connectives (quote Ob) Hom
    (gen ∷ id ∷ _⋆_ ∷ ⋆IdL ∷ ⋆IdR ∷ ⋆Assoc ∷ ! ∷ !η ∷ isSetHom ∷ [])

unquoteDecl elimOb = declareDataElim elimOb (quote Ob)
unquoteDecl elimHom = declareDataElim elimHom (quote Hom)

module _ {ℓ} (B : Type ℓ) (Q : QuiverOver (Ob B) ℓ) where
  private
    module Q = QuiverOver Q

  FreeCat : Category ℓ ℓ
  FreeCat = asCategory {Hom = Hom B Q} (constructorsOf Ob Hom) isSetHom

  terminalOps : TerminalOps _ _ (opsOf FreeCat)
  terminalOps = constructorsOf Ob Hom

  term : Terminal' FreeCat
  term = terminal FreeCat terminalOps

  module _ {ℓᴰ ℓᴰ'} (Cᴰ : ChosenReindCategoryᴰ FreeCat ℓᴰ ℓᴰ')
    (termᴰ : Terminalᴰ Cᴰ term)
    (↑ᴰ : ∀ b → ChosenReindNotation.ob[_] Cᴰ (↑ b)) where
    private
      module Cᴰ = ChosenReindNotation Cᴰ
    open CategoryMethods Cᴰ.Cᴰ
    open TerminalMethods FreeCat terminalOps Cᴰ termᴰ

    obᴰ : ∀ A → Cᴰ.ob[ A ]
    obᴰ = elimOb (λ A → Cᴰ.ob[ A ]) ↑ᴰ (termᴰ .fst)

    elim : (∀ e → Cᴰ.Hom[ gen e ][ obᴰ (Q.dom e) , obᴰ (Q.cod e) ])
      → GlobalSection Cᴰ.Cᴰ
    elim genᴰ .Section.F-obᴰ = obᴰ
    elim genᴰ .Section.F-homᴰ =
      elimHom (λ {A} {A'} f → Cᴰ.Hom[ f ][ obᴰ A , obᴰ A' ])
      genᴰ idᴰ ⋆ᴰ ⋆IdLᴰ ⋆IdRᴰ ⋆Assocᴰ !ᴰ !ηᴰ isSetHomᴰ
    elim genᴰ .Section.F-idᴰ = refl
    elim genᴰ .Section.F-seqᴰ _ _ = refl

  module _ {ℓD ℓD' ℓᴰ ℓᴰ'} {D : Category ℓD ℓD'} (F : Functor FreeCat D)
    (Dᴰ : ChosenReindCategoryᴰ D ℓᴰ ℓᴰ') (termⱽ : Terminalsⱽ Dᴰ)
    (↑ᴰ : ∀ b → ChosenReindNotation.ob[_] Dᴰ (F ⟅ ↑ b ⟆))
    (let Fᴰ = reindexChosenReind Dᴰ F)
    (let termᴰ = Terminalⱽ→ᴰ Fᴰ term (TerminalsⱽReindex Dᴰ F termⱽ _)) where
    private
      module Dᴰ = ChosenReindNotation Dᴰ

    elimLocal :
      (∀ e → Dᴰ.Hom[ F ⟪ gen e ⟫ ][ obᴰ Fᴰ termᴰ ↑ᴰ (Q.dom e)
        , obᴰ Fᴰ termᴰ ↑ᴰ (Q.cod e) ])
      → Section F Dᴰ.Cᴰ
    elimLocal genᴰ = GlobalSectionReindex→Section Dᴰ F (elim Fᴰ termᴰ ↑ᴰ genᴰ)

  module _ {ℓD ℓD'} (D : Category ℓD ℓD') (termD : Terminal' D)
    (↑D : B → Category.ob D)
    (let termᴰ = termWeaken term termD) where

    recOb : Ob B → Category.ob D
    recOb = obᴰ (weakenReind FreeCat D) termᴰ ↑D

    rec : (∀ e → D [ recOb (Q.dom e) , recOb (Q.cod e) ]) → Functor FreeCat D
    rec genD = introS⁻ (elim (weakenReind FreeCat D) termᴰ ↑D genD)
