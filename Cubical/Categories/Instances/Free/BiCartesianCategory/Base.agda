{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Instances.Free.BiCartesianCategory.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Quiver.Base using (QuiverOver)
open import Cubical.Reflection.DataElim
open import Cubical.Categories.Category.Base using (Category)
open import Cubical.Categories.Functor.Base using (Functor; _⟅_⟆; _⟪_⟫)
open import Cubical.Categories.Displayed.Base using (Categoryᴰ)
open import Cubical.Categories.Displayed.Section.Base
  using (Section; GlobalSection)
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
  using (reindexChosenReind; GlobalSectionReindex→Section)
open import Cubical.Categories.Instances.Free.Generate
open import Cubical.Categories.Displayed.Instances.Weaken.Base
  using (weaken; introS⁻)
open import Cubical.Categories.Displayed.Instances.Weaken.UncurriedProperties
open import Cubical.Categories.Category.Base using (_[_,_])
open import Cubical.Categories.Instances.Free.Connectives.Category
open import Cubical.Categories.Instances.Free.Connectives.Terminal
open import Cubical.Categories.Instances.Free.Connectives.Products
open import Cubical.Categories.Instances.Free.Connectives.Initial
open import Cubical.Categories.Instances.Free.Connectives.Coproducts
open import Cubical.Categories.Category.Base using (_^op)
open import Cubical.Categories.Limits.Cartesian.Base using (CartesianCategory)
open import Cubical.Categories.Limits.Terminal.More using (Initial')
open import Cubical.Categories.Limits.BinProduct.More using (BinCoProducts)
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
  using (isFibration)
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
  using (Initialᴰ; BinCoProductsᴰ; Initialsⱽ; BinCoProductsⱽ)
open import Cubical.Categories.Displayed.Instances.Reindex.Cartesian
open import Cubical.Categories.Displayed.Instances.Reindex.Fibration
  using (isFibrationReindex)
open import Cubical.Categories.Displayed.Instances.Reindex.BiCartesianClosed
  using (isOpFibrationReindex)

infixr 6 _+_
infixr 7 _×_
infix 30 ↑_
infixl 15 _⋆_

private
  connectives = quote CategoryOps ∷ quote TerminalOps ∷ quote ProductOps
    ∷ quote InitialOps ∷ quote CoproductOps ∷ []

unquoteDecl data Ob constructor ↑_ ⊤ _×_ ⊥ _+_ =
  generateOb connectives Ob (↑_ ∷ ⊤ ∷ _×_ ∷ ⊥ ∷ _+_ ∷ [])

unquoteDecl data Hom constructor
  gen id _⋆_ ⋆IdL ⋆IdR ⋆Assoc ! !η π₁ π₂ ⟨_,_⟩ ×β₁ ×β₂ ×η
  ¡ ¡η ι₁ ι₂ ⦅_,_⦆ +β₁ +β₂ +η isSetHom =
  generateHom connectives (quote Ob) Hom
    (gen ∷ id ∷ _⋆_ ∷ ⋆IdL ∷ ⋆IdR ∷ ⋆Assoc ∷ ! ∷ !η ∷ π₁ ∷ π₂ ∷ ⟨_,_⟩
    ∷ ×β₁ ∷ ×β₂ ∷ ×η
    ∷ ¡ ∷ ¡η ∷ ι₁ ∷ ι₂ ∷ ⦅_,_⦆ ∷ +β₁ ∷ +β₂ ∷ +η ∷ isSetHom ∷ [])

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

  initialOps : InitialOps _ _ (opsOf FreeCat)
  initialOps = constructorsOf Ob Hom

  coproductOps : CoproductOps _ _ (opsOf FreeCat)
  coproductOps = constructorsOf Ob Hom

  FreeCartesianCategory : CartesianCategory ℓ ℓ
  FreeCartesianCategory .CartesianCategory.C = FreeCat
  FreeCartesianCategory .CartesianCategory.term = terminal FreeCat terminalOps
  FreeCartesianCategory .CartesianCategory.bp = binProducts FreeCat productOps

  init : Initial' FreeCat
  init = initial FreeCat initialOps

  sums : BinCoProducts FreeCat
  sums = binCoProducts FreeCat coproductOps

  FreeCartesianCategory^op : CartesianCategory ℓ ℓ
  FreeCartesianCategory^op .CartesianCategory.C = FreeCat ^op
  FreeCartesianCategory^op .CartesianCategory.term = init
  FreeCartesianCategory^op .CartesianCategory.bp = sums

  module _ {ℓᴰ ℓᴰ'} (CCᴰ : CartesianCategoryᴰ FreeCartesianCategory ℓᴰ ℓᴰ')
    (initᴰ : Initialᴰ (CartesianCategoryᴰ.chosenReindCᴰ CCᴰ) init)
    (bcpᴰ : BinCoProductsᴰ (CartesianCategoryᴰ.chosenReindCᴰ CCᴰ) sums) where
    private
      module CCᴰ = CartesianCategoryᴰ CCᴰ
      module Cᴰ = CCᴰ.Cᴰ
    open CategoryMethods Cᴰ.Cᴰ
    open TerminalMethods FreeCat terminalOps CCᴰ.chosenReindCᴰ CCᴰ.termᴰ
    open ProductMethods FreeCat productOps CCᴰ.chosenReindCᴰ CCᴰ.bpᴰ
    open InitialMethods FreeCat initialOps CCᴰ.chosenReindCᴰ initᴰ
    open CoproductMethods FreeCat coproductOps CCᴰ.chosenReindCᴰ bcpᴰ

    module _ (↑ᴰ : ∀ b → Cᴰ.ob[ ↑ b ]) where
      obᴰ : ∀ A → Cᴰ.ob[ A ]
      obᴰ = elimOb (λ A → Cᴰ.ob[ A ]) ↑ᴰ (CartesianCategoryᴰ.termᴰ CCᴰ .fst)
        (λ _ Aᴰ _ Bᴰ → CartesianCategoryᴰ.bpᴰ CCᴰ Aᴰ Bᴰ .fst) (initᴰ .fst)
        (λ _ Aᴰ _ Bᴰ → bcpᴰ Aᴰ Bᴰ .fst)

      elim : (∀ e → Cᴰ.Hom[ gen e ][ obᴰ (Q.dom e) , obᴰ (Q.cod e) ])
        → GlobalSection Cᴰ.Cᴰ
      elim genᴰ .Section.F-obᴰ = obᴰ
      elim genᴰ .Section.F-homᴰ =
        elimHom (λ {A} {A'} f → Cᴰ.Hom[ f ][ obᴰ A , obᴰ A' ])
        genᴰ idᴰ ⋆ᴰ ⋆IdLᴰ ⋆IdRᴰ ⋆Assocᴰ !ᴰ !ηᴰ π₁ᴰ π₂ᴰ pairᴰ ×β₁ᴰ ×β₂ᴰ ×ηᴰ
        ¡ᴰ ¡ηᴰ ι₁ᴰ ι₂ᴰ caseᴰ +β₁ᴰ +β₂ᴰ +ηᴰ isSetHomᴰ
      elim genᴰ .Section.F-idᴰ = refl
      elim genᴰ .Section.F-seqᴰ _ _ = refl

  elimLocalMotive : ∀ {ℓD ℓD' ℓᴰ ℓᴰ'} {D : Category ℓD ℓD'}
    → Functor FreeCat D → CartesianCategoryⱽ D ℓᴰ ℓᴰ'
    → CartesianCategoryᴰ FreeCartesianCategory ℓᴰ ℓᴰ'
  elimLocalMotive F Dᴰ =
    CartesianCategoryⱽ→CartesianCategoryᴰ FreeCartesianCategory
      (CartesianCategoryⱽReindex Dᴰ F)

  elimLocalMotive^op : ∀ {ℓD ℓD' ℓᴰ ℓᴰ'} {D : Category ℓD ℓD'}
    (F : Functor FreeCat D) (Dᴰ : CartesianCategoryⱽ D ℓᴰ ℓᴰ')
    → Initialsⱽ (CartesianCategoryⱽ.chosenReindCᴰ Dᴰ)
    → BinCoProductsⱽ (CartesianCategoryⱽ.chosenReindCᴰ Dᴰ)
    → isFibration (ChosenReind^op (CartesianCategoryⱽ.chosenReindCᴰ Dᴰ))
    → CartesianCategoryᴰ FreeCartesianCategory^op ℓᴰ ℓᴰ'
  elimLocalMotive^op F Dᴰ initⱽ bcpⱽ opfib =
    let Rᴰ = CartesianCategoryⱽ.chosenReindCᴰ Dᴰ in
    CartesianCategoryⱽ→CartesianCategoryᴰ FreeCartesianCategory^op
      (cartesiancategoryⱽ (ChosenReind^op (reindexChosenReind Rᴰ F))
        (λ x → reindexInitialⱽ Rᴰ F x (initⱽ (F ⟅ x ⟆)))
        (λ xᴰ yᴰ → reindexBinCoProductⱽ Rᴰ F xᴰ yᴰ (bcpⱽ xᴰ yᴰ))
        (isOpFibrationReindex Rᴰ F opfib))

  module _ {ℓD ℓD' ℓᴰ ℓᴰ'} {D : Category ℓD ℓD'} (F : Functor FreeCat D)
    (Dᴰ : CartesianCategoryⱽ D ℓᴰ ℓᴰ')
    (initⱽ : Initialsⱽ (CartesianCategoryⱽ.chosenReindCᴰ Dᴰ))
    (bcpⱽ : BinCoProductsⱽ (CartesianCategoryⱽ.chosenReindCᴰ Dᴰ))
    (opfib : isFibration (ChosenReind^op (CartesianCategoryⱽ.chosenReindCᴰ Dᴰ)))
    (let Fᴰ = elimLocalMotive F Dᴰ)
    (let Fᴰ^op = elimLocalMotive^op F Dᴰ initⱽ bcpⱽ opfib)
    (let initᴰ = CartesianCategoryᴰ.termᴰ Fᴰ^op)
    (let bcpᴰ = CartesianCategoryᴰ.bpᴰ Fᴰ^op) where
    private
      module Dᴰ = CartesianCategoryⱽ Dᴰ

    module _ (↑ᴰ : ∀ b → Dᴰ.Cᴰ.ob[ F ⟅ ↑ b ⟆ ]) where
      elimLocal : (∀ e → Dᴰ.Cᴰ.Hom[ F ⟪ gen e ⟫ ][
            obᴰ Fᴰ initᴰ bcpᴰ ↑ᴰ (Q.dom e)
          , obᴰ Fᴰ initᴰ bcpᴰ ↑ᴰ (Q.cod e) ])
        → Section F Dᴰ.Cᴰ
      elimLocal genᴰ = GlobalSectionReindex→Section Dᴰ.chosenReindCᴰ F
        (elim Fᴰ initᴰ bcpᴰ ↑ᴰ genᴰ)

  module _ {ℓD ℓD'} (D : CartesianCategory ℓD ℓD')
    (initD : Initial' (CartesianCategory.C D))
    (sumsD : BinCoProducts (CartesianCategory.C D))
    (↑D : B → CartesianCategory.ob D)
    (let Wᴰ = weakenCartesianCategory FreeCartesianCategory D)
    (let initᴰ = termWeaken init initD)
    (let bcpᴰ = binprodWeaken sums sumsD) where

    recOb : Ob B → CartesianCategory.ob D
    recOb = obᴰ Wᴰ initᴰ bcpᴰ ↑D

    rec : (∀ e → CartesianCategory.C D [ recOb (Q.dom e) , recOb (Q.cod e) ])
      → Functor FreeCat (CartesianCategory.C D)
    rec genD = introS⁻ (elim Wᴰ initᴰ bcpᴰ ↑D genD)
