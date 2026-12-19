{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Quiver.Base using (QuiverOver)
open import Cubical.Reflection.DataElim
open import Cubical.Categories.Category.Base using (Category)
open import Cubical.Categories.Functor.Base using (Functor; _⟅_⟆; _⟪_⟫)
open import Cubical.Categories.Limits.Cartesian.Base using
  (CartesianCategory; CartesianFunctor)
open import Cubical.Categories.Limits.CartesianClosed.Base using
  (CartesianClosedCategory)
open import Cubical.Categories.Limits.BiCartesianClosed.Base using
  (BiCartesianClosedCategory)
open import Cubical.Categories.Displayed.Section.Base using
  (Section; GlobalSection)
open import Cubical.Categories.Displayed.Limits.BiCartesianClosedV
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind using
  (GlobalSectionReindex→Section)
open import Cubical.Categories.Displayed.Instances.Reindex.CartesianClosed using
  (CCCⱽReindex)
open import Cubical.Categories.Displayed.Instances.Reindex.BiCartesianClosed
  using (BiCCCⱽReindex)
open import Cubical.Categories.Instances.Free.Connectives.Category
open import Cubical.Categories.Instances.Free.Connectives.Terminal
open import Cubical.Categories.Instances.Free.Connectives.Products
open import Cubical.Categories.Instances.Free.Connectives.Initial
open import Cubical.Categories.Instances.Free.Connectives.Coproducts
open import Cubical.Categories.Instances.Free.Connectives.Exponentials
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
open import Cubical.Categories.Limits.LocallyCartesianClosed using
  (SliceExponentials; DependentProducts)
open import Cubical.Categories.Presheaf.Representable using (UniversalElement)
open import Cubical.Categories.Limits.Terminal.More using (Initial')
open import Cubical.Categories.Limits.BinProduct.More using (BinCoProducts)
open import Cubical.Categories.Displayed.Instances.Weaken.Base using
  (weaken; introS⁻)
open import Cubical.Categories.Displayed.Instances.Weaken.UncurriedProperties
open import Cubical.Categories.Category.Base using (_[_,_])

infixr 5 _⇒_
infixr 6 _+_
infixr 7 _×_
infix 30 ↑_
infixl 15 _⋆_

private
  connectives = quote CategoryOps ∷ quote TerminalOps ∷ quote ProductOps
    ∷ quote InitialOps ∷ quote CoproductOps ∷ quote ExponentialOps ∷ []

unquoteDecl data Ob constructor ↑_ ⊤ _×_ ⊥ _+_ _⇒_ =
  generateOb connectives Ob (↑_ ∷ ⊤ ∷ _×_ ∷ ⊥ ∷ _+_ ∷ _⇒_ ∷ [])

unquoteDecl data Hom constructor
  gen id _⋆_ ⋆IdL ⋆IdR ⋆Assoc ! !η π₁ π₂ ⟨_,_⟩ ×β₁ ×β₂ ×η
  ¡ ¡η ι₁ ι₂ ⦅_,_⦆ +β₁ +β₂ +η eval lam ⇒β ⇒η isSetHom =
  generateHom connectives (quote Ob) Hom
    (gen ∷ id ∷ _⋆_ ∷ ⋆IdL ∷ ⋆IdR ∷ ⋆Assoc ∷ ! ∷ !η ∷ π₁ ∷ π₂ ∷ ⟨_,_⟩ ∷ ×β₁
      ∷ ×β₂ ∷ ×η
    ∷ ¡ ∷ ¡η ∷ ι₁ ∷ ι₂ ∷ ⦅_,_⦆ ∷ +β₁ ∷ +β₂ ∷ +η ∷ eval ∷ lam ∷ ⇒β ∷ ⇒η
      ∷ isSetHom ∷ [])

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

  exponentialOps : ExponentialOps _ _ (opsOf FreeCat) productOps
  exponentialOps = constructorsOf Ob Hom

  FreeCartesianCategory : CartesianCategory ℓ ℓ
  FreeCartesianCategory .CartesianCategory.C = FreeCat
  FreeCartesianCategory .CartesianCategory.term = terminal FreeCat terminalOps
  FreeCartesianCategory .CartesianCategory.bp = binProducts FreeCat productOps

  FreeBiCartesianClosedCategory : BiCartesianClosedCategory ℓ ℓ
  FreeBiCartesianClosedCategory .BiCartesianClosedCategory.CCC = record
    { CC = FreeCartesianCategory ; exps =
      exponentials FreeCat productOps exponentialOps }
  FreeBiCartesianClosedCategory .BiCartesianClosedCategory.sums =
    binCoProducts FreeCat coproductOps
  FreeBiCartesianClosedCategory .BiCartesianClosedCategory.init =
    initial FreeCat initialOps

  module _ {ℓᴰ ℓᴰ'}
    (Cᴰ : BiCartesianClosedCategoryᴰ FreeBiCartesianClosedCategory ℓᴰ ℓᴰ') where
    private
      module B = BiCartesianClosedCategoryᴰ Cᴰ
      module Cᴰ = B.Cᴰ
    open CategoryMethods Cᴰ.Cᴰ
    open TerminalMethods FreeCat terminalOps B.chosenReindCᴰ B.termᴰ
    open ProductMethods FreeCat productOps B.chosenReindCᴰ B.bpᴰ
    open InitialMethods FreeCat initialOps B.chosenReindCᴰ B.initᴰ
    open CoproductMethods FreeCat coproductOps B.chosenReindCᴰ B.bcpᴰ
    open ExponentialMethods FreeCat productOps exponentialOps B.chosenReindCᴰ
      B.bpᴰ B.expᴰ

    module _ (↑ᴰ : ∀ b → Cᴰ.ob[ ↑ b ]) where
      obᴰ : ∀ A → Cᴰ.ob[ A ]
      obᴰ = elimOb (λ A → Cᴰ.ob[ A ]) ↑ᴰ (B.termᴰ .fst)
        (λ _ Aᴰ _ Bᴰ → B.bpᴰ Aᴰ Bᴰ .fst)
        (B.initᴰ .fst) (λ _ Aᴰ _ Bᴰ → B.bcpᴰ Aᴰ Bᴰ .fst)
          (λ _ Aᴰ _ Bᴰ → B.expᴰ Aᴰ Bᴰ .fst)

      elim : (∀ e → Cᴰ.Hom[ gen e ][ obᴰ (Q.dom e) , obᴰ (Q.cod e) ])
        → GlobalSection Cᴰ.Cᴰ
      elim genᴰ .Section.F-obᴰ = obᴰ
      elim genᴰ .Section.F-homᴰ =
        elimHom (λ {A} {A'} f → Cᴰ.Hom[ f ][ obᴰ A , obᴰ A' ])
        genᴰ idᴰ ⋆ᴰ ⋆IdLᴰ ⋆IdRᴰ ⋆Assocᴰ !ᴰ !ηᴰ π₁ᴰ π₂ᴰ pairᴰ ×β₁ᴰ ×β₂ᴰ ×ηᴰ
        ¡ᴰ ¡ηᴰ ι₁ᴰ ι₂ᴰ caseᴰ +β₁ᴰ +β₂ᴰ +ηᴰ evalᴰ lamᴰ ⇒βᴰ ⇒ηᴰ isSetHomᴰ
      elim genᴰ .Section.F-idᴰ = refl
      elim genᴰ .Section.F-seqᴰ _ _ = refl

  elimLocalMotive : ∀ {ℓD ℓD' ℓᴰ ℓᴰ'} {D : CartesianCategory ℓD ℓD'}
    → CartesianFunctor FreeCartesianCategory (CartesianCategory.C D)
    → BiCartesianClosedCategoryⱽ D ℓᴰ ℓᴰ'
    → BiCartesianClosedCategoryᴰ FreeBiCartesianClosedCategory ℓᴰ ℓᴰ'
  elimLocalMotive F Dᴰ = BiCartesianClosedCategoryⱽ→BiCartesianClosedCategoryᴰ
    FreeBiCartesianClosedCategory (BiCCCⱽReindex Dᴰ F)

  module _ {ℓD ℓD' ℓᴰ ℓᴰ'} {D : CartesianCategory ℓD ℓD'}
    (F : CartesianFunctor FreeCartesianCategory (CartesianCategory.C D))
    (Dᴰ : BiCartesianClosedCategoryⱽ D ℓᴰ ℓᴰ')
    (let Fᴰ = elimLocalMotive F Dᴰ) where
    private
      module Dᴰ = BiCartesianClosedCategoryⱽ Dᴰ

    module _ (↑ᴰ : ∀ b → Dᴰ.Cᴰ.ob[ F .fst ⟅ ↑ b ⟆ ]) where
      elimLocal :
        (∀ e → Dᴰ.Cᴰ.Hom[ F .fst ⟪ gen e ⟫ ][ obᴰ Fᴰ ↑ᴰ (Q.dom e)
          , obᴰ Fᴰ ↑ᴰ (Q.cod e) ])
        → Section (F .fst) Dᴰ.Cᴰ
      elimLocal genᴰ =
        GlobalSectionReindex→Section Dᴰ.chosenReindCᴰ (F .fst) (elim Fᴰ ↑ᴰ genᴰ)

  module _ {ℓD ℓD'} (D : BiCartesianClosedCategory ℓD ℓD')
    (↑D : B → BiCartesianClosedCategory.ob D)
    (let Wᴰ = weakenBCCC FreeBiCartesianClosedCategory D) where

    recOb : Ob B → BiCartesianClosedCategory.ob D
    recOb = obᴰ Wᴰ ↑D

    rec : (∀ e
      → BiCartesianClosedCategory.C D [ recOb (Q.dom e) , recOb (Q.cod e) ])
      → Functor FreeCat (BiCartesianClosedCategory.C D)
    rec genD = introS⁻ (elim Wᴰ ↑D genD)

  module _ {ℓᴰ ℓᴰ'}
    (BCCCᴰ : BiCartesianClosedCategoryᴰ FreeBiCartesianClosedCategory ℓᴰ ℓᴰ')
    {ℓE ℓE' ℓEᴰ ℓEᴰ'} {E : Category ℓE ℓE'} {F : Functor FreeCat E}
      {Eᴰ : Categoryᴰ E ℓEᴰ ℓEᴰ'}
    (πᴰ : Functorᴰ F (BiCartesianClosedCategoryᴰ.Cᴰ BCCCᴰ) Eᴰ)
    (↑ᴰ : ∀ b → BiCartesianClosedCategoryᴰ.Cᴰ.ob[_] BCCCᴰ (↑ b)) where
    elimAlong : (∀ e → BiCartesianClosedCategoryᴰ.Cᴰ.Hom[_][_,_] BCCCᴰ (gen e)
        (obᴰ BCCCᴰ ↑ᴰ (Q.dom e)) (obᴰ BCCCᴰ ↑ᴰ (Q.cod e)))
      → Section F Eᴰ
    elimAlong genᴰ = compFunctorᴰGlobalSection πᴰ (elim BCCCᴰ ↑ᴰ genᴰ)

  module _ {ℓC ℓC' ℓE ℓE'} {C : Category ℓC ℓC'} (EC : CartesianCategory ℓE ℓE')
    (F : Functor C (CartesianCategory.C EC))
    (G : CartesianFunctor FreeCartesianCategory (CartesianCategory.C EC))
    {U : Functor (CartesianCategory.C EC) C} (adj : NaturalBijection._⊣_ F U)
    (pb : Pullbacks C) (exps : SliceExponentials C pb)
      (Π : DependentProducts C pb)
    (init : Initial' C) (cps : BinCoProducts C) where
    elimLocalCommaMotive : BiCartesianClosedCategoryᴰ
      FreeBiCartesianClosedCategory _ _
    elimLocalCommaMotive =
      elimLocalMotive G
        (BiCartesianClosedCategoryⱽComma EC F adj pb exps Π init cps)

    elimLocalComma :
      (↑ᴰ : ∀ b
        → BiCartesianClosedCategoryᴰ.Cᴰ.ob[_] elimLocalCommaMotive (↑ b))
      → (∀ e → BiCartesianClosedCategoryᴰ.Cᴰ.Hom[_][_,_] elimLocalCommaMotive
        (gen e)
          (obᴰ elimLocalCommaMotive ↑ᴰ (Q.dom e))
            (obᴰ elimLocalCommaMotive ↑ᴰ (Q.cod e)))
      → Section (G .fst) (∫Cᴰsl (Commaᴰ F Id))
    elimLocalComma =
      elimLocal G (BiCartesianClosedCategoryⱽComma EC F adj pb exps Π init cps)

  module _ {ℓD ℓD'} (D : BiCartesianClosedCategory ℓD ℓD')
    (↑D : B → BiCartesianClosedCategory.ob D) where
    recCF : (∀ e
      → BiCartesianClosedCategory.C D
        [ recOb D ↑D (Q.dom e) , recOb D ↑D (Q.cod e) ])
      → CartesianFunctor FreeCartesianCategory (BiCartesianClosedCategory.C D)
    recCF genD = rec D ↑D genD , λ c c' →
      BiCartesianClosedCategory.bp D
        (rec D ↑D genD .Functor.F-ob c , rec D ↑D genD .Functor.F-ob c')
        .UniversalElement.universal

mapOb : ∀ {ℓ ℓ'} {A : Type ℓ} {A' : Type ℓ'} → (A → A') → Ob A → Ob A'
mapOb f =
  elimOb (λ _ → Ob _) (λ a → ↑ f a) ⊤ (λ _ X _ Y → X × Y) ⊥ (λ _ X _ Y → X + Y)
    (λ _ X _ Y → X ⇒ Y)
