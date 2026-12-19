{-
  Lambda-calculus as a QIT

  Based on "category with display objects" variant of SCwF: a category with display objects is a category with a type of "display objects" which are a type of codes for objects of the category such that the category is closed under products with display objects.

  The idea is that the objects of the category are contexts and the display objects are types. Each type A can be interpreted as a singleton context x: A
  A terminal object represents the empty context.
  Product Γ × A is the context extension Γ ,x: A

  Terms and substitutions are unified into one sort, with the lambda terms being the substitutions with output x: A.
-}
{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Instances.Free.Lambda.ArrowOnly where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv.Dependent
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.HLevels.More
open import Cubical.Foundations.More

import Cubical.Data.Equality as Eq
open import Cubical.Data.Unit
open import Cubical.Data.Sigma hiding (_×_)

open import Cubical.HITs.SetQuotients as Quo hiding (elim)

open import Cubical.Categories.Instances.Quotient using (QuotientCategory)
import Cubical.Categories.Instances.Quotient as CatQuotient
open import Cubical.Categories.Instances.Quotient.Descent

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Exponentials.Small
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Constructions.BinProduct
open import Cubical.Categories.Presheaf.Constructions.Exponential
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Presheaf.Constructions.Unit
open import Cubical.Categories.Presheaf.More
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More

open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.CartesianClosed.Base

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Instances.Reindex.Eq
open import Cubical.Categories.Displayed.Instances.Reindex.Cartesian
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.Exponential
open import Cubical.Categories.Displayed.Instances.Reindex.Fibration
open import Cubical.Categories.Displayed.Instances.Reindex.UniversalQuantifier
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.More
open import Cubical.Categories.Displayed.Section
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.ExponentialD
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.ExponentialV->D

private
  variable
    ℓ ℓ' ℓ'' ℓD ℓD' ℓCᴰ ℓCᴰ' ℓDᴰ ℓDᴰ' : Level

open Category
open Functor
open Section
open PshIso
open PshHom
open UniversalElement

module Lambda⇒Ty (Base : Type ℓ) where
  data Ty : Type ℓ where
    ↑ : Base → Ty
    _[⇒]_ : Ty → Ty → Ty

  data Ctx : Type ℓ where
    [] : Ctx
    x: : Ty → Ctx
    _,x:_ : Ctx → Ty → Ctx

module Lambda⇒
       (Base : Type ℓ)
       (Constant : Lambda⇒Ty.Ty Base → Type ℓ')
       where
  open Lambda⇒Ty Base public
  data Tm : (Δ Γ : Ctx) → Type (ℓ-max ℓ ℓ') where
    idS  : ∀ {Γ} → Tm Γ Γ
    seqS : ∀ {Γ Δ Θ} (δ : Tm Γ Δ) (θ : Tm Δ Θ) → Tm Γ Θ
    seqAssoc : ∀ {Γ Δ Θ H} (γ : Tm H Γ)(δ : Tm Γ Δ)(θ : Tm Δ Θ)
      → seqS (seqS γ δ) θ ≡ seqS γ (seqS δ θ)
    seqIdL :  ∀ {Γ Δ} (δ : Tm Γ Δ)
      → seqS idS δ ≡ δ
    seqIdR :  ∀ {Γ Δ} (δ : Tm Γ Δ)
      → seqS δ idS ≡ δ
    isSetTm : ∀ {Γ Δ} → isSet (Tm Γ Δ)

    [] : ∀ {Γ} → Tm Γ []
    []η : ∀ {Γ} (δ : Tm Γ []) → δ ≡ []

    -- closed under products by types
    _,x=_ : ∀ {Δ Γ A} → Tm Δ Γ → Tm Δ (x: A) → Tm Δ (Γ ,x: A)
    wk : ∀ {Γ A} → Tm (Γ ,x: A) Γ
    var : ∀ {Γ A} → Tm (Γ ,x: A) (x: A)
    wkβ : ∀ {Δ Γ A}{γ : Tm Δ Γ}{M : Tm Δ (x: A)} → seqS (γ ,x= M) wk ≡ γ
    varβ : ∀ {Δ Γ A}{γ : Tm Δ Γ}{M : Tm Δ (x: A)} → seqS (γ ,x= M) var ≡ M
    ,x=η : ∀ {Δ Γ A} (γ,M : Tm Δ (Γ ,x: A)) → γ,M ≡ (seqS γ,M wk ,x= seqS γ,M var)

    -- function types
    [app] : ∀ {A B} → Tm (x: (A [⇒] B) ,x: A) (x: B)
    [λ]   : ∀ {Γ A B} → Tm (Γ ,x: A) (x: B) → Tm Γ (x: (A [⇒] B))
    ⇒η : ∀ {Γ A B} (M : Tm Γ (x: (A [⇒] B))) → M ≡ [λ] (seqS (seqS wk M ,x= var) [app])
    ⇒β : ∀ {Γ A B} (M : Tm (Γ ,x: A) (x: B)) → seqS (seqS wk ([λ] M) ,x= var) [app] ≡ M

    -- constants
    gen : ∀ {A} (f : Constant A) → Tm [] (x: A)

  [APP] : ∀ {Γ A B} → Tm Γ (x: (A [⇒] B)) → Tm Γ (x: A) → Tm Γ (x: B)
  [APP] M N = seqS (M ,x= N) [app]

  LAMBDA : Category ℓ (ℓ-max ℓ ℓ')
  LAMBDA .ob = Ctx
  LAMBDA .Hom[_,_] = Tm
  LAMBDA .id = idS
  LAMBDA ._⋆_ = seqS
  LAMBDA .⋆IdL = seqIdL
  LAMBDA .⋆IdR = seqIdR
  LAMBDA .⋆Assoc = seqAssoc
  LAMBDA .isSetHom = isSetTm
  module LAMBDA = Category LAMBDA

  TERMINALCTX : Terminal' LAMBDA
  TERMINALCTX .vertex = []
  TERMINALCTX .element = tt
  TERMINALCTX .universal Γ = isIsoToIsEquiv
    ((λ z → []) , ((λ _ → refl) , (λ γ⊤ → (sym $ []η _))))

  EXTENSION : ∀ A → BinProductsWith LAMBDA (x: A)
  EXTENSION A Γ .vertex = Γ ,x: A
  EXTENSION A Γ .element = wk , var
  EXTENSION A Γ .universal Δ = isIsoToIsEquiv
    ( (λ (γ , M) → γ ,x= M)
    , (λ (γ , M) → ≡-× wkβ varβ)
    , λ γ,M → sym $ ,x=η γ,M)

  EXPONENTIALS : ∀ A B → Exponential LAMBDA (x: A) (x: B) (EXTENSION A)
  EXPONENTIALS A B .vertex = x: (A [⇒] B)
  EXPONENTIALS A B .element = [app]
  EXPONENTIALS A B .universal Γ = isIsoToIsEquiv ( [λ] , ⇒β , (λ _ → sym $ ⇒η _))

  module _ (Cᴰ : ChosenReindCategoryᴰ LAMBDA ℓCᴰ ℓCᴰ')
    where
    private
      module Cᴰ = ChosenReindNotation Cᴰ
    module _
      (termᴰ : Terminalᴰ Cᴰ TERMINALCTX)
      (bpᴰ : ∀ {A} (Aᴰ : Cᴰ.ob[ x: A ]) → BinProductsWithᴰ Cᴰ (EXTENSION A) Aᴰ)
      (⇒ᴰ : ∀ {A B} (Aᴰ : Cᴰ.ob[ x: A ])(Bᴰ : Cᴰ.ob[ x: B ])
        → Exponentialᴰ Cᴰ (x: A , EXTENSION A) (Aᴰ , bpᴰ Aᴰ) Bᴰ (EXPONENTIALS A B))
      (ı : (A : Base) → Cᴰ.ob[ x: (↑ A) ]) where
      private
        module termᴰ = UniversalElementᴰNotation Cᴰ _ _ termᴰ
        module bpᴰ {Γ A}(Γᴰ : Cᴰ.ob[ Γ ])(Aᴰ : Cᴰ.ob[ x: A ]) = BinProductᴰNotation Cᴰ (EXTENSION A Γ) (bpᴰ Aᴰ Γᴰ)
        module ⇒ᴰ {A B} (Aᴰ : Cᴰ.ob[ x: A ])(Bᴰ : Cᴰ.ob[ x: B ]) = ExponentialᴰNotation (EXPONENTIALS A B) (⇒ᴰ Aᴰ Bᴰ)
        module EXTENSION {Γ : Ctx}{A : Ty} = BinProductNotation (EXTENSION A Γ)

      elimCtx : ∀ Γ → Cᴰ.ob[ Γ ]
      elimOb : ∀ A → Cᴰ.ob[ x: A ]
      elimCtx [] = termᴰ .fst
      elimCtx (x: A) = elimOb A
      elimCtx (Γ ,x: A) = bpᴰ (elimOb A) (elimCtx Γ) .fst

      elimOb (↑ X) = ı X
      elimOb (A [⇒] B) = ⇒ᴰ (elimOb A) (elimOb B) .fst

      module _ (ı-const : ∀ {A} (f : Constant A) → Cᴰ.Hom[ gen f ][ elimCtx [] , elimCtx (x: A) ]) where
        elimTm : ∀ {Δ Γ} → (M : Tm Δ Γ) → Cᴰ.Hom[ M ][ elimCtx Δ , elimCtx Γ ]
        elimTm idS = Cᴰ.idᴰ
        elimTm (seqS M N) = elimTm M Cᴰ.⋆ᴰ elimTm N
        elimTm (seqAssoc M M₁ M₂ i) = Cᴰ.⋆Assocᴰ (elimTm M) (elimTm M₁) (elimTm M₂) i
        elimTm (seqIdL M i) = Cᴰ.⋆IdLᴰ (elimTm M) i
        elimTm (seqIdR M i) = Cᴰ.⋆IdRᴰ (elimTm M) i
        elimTm (isSetTm M N p q i j) = isSetHomᴰ' Cᴰ.Cᴰ (elimTm M) (elimTm N)
          (cong elimTm p) (cong elimTm q) i j
        elimTm [] = termᴰ .snd .snd _ (elimCtx _) .isIsoOver.inv tt tt
        elimTm ([]η M i) = Cᴰ.rectify {e' = []η M} (termᴰ.ηᴰ (elimTm M)) i
        elimTm (γ ,x= M) = bpᴰ.introᴰ _ _ (elimTm γ , elimTm M)
        elimTm wk = bpᴰ.πᴰ₁ _ _
        elimTm var = bpᴰ.πᴰ₂ _ _
        elimTm (wkβ i) = Cᴰ.rectify {e' = wkβ} (bpᴰ.×βᴰ₁ _ _ (elimTm _) (elimTm _)) i
        elimTm (varβ i) = Cᴰ.rectify {e' = varβ} (bpᴰ.×βᴰ₂ _ _ (elimTm _) (elimTm _)) i
        elimTm (,x=η M i) = Cᴰ.rectify {e' = ,x=η M} (bpᴰ.×ηᴰ (elimCtx _) (elimOb _) (elimTm M)) i
        elimTm [app] = ⇒ᴰ.appᴰ (elimOb _) (elimOb _)
        elimTm ([λ] M) = ⇒ᴰ.λᴰ _ _ (elimTm M)
        elimTm (⇒β M i) = Cᴰ.rectify {e' = ⇒β M} (Cᴰ.≡out $ ⇒ᴰ.⇒βᴰ _ _ (elimTm M)) i
        elimTm (⇒η M i) = Cᴰ.rectify {e' = ⇒η M} (Cᴰ.≡out $ ⇒ᴰ.⇒ηᴰ _ _ (elimTm M)) i
        elimTm (gen f) = ı-const f

        elim : GlobalSection Cᴰ.Cᴰ
        elim .F-obᴰ = elimCtx
        elim .F-homᴰ = elimTm
        elim .F-idᴰ = refl
        elim .F-seqᴰ = λ _ _ → refl

        module _ {D : Category ℓD ℓD'} {F : Functor LAMBDA D}
          {Dᴰ : Categoryᴰ D ℓDᴰ ℓDᴰ'} (πᴰ : Functorᴰ F Cᴰ.Cᴰ Dᴰ) where
          elimAlong : Section F Dᴰ
          elimAlong = compFunctorᴰGlobalSection πᴰ elim

  module LambdaMotive {ℓB ℓB'} {B : Category ℓB ℓB'} (ty : Ty → B .ob)
    (term : Terminal' B) (ext : ∀ A → BinProductsWith B (ty A))
    (exps : ∀ A A' → Exponential B (ty A) (ty A') (ext A))
    (D : CartesianCategory ℓD ℓD')
    (F : Functor B (D .CartesianCategory.C))
    (F-× : ∀ A → preservesProvidedBinProductsWith F (ext A))
    (CCCⱽ : CartesianClosedCategoryⱽ D ℓCᴰ ℓCᴰ')
    where
    private
      module CCCⱽ = CartesianClosedCategoryⱽ CCCⱽ
      module ext {A} Γ = BinProductNotation (ext A Γ)
    F*Cᴰ = reindexChosenReind CCCⱽ.chosenReindCᴰ F
    private
      module F*Cᴰ = ChosenReindNotation F*Cᴰ

    F*Termᴰ : Terminalᴰ F*Cᴰ term
    F*Termᴰ = Terminalⱽ→ᴰ F*Cᴰ _
      (TerminalsⱽReindex CCCⱽ.chosenReindCᴰ F CCCⱽ.termⱽ _)

    F*BPᴰ : {A : Ty} (Aᴰ : CCCⱽ.Cᴰ.ob[ F-ob F (ty A) ])
      → BinProductsWithᴰ F*Cᴰ (ext A) Aᴰ
    F*BPᴰ {A = A} Aᴰ Bᴰ = BinProductⱽ+π*→ᴰ F*Cᴰ _ Bᴰ Aᴰ
      (reindexCartesianLift CCCⱽ.chosenReindCᴰ F (ext.π₁ _) Bᴰ
        (CCCⱽ.cartesianLifts Bᴰ _ (F-hom F (ext.π₁ _))))
      (reindexCartesianLift CCCⱽ.chosenReindCᴰ F (ext.π₂ _) Aᴰ
        (CCCⱽ.cartesianLifts Aᴰ _ (F-hom F (ext.π₂ _))))
      (BinProductsⱽReindex CCCⱽ.chosenReindCᴰ F CCCⱽ.bpⱽ _ _)

    F*Expᴰ : {A A' : Ty} (Aᴰ : CCCⱽ.Cᴰ.ob[ F-ob F (ty A) ])
      (Bᴰ : CCCⱽ.Cᴰ.ob[ F-ob F (ty A') ]) →
      Exponentialᴰ F*Cᴰ (ty A , ext A)
      (Aᴰ , F*BPᴰ Aᴰ) Bᴰ (exps A A')
    F*Expᴰ {A}{A'} Aᴰ Bᴰ = ∀+Expⱽ+lifts⇒Expᴰ F*Cᴰ
      (reindexCartesianLift CCCⱽ.chosenReindCᴰ _ _ _
        (CCCⱽ.cartesianLifts _ _ _))
      (isLRⱽObᴰReindex CCCⱽ.chosenReindCᴰ F _ (CCCⱽ.lrⱽ _))
      (reindexCartesianLift CCCⱽ.chosenReindCᴰ _ _ _
        (CCCⱽ.cartesianLifts _ _ _))
      (reindexExponentialⱽ CCCⱽ.chosenReindCᴰ F _ _ (CCCⱽ.expⱽ _ _))
      (λ _ _ → reindexCartesianLift CCCⱽ.chosenReindCᴰ _ _ _
        (CCCⱽ.cartesianLifts _ _ _))
      (reflectsUniversalQuantifiers _ CCCⱽ.chosenReindCᴰ
        CCCⱽ.cartesianLifts
        (ext A)
        (λ c → D .CartesianCategory.bp (c , F-ob F (ty A))) (F-× A) _
        (CCCⱽ.forallⱽ _))

  module _ (D : CartesianCategory ℓD ℓD')
    (F : Functor LAMBDA (D .CartesianCategory.C))
    (F-× : ∀ A → preservesProvidedBinProductsWith F (EXTENSION A))
    (CCCⱽ : CartesianClosedCategoryⱽ D ℓCᴰ ℓCᴰ')
    where
    private
      module CCCⱽ = CartesianClosedCategoryⱽ CCCⱽ
    open LambdaMotive x: TERMINALCTX EXTENSION EXPONENTIALS D F F-× CCCⱽ public
    private
      module F*Cᴰ = ChosenReindNotation F*Cᴰ

    elimLocal :
      (ıOb : (A : Base) → CCCⱽ.Cᴰ.ob[ F  .F-ob (x: (↑ A)) ])
      → ({A : Ty} (f : Constant A) →
        CCCⱽ.Cᴰ.Hom[ F-hom F (gen f) ][ F*Termᴰ .fst ,
        elimOb F*Cᴰ F*Termᴰ F*BPᴰ F*Expᴰ ıOb A ])
      → Section F CCCⱽ.Cᴰ
    elimLocal ıOb ıHom =
      elimAlong F*Cᴰ F*Termᴰ F*BPᴰ F*Expᴰ ıOb ıHom
        (π CCCⱽ.chosenReindCᴰ F)

module Lambda⇒/≈
  (Base : Type ℓ)
  (Constant : Lambda⇒Ty.Ty Base → Type ℓ')
  where
  open Lambda⇒ Base Constant public
  module _ (Axiom : ∀ {A} (M N : Tm [] (x: A)) → Type ℓ'') where
    data _≈_ : ∀ {Γ A} (M N : Tm Γ A) → Type (ℓ-max ℓ (ℓ-max ℓ' ℓ'')) where
      refl≈ : ∀ {Δ Γ} (γ : Tm Δ Γ) → γ ≈ γ
      ⋆≈ : ∀ {Δ Γ A} {γ γ' : Tm Δ Γ}{M M' : Tm Γ A}
        → γ ≈ γ' → M ≈ M' → seqS γ M ≈ seqS γ' M'
      [λ]≈ : ∀ {Γ A B} {M M' : Tm (Γ ,x: A) (x: B)}
        → M ≈ M' → [λ] M ≈ [λ] M'
      ,x=≈ : ∀ {Δ Γ A}{γ γ' : Tm Δ Γ}{M M' : Tm Δ (x: A)}
        → γ ≈ γ' → M ≈ M'
        → (γ ,x= M) ≈ (γ' ,x= M')
      ax : ∀ {A M N} → Axiom {A} M N → M ≈ N

    ⋆≈' : ∀ {Δ Γ Θ} (γ γ' : Tm Δ Γ) → γ ≈ γ' → (M M' : Tm Γ Θ) → M ≈ M'
      → seqS γ M ≈ seqS γ' M'
    ⋆≈' _ _ p _ _ q = ⋆≈ p q

    LAMBDA/≈ : Category ℓ (ℓ-max (ℓ-max ℓ ℓ') (ℓ-max ℓ (ℓ-max ℓ' ℓ'')))
    LAMBDA/≈ = QuotientCategory LAMBDA _≈_ refl≈ ⋆≈'

    QuoFunctor : Functor LAMBDA LAMBDA/≈
    QuoFunctor = CatQuotient.QuoFunctor LAMBDA _≈_ refl≈ ⋆≈'

    quoteTerminal : PshHet QuoFunctor UnitPsh UnitPsh
    quoteTerminal .N-ob _ _ = tt
    quoteTerminal .N-hom _ _ _ _ = refl

    TERMINAL≈ : Terminal' LAMBDA/≈
    TERMINAL≈ = quotientUniversalElement LAMBDA _≈_ refl≈ ⋆≈'
      quoteTerminal (λ _ _ → Unit) (λ _ _ _ → refl)
      (λ _ → isoToIsEquiv (iso _ (λ _ → [ tt ]) (λ _ → refl)
        (elimProp (λ _ → squash/ _ _) (λ _ → refl))))
      TERMINALCTX (λ _ _ _ → refl≈ [])

    module _ (A : Ty) (Γ : Ctx) where
      quoteExtension : PshHet QuoFunctor
        (ProdWithAProf LAMBDA (x: A) ⟅ Γ ⟆)
        (ProdWithAProf LAMBDA/≈ (x: A) ⟅ Γ ⟆)
      quoteExtension .N-ob _ (γ , M) = [ γ ] , [ M ]
      quoteExtension .N-hom _ _ _ _ = refl

    EXTENSION≈ : ∀ A → BinProductsWith LAMBDA/≈ (x: A)
    EXTENSION≈ A Γ = quotientUniversalElement LAMBDA _≈_ refl≈ ⋆≈'
      (quoteExtension A Γ) (ProductRelation _≈_ _≈_ refl≈ refl≈)
      (λ _ _ (r , s) → ≡-× (eq/ _ _ r) (eq/ _ _ s))
      (λ _ → quotientProductIsEquiv _≈_ _≈_ refl≈ refl≈ _)
      (EXTENSION A Γ) (λ _ _ (r , s) → ,x=≈ r s)

    module _ (A B : Ty) where
      quoteExponential : PshHet QuoFunctor
        (((LAMBDA [-, x: A ]) , EXTENSION A) ⇒PshSmall (LAMBDA [-, x: B ]))
        (((LAMBDA/≈ [-, x: A ]) , EXTENSION≈ A) ⇒PshSmall (LAMBDA/≈ [-, x: B ]))
      quoteExponential .N-ob _ = [_]
      quoteExponential .N-hom Δ Γ γ M = refl

      EXPONENTIALS≈ : Exponential LAMBDA/≈ (x: A) (x: B) (EXTENSION≈ A)
      EXPONENTIALS≈ = quotientUniversalElement LAMBDA _≈_ refl≈ ⋆≈'
        quoteExponential _≈_ (λ _ _ → eq/ _ _)
        (λ _ → isoToIsEquiv (iso _ (λ M → M)
          (elimProp (λ _ → squash/ _ _) (λ _ → refl))
          (elimProp (λ _ → squash/ _ _) (λ _ → refl))))
        (EXPONENTIALS A B) (λ _ _ → [λ]≈)

    module _ (Cᴰ : ChosenReindCategoryᴰ LAMBDA/≈ ℓCᴰ ℓCᴰ')
      where
      private
        module Cᴰ = ChosenReindNotation Cᴰ
      module _
        (termᴰ : Terminalᴰ Cᴰ TERMINAL≈)
        (bpᴰ : ∀ {A} (Aᴰ : Cᴰ.ob[ x: A ])
          → BinProductsWithᴰ Cᴰ (EXTENSION≈ A) Aᴰ)
        (⇒ᴰ : ∀ {A B} (Aᴰ : Cᴰ.ob[ x: A ])(Bᴰ : Cᴰ.ob[ x: B ])
          → Exponentialᴰ Cᴰ (x: A , EXTENSION≈ A) (Aᴰ , bpᴰ Aᴰ) Bᴰ
            (EXPONENTIALS≈ A B))
        (ı : (A : Base) → Cᴰ.ob[ x: (↑ A) ]) where
        private
          module termᴰ = UniversalElementᴰNotation Cᴰ _ _ termᴰ
          module bpᴰ {Γ A}(Γᴰ : Cᴰ.ob[ Γ ])(Aᴰ : Cᴰ.ob[ x: A ]) =
            BinProductᴰNotation Cᴰ (EXTENSION≈ A Γ) (bpᴰ Aᴰ Γᴰ)
          module ⇒ᴰ {A B} (Aᴰ : Cᴰ.ob[ x: A ])(Bᴰ : Cᴰ.ob[ x: B ]) =
            ExponentialᴰNotation (EXPONENTIALS≈ A B) (⇒ᴰ Aᴰ Bᴰ)

        elimCtx≈ : ∀ Γ → Cᴰ.ob[ Γ ]
        elimOb≈ : ∀ A → Cᴰ.ob[ x: A ]
        elimCtx≈ [] = termᴰ .fst
        elimCtx≈ (x: A) = elimOb≈ A
        elimCtx≈ (Γ ,x: A) = bpᴰ (elimOb≈ A) (elimCtx≈ Γ) .fst

        elimOb≈ (↑ X) = ı X
        elimOb≈ (A [⇒] B) = ⇒ᴰ (elimOb≈ A) (elimOb≈ B) .fst

        module _
          (ı-const : ∀ {A} (f : Constant A)
            → Cᴰ.Hom[ [ gen f ] ][ elimCtx≈ [] , elimCtx≈ (x: A) ])
          where
          elimTm≈ : ∀ {Δ Γ} (M : Tm Δ Γ)
            → Cᴰ.Hom[ [ M ] ][ elimCtx≈ Δ , elimCtx≈ Γ ]
          elimTm≈ idS = Cᴰ.idᴰ
          elimTm≈ (seqS M N) = elimTm≈ M Cᴰ.⋆ᴰ elimTm≈ N
          elimTm≈ (seqAssoc M M₁ M₂ i) =
            Cᴰ.rectify {e' = cong [_] (seqAssoc M M₁ M₂)}
            (Cᴰ.⋆Assocᴰ (elimTm≈ M) (elimTm≈ M₁) (elimTm≈ M₂)) i
          elimTm≈ (seqIdL M i) = Cᴰ.rectify {e' = cong [_] (seqIdL M)}
            (Cᴰ.⋆IdLᴰ (elimTm≈ M)) i
          elimTm≈ (seqIdR M i) = Cᴰ.rectify {e' = cong [_] (seqIdR M)}
            (Cᴰ.⋆IdRᴰ (elimTm≈ M)) i
          elimTm≈ (isSetTm M N p q i j) =
            isSet→SquareP (λ i j → Cᴰ.isSetHomᴰ {f = [ isSetTm M N p q i j ]})
              (cong elimTm≈ p) (cong elimTm≈ q) refl refl i j
          elimTm≈ [] = termᴰ .snd .snd _ (elimCtx≈ _) .isIsoOver.inv tt tt
          elimTm≈ ([]η M i) = Cᴰ.rectify {e' = cong [_] ([]η M)}
            (termᴰ.ηᴰ (elimTm≈ M)) i
          elimTm≈ (γ ,x= M) = bpᴰ.introᴰ _ _ (elimTm≈ γ , elimTm≈ M)
          elimTm≈ wk = bpᴰ.πᴰ₁ _ _
          elimTm≈ var = bpᴰ.πᴰ₂ _ _
          elimTm≈ (wkβ i) = Cᴰ.rectify {e' = cong [_] wkβ}
            (bpᴰ.×βᴰ₁ _ _ (elimTm≈ _) (elimTm≈ _)) i
          elimTm≈ (varβ i) = Cᴰ.rectify {e' = cong [_] varβ}
            (bpᴰ.×βᴰ₂ _ _ (elimTm≈ _) (elimTm≈ _)) i
          elimTm≈ (,x=η M i) = Cᴰ.rectify {e' = cong [_] (,x=η M)}
            (bpᴰ.×ηᴰ (elimCtx≈ _) (elimOb≈ _) (elimTm≈ M)) i
          elimTm≈ [app] = ⇒ᴰ.appᴰ (elimOb≈ _) (elimOb≈ _)
          elimTm≈ ([λ] M) = ⇒ᴰ.λᴰ _ _ (elimTm≈ M)
          elimTm≈ (⇒β M i) = Cᴰ.rectify {e' = cong [_] (⇒β M)}
            (Cᴰ.≡out $ ⇒ᴰ.⇒βᴰ _ _ (elimTm≈ M)) i
          elimTm≈ (⇒η M i) = Cᴰ.rectify {e' = cong [_] (⇒η M)}
            (Cᴰ.≡out $ ⇒ᴰ.⇒ηᴰ _ _ (elimTm≈ M)) i
          elimTm≈ (gen f) = ı-const f

          module _
            (ı-ax : ∀ {A M N} (r : Axiom {A} M N)
              → elimTm≈ M Cᴰ.≡[ eq/ M N (ax r) ] elimTm≈ N)
            where
            respects≈ : ∀ {Δ Γ} (M N : Tm Δ Γ) (r : M ≈ N)
              → elimTm≈ M Cᴰ.≡[ eq/ M N r ] elimTm≈ N
            respects≈ M .M (refl≈ .M) = Cᴰ.rectify {e = refl} refl
            respects≈ _ _ (⋆≈ {γ = γ} {γ'} {M} {M'} r s) =
              Cᴰ.rectify {e = λ i → eq/ γ γ' r i ⋆⟨ LAMBDA/≈ ⟩ eq/ M M' s i}
                (λ i → respects≈ γ γ' r i Cᴰ.⋆ᴰ respects≈ M M' s i)
            respects≈ _ _ ([λ]≈ {M = M} {M'} r) =
              Cᴰ.rectify {e = λ i → ⇒≈.lda (eq/ M M' r i)}
                (λ i → ⇒ᴰ.λᴰ _ _ (respects≈ M M' r i))
              where module ⇒≈ = ExponentialNotation _ (EXPONENTIALS≈ _ _)
            respects≈ _ _ (,x=≈ {γ = γ} {γ'} {M} {M'} r s) =
              Cᴰ.rectify {e = λ i → ext≈._,p_ (eq/ γ γ' r i) (eq/ M M' s i)}
                (λ i → bpᴰ.introᴰ _ _ (respects≈ γ γ' r i , respects≈ M M' s i))
              where module ext≈ = BinProductNotation (EXTENSION≈ _ _)
            respects≈ M N (ax r) = ı-ax r

            elim≈ : GlobalSection Cᴰ.Cᴰ
            elim≈ .F-obᴰ = elimCtx≈
            elim≈ .F-homᴰ = Quo.elim (λ _ → Cᴰ.isSetHomᴰ) elimTm≈ respects≈
            elim≈ .F-idᴰ = refl
            elim≈ .F-seqᴰ = Quo.elimProp2
              (λ _ _ → isOfHLevelPathP' 1 Cᴰ.isSetHomᴰ _ _) λ _ _ → refl

    module _ (D : CartesianCategory ℓD ℓD')
      (F : Functor LAMBDA/≈ (D .CartesianCategory.C))
      (F-× : ∀ A → preservesProvidedBinProductsWith F (EXTENSION≈ A))
      (CCCⱽ : CartesianClosedCategoryⱽ D ℓCᴰ ℓCᴰ')
      where
      module Motive = LambdaMotive x: TERMINAL≈ EXTENSION≈ EXPONENTIALS≈
        D F F-× CCCⱽ
      private
        module CCCⱽ = CartesianClosedCategoryⱽ CCCⱽ
        module F*Cᴰ = ChosenReindNotation Motive.F*Cᴰ

      module _ (ıOb : (A : Base) → CCCⱽ.Cᴰ.ob[ F .F-ob (x: (↑ A)) ]) where
        elimTy≈ : ∀ A → CCCⱽ.Cᴰ.ob[ F .F-ob (x: A) ]
        elimTy≈ =
          elimOb≈ Motive.F*Cᴰ Motive.F*Termᴰ Motive.F*BPᴰ Motive.F*Expᴰ ıOb

        ConstantHom : ∀ {A} → Constant A → Type _
        ConstantHom {A} f = CCCⱽ.Cᴰ.Hom[ F-hom F [ gen f ] ][
          Motive.F*Termᴰ .fst , elimTy≈ A ]

      module _ (ıOb : (A : Base) → CCCⱽ.Cᴰ.ob[ F .F-ob (x: (↑ A)) ])
        (ıHom : {A : Ty} (f : Constant A) → ConstantHom ıOb f)
        where
        unquotiented : ∀ {Δ Γ} (M : Tm Δ Γ) → _
        unquotiented = elimTm≈ Motive.F*Cᴰ Motive.F*Termᴰ Motive.F*BPᴰ
          Motive.F*Expᴰ ıOb ıHom

        elimLocal≈ :
          (∀ {A M N} (r : Axiom {A} M N)
            → unquotiented M F*Cᴰ.≡[ eq/ M N (ax r) ] unquotiented N)
          → Section F CCCⱽ.Cᴰ
        elimLocal≈ ıAx = compFunctorᴰGlobalSection (π CCCⱽ.chosenReindCᴰ F)
          (elim≈ Motive.F*Cᴰ Motive.F*Termᴰ Motive.F*BPᴰ Motive.F*Expᴰ ıOb ıHom
            ıAx)
