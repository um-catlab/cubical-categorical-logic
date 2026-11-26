{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.Conservativity.OverCartesianCategories.Forded where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Quiver.Base
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.PropositionalTruncation
import Cubical.Data.Equality as Eq

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Functors.More
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Presheaf
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.CartesianClosed.Base
open import Cubical.Categories.Limits.Terminal as Term
open import Cubical.Categories.Limits.Terminal.More as Term

open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Instances.Free.Category.Forded as FC
open import Cubical.Categories.Instances.Free.CartesianCategory.Forded as FCC
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Forded as FCCC
open import
  Cubical.Categories.Instances.Free.CartesianCategory.ProductQuiver
  hiding (_×_)
open import
  Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
  hiding (_×_)

open import Cubical.Categories.Displayed.Instances.Terminal.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Limits.CartesianV' as V'
open import Cubical.Categories.Displayed.Instances.PropertyOver
open import Cubical.Categories.Displayed.Instances.PropertyOver.Cartesian
open import Cubical.Categories.Displayed.Instances.Codomain.Presheaves
open import Cubical.Categories.Presheaf.CCC
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.StrictHom
open import Cubical.Categories.Presheaf.Nerve
open import Cubical.Categories.Adjoint.UniversalElements
open import Cubical.Categories.Limits.BinProduct.More

private
  variable ℓQ ℓQ' : Level

open Category
open Functor
open Categoryᴰ
open Section
open PshHomStrict
open PshHom
open NatTrans

module _ (Q : Quiver ℓQ ℓQ') where
  private
    module Q = QuiverOver (Q .snd)
    ×Q = Quiver→×Quiver Q
    module ×Q = ×Quiver ×Q
    ×⇒Q = Quiver→×⇒Quiver Q
    module ×⇒Q = ×⇒Quiver ×⇒Q

  FREE-1,× : CartesianCategory _ _
  FREE-1,× = FreeCartesianCategory (Quiver→×Quiver Q)

  private
    module FREE-1,× = CartesianCategory FREE-1,×

  FREE-1,×,⇒ : CartesianClosedCategory _ _
  FREE-1,×,⇒ = FreeCartesianClosedCategory ×⇒Q

  private
    module FREE-1,×,⇒ = CartesianClosedCategory FREE-1,×,⇒
    ℓ = ℓ-max ℓQ ℓQ'

  ⊆ : Functor FREE-1,×.C FREE-1,×,⇒.C
  ⊆ = FCC.rec ×Q FREE-1,×,⇒.CC
    (mkElimInterpᴰ (λ o → CCCExpr.↑ o) (λ f → FCCC.↑ₑ ×⇒Q f))

  extension : Functor FREE-1,×,⇒.C (PRESHEAF FREE-1,×.C _)
  extension = FCCC.rec ×⇒Q (CCC-PRESHEAF FREE-1,×.C (ℓ-max ℓQ ℓQ'))
    (mkElimInterpᴰ (λ o → YOStrict ⟅ ProdExpr.↑ o ⟆)
                   (λ f → YOStrict ⟪ FCC.↑ₑ ×Q f ⟫))

  YO≅ext⊆ : NatIso YOStrict (extension ∘F ⊆)
  YO≅ext⊆ = FreeCartesianCatFunctor≅ ×Q FREE-1,×
      (YOStrict , YOStrict-pres-bp FREE-1,×.bp)
      (extension ∘F ⊆ , ext-⊆-bp)
      yo-pres-terminal
      ext-⊆-pres-terminal
      (mkElimInterpᴰ (λ o → PRESHEAF FREE-1,×.C _ .Category.id , idCatIso .snd) (λ e → refl , tt))
    where
    PSH-bp = Cartesian-PRESHEAF FREE-1,×.C (ℓ-max ℓQ ℓQ') .CartesianCategory.bp

    ext-⊆-bp : preservesProvidedBinProducts (extension ∘F ⊆)
      FREE-1,×.bp
    ext-⊆-bp c c' =
      PSH-bp ((extension ∘F ⊆) .F-ob c , (extension ∘F ⊆) .F-ob c') .UniversalElement.universal

    FCC⊤ : Terminal FREE-1,×.C
    FCC⊤ = Terminal'ToTerminal (FreeCartesianCategory ×Q .CartesianCategory.term)

    yo-pres-terminal : preservesTerminal FREE-1,×.C (PRESHEAF FREE-1,×.C _) YOStrict
    yo-pres-terminal = preserveOnePreservesAll FREE-1,×.C (PRESHEAF FREE-1,×.C _) YOStrict FCC⊤
      λ P → theHom P , unique P
      where
      module FCC⊤ = TerminalNotation (terminalToUniversalElement FCC⊤)
      theHom : ∀ P → PshHomStrict P (YOStrict ⟅ FCC⊤ .fst ⟆)
      theHom P .N-ob c _ = FCC⊤.!t
      theHom P .N-hom c c' f p' p e = FCC⊤.𝟙extensionality
      unique : ∀ P → (f : PshHomStrict P (YOStrict ⟅ FCC⊤ .fst ⟆)) → theHom P ≡ f
      unique P f = makePshHomStrictPath (funExt₂ λ c p → FCC⊤.𝟙extensionality)

    ext-⊆-pres-terminal : preservesTerminal FREE-1,×.C (PRESHEAF FREE-1,×.C _) (extension ∘F ⊆)
    ext-⊆-pres-terminal = preserveOnePreservesAll FREE-1,×.C (PRESHEAF FREE-1,×.C _) (extension ∘F ⊆) FCC⊤
      λ P → theHom P , unique P
      where
      theHom : ∀ P → PshHomStrict P ((extension ∘F ⊆) ⟅ FCC⊤ .fst ⟆)
      theHom P .N-ob c _ = tt*
      theHom P .N-hom c c' f p' p e = refl
      unique : ∀ P → (f : PshHomStrict P ((extension ∘F ⊆) ⟅ FCC⊤ .fst ⟆)) → theHom P ≡ f
      unique P f = makePshHomStrictPath (funExt₂ λ c p → refl)

  ⊆-Faithful : isFaithful ⊆
  ⊆-Faithful =
    isFaithful-GF→isFaithful-F ⊆ extension (isFaithful≅ (symNatIso YO≅ext⊆) isFaithfulYOStrict)

  nerve : Functor FREE-1,×,⇒.C (PresheafCategory FREE-1,×.C ℓ)
  nerve = RightAdjointProf ⊆

  private
    nerve-pres-bp :
      preservesProvidedBinProducts nerve (FREE-1,×,⇒.CC .CartesianCategory.bp)
    nerve-pres-bp =
      RightAdjointProf-pres-bp ⊆ (FREE-1,×,⇒.CC .CartesianCategory.bp)

  OBFamily : (o : Q .fst) → Presheafᴰ (nerve ⟅ ⊆ ⟅ ProdExpr.↑ o ⟆ ⟆) (Unitᴰ
    FREE-1,×.C) ℓ
  OBFamily o .F-ob (o' , _ , f) =
    (Σ[ g ∈ FREE-1,×.C [ o' , ProdExpr.↑ o ] ] ⊆ ⟪ g ⟫ ≡ f) ,
    isSetΣ (FREE-1,×.C .isSetHom)
      (λ _ → isSet→isGroupoid (FREE-1,×,⇒.C .isSetHom) _ _)
  OBFamily o .F-hom (h , _ , e) (g , p) =
    h FREE-1,×.⋆ g ,
    ⊆ .F-seq h g ∙ cong (λ x → ⊆ ⟪ h ⟫ ⋆⟨ FREE-1,×,⇒.C ⟩ x) p ∙ e
  OBFamily o .F-id = funExt λ _ → ΣPathPProp
    (λ _ → FREE-1,×,⇒.C .isSetHom _ _) (FREE-1,×.⋆IdL _)
  OBFamily o .F-seq _ _ = funExt λ _ → ΣPathPProp
    (λ _ → FREE-1,×,⇒.C .isSetHom _ _) (FREE-1,×.⋆Assoc _ _ _)

  OB : (o : Q .fst) → Categoryᴰ.ob[ Codomain (PSH ℓ) ] _
  OB o = ΣPsh ℓ (OBFamily o)

  HOM : (e : Q.mor) →
    Categoryᴰ.Hom[_][_,_] (Codomain (PSH ℓ)) (nerve ⟪ ⊆ ⟪ FCC.↑ₑ ×Q e ⟫ ⟫)
      (OB (Q.dom e)) (OB (Q.cod e))
  HOM e = mkPsh ℓ
    ( (λ Γ z →
        ( (z .fst FREE-1,×,⇒.⋆ ⊆ ⟪ FCC.↑ₑ ×Q e ⟫)
        , (z .snd .fst FREE-1,×.⋆ FCC.↑ₑ ×Q e
          , ⊆ .F-seq (z .snd .fst) (FCC.↑ₑ ×Q e)
            ∙ cong (λ x → x FREE-1,×,⇒.⋆ ⊆ ⟪ FCC.↑ₑ ×Q e ⟫) (z .snd .snd)))
        , refl)
    , λ ρ → funExt λ z → ΣPathP
        ( FREE-1,×,⇒.⋆Assoc _ _ _
        , ΣPathPProp (λ _ → FREE-1,×,⇒.isSetHom _ _)
            (FREE-1,×.⋆Assoc _ _ _)))

  S : Section nerve (Codomain (PSH ℓ))
  S = FCCC.elimLocal ×⇒Q (nerve , nerve-pres-bp) (PSHCodCCCⱽ ℓ-zero)
    (mkElimInterpᴰ OB HOM)

  mkElem : (o Γ : ×Q.Expr) (g : FREE-1,×.C [ Γ , o ])
    → Σ[ z ∈ fst (S .F-obᴰ (⊆ ⟅ o ⟆) .fst .F-ob Γ) ]
        S .F-obᴰ (⊆ ⟅ o ⟆) .snd .N-ob Γ z ≡ ⊆ ⟪ g ⟫
  mkElem (ProdExpr.↑ x) Γ g = (⊆ ⟪ g ⟫ , g , refl) , refl
  mkElem ProdExpr.⊤ Γ g = ⊆ ⟪ g ⟫ , refl
  mkElem (l ProdExpr.× r) Γ g =
    ( ( ((mkElem l Γ g₁ .fst , ⊆ ⟪ g ⟫) , mkElem l Γ g₁ .snd)
      , ((mkElem r Γ g₂ .fst , ⊆ ⟪ g ⟫) , mkElem r Γ g₂ .snd))
    , refl)
    , refl
    where
    g₁ = g FREE-1,×.⋆ FCC.π₁' ×Q
    g₂ = g FREE-1,×.⋆ FCC.π₂' ×Q

  preimage : ∀ x y (f : FREE-1,×,⇒.C [ ⊆ ⟅ x ⟆ , ⊆ ⟅ ProdExpr.↑ y ⟆ ])
    → Σ[ g ∈ FREE-1,×.C [ x , ProdExpr.↑ y ] ]
        ⊆ ⟪ g ⟫ ≡ FREE-1,×,⇒.id FREE-1,×,⇒.⋆ f
  preimage x y f =
    let w = ptPsh ℓ (S .F-homᴰ f) .fst x
              (mkElem x x FREE-1,×.id .fst)
    in w .fst .snd .fst
      , w .fst .snd .snd ∙ w .snd
        ∙ cong (λ h → h FREE-1,×,⇒.⋆ f) (mkElem x x FREE-1,×.id .snd)

  private
    RetrTy : ×Q.Expr → Type _
    RetrTy y =
      ∀ x → (f : FREE-1,×,⇒.C [ ⊆ ⟅ x ⟆ , ⊆ ⟅ y ⟆ ]) →
        Σ[ g ∈ FREE-1,×.C [ x , y ] ] ⊆ ⟪ g ⟫ ≡ f

    RetrTyCCᴰ : CartesianCategoryᴰ FREE-1,× _ _
    RetrTyCCᴰ = CartesianPropertyOver RetrTy
      retr⊤
      (retr× _ _)
      where
        retr⊤ : RetrTy FREE-1,×.𝟙ue.vertex
        retr⊤ o f = FCC.!ₑ' ×Q , sym (FCCC.⊤η Eq.refl f)
        retr× : (A B : FREE-1,×.ob) → RetrTy A → RetrTy B → RetrTy (FREE-1,×.×ue.vertex A B)
        retr× A B fullA fullB o f =
          FCC.⟨_,_⟩' ×Q (fullAf1 .fst) (fullBf2 .fst)
          , cong₂ (FCCC.⟨_,_⟩' ×⇒Q) (fullAf1 .snd) (fullBf2 .snd) ∙ sym (FCCC.×η Eq.refl f)
          where
            fullAf1 = fullA o (f FREE-1,×,⇒.⋆ FCCC.π₁' ×⇒Q)
            fullBf2 = fullB o (f FREE-1,×,⇒.⋆ FCCC.π₂' ×⇒Q)

    fullSection : GlobalSection (PropertyOver FREE-1,×.C RetrTy)
    fullSection = FCC.elim ×Q RetrTyCCᴰ
      (mkElimInterpᴰ baseFullness (λ _ → tt))
      where
      baseFullness : ∀ y → RetrTy (ProdExpr.↑ y)
      baseFullness y o f =
        preimage o y f .fst , preimage o y f .snd ∙ FREE-1,×,⇒.⋆IdL _

  ⊆-Full : isFull ⊆
  ⊆-Full x y f = ∣ (fullSection .F-obᴰ y x f) ∣₁

  ⊆-FullyFaithful : isFullyFaithful ⊆
  ⊆-FullyFaithful = isFull+Faithful→isFullyFaithful {F = ⊆} ⊆-Full ⊆-Faithful
