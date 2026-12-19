{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Instances.Free.CartesianCategory.Uniqueness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.More
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.Dependent
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma hiding (_×_)
open import Cubical.Data.Unit
open import Cubical.Data.Quiver.Base
open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.Terminal as Term
open import Cubical.Categories.Limits.Terminal.More as Term
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Instances.Comma
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.ChosenReind
import Cubical.Categories.Instances.Free.CartesianCategory.Base as FCC

private
  variable
    ℓ ℓD ℓD' : Level

open Category
open Functor
open Section
open UniversalElement

module _ {ℓ} (Base : Type ℓ) (Q : QuiverOver (FCC.Ob Base) ℓ) where
  module _
    {D : Category ℓD ℓD'}
    ((F , F-bp) (G , G-bp) : CartesianFunctor (FCC.FreeCartesianCategory Base Q)
      D)

    -- shouldn't this be part of the definition of CartesianFunctor
    -- i.e. preserves finite prods, not just binary
    (F-1 : Term.preservesTerminal (FCC.FreeCat Base Q) D F)
    (G-1 : Term.preservesTerminal (FCC.FreeCat Base Q) D G)
    where
    private
      F,G-IsoC : ChosenReindCategoryᴰ (FCC.FreeCat Base Q) _ _
      F,G-IsoC =
        reindexChosenReind (IsoCommaReind F G) (Δ (FCC.FreeCat Base Q))
      module D = Category D

    open isIsoOver

    CCCᴰF,G-IsoC : CartesianCategoryᴰ (FCC.FreeCartesianCategory Base Q) _ _
    CCCᴰF,G-IsoC .CartesianCategoryᴰ.chosenReindCᴰ = F,G-IsoC
    CCCᴰF,G-IsoC .CartesianCategoryᴰ.termᴰ =
      F⊤≅G⊤ , _ , isUniv
      where
      F⊤ : Terminal D
      F⊤ = _ , F-1
        (Terminal'ToTerminal $ CartesianCategory.term
          (FCC.FreeCartesianCategory Base Q))

      F⊤' = terminalToUniversalElement F⊤

      G⊤ : Terminal D
      G⊤ = _ , G-1
        (Terminal'ToTerminal $ CartesianCategory.term
          (FCC.FreeCartesianCategory Base Q))

      G⊤' = terminalToUniversalElement G⊤

      module F⊤ = TerminalNotation F⊤'
      module G⊤ = TerminalNotation G⊤'

      F⊤≅G⊤ : CatIso D (F ⟅ FCC.⊤ ⟆) (G ⟅ FCC.⊤ ⟆)
      F⊤≅G⊤ = terminalToIso D F⊤ G⊤

      isUniv : isUniversalᴰ F,G-IsoC _ _
        (CartesianCategory.term (FCC.FreeCartesianCategory Base Q)) tt
      isUniv Γ Γᴰ .inv _ _ .fst = G⊤.𝟙extensionality
      isUniv Γ Γᴰ .inv _ _ .snd = _
      isUniv Γ Γᴰ .rightInv = λ _ _ → refl
      isUniv Γ Γᴰ .leftInv u v =
        isProp→PathP (λ _ → isPropΣ (D.isSetHom _ _) λ _ → isPropUnit) _ _
    CCCᴰF,G-IsoC .CartesianCategoryᴰ.bpᴰ {A = A}{B = B} f g =
      F×≅G× , ((sym G×.×β₁ , tt) , (sym G×.×β₂ , tt)) , isUniv
      where
      module FCC× =
        BinProductNotation
          (CartesianCategory.bp (FCC.FreeCartesianCategory Base Q) (A , B))
      F× = preservesUniversalElement→UniversalElement
            (preservesBinProdCones F A B)
            (CartesianCategory.bp (FCC.FreeCartesianCategory Base Q) (A , B))
              (F-bp A B)
      G× = preservesUniversalElement→UniversalElement
            (preservesBinProdCones G A B)
            (CartesianCategory.bp (FCC.FreeCartesianCategory Base Q) (A , B))
              (G-bp A B)
      module F× = BinProductNotation F×
      module G× = BinProductNotation G×

      forward = (F×.π₁ D.⋆ f .fst) G×.,p (F×.π₂ D.⋆ g .fst)
      backward =
        (G×.π₁ D.⋆ f .snd .isIso.inv) F×.,p (G×.π₂ D.⋆ g .snd .isIso.inv)

      F×≅G× : CatIso D _ _
      F×≅G× .fst = forward
      F×≅G× .snd .isIso.inv = backward
      F×≅G× .snd .isIso.sec = G×.,p-extensionality
        (D.⋆Assoc _ _ _
        ∙ D.⟨ refl ⟩⋆⟨ G×.×β₁ ⟩
        ∙ sym (D.⋆Assoc _ _ _)
        ∙ D.⟨ F×.×β₁ ⟩⋆⟨ refl ⟩
        ∙ D.⋆Assoc _ _ _
        ∙ D.⟨ refl ⟩⋆⟨ f .snd .isIso.sec ⟩
        ∙ D.⋆IdR _
        ∙ sym (D.⋆IdL _))
        (D.⋆Assoc _ _ _
        ∙ D.⟨ refl ⟩⋆⟨ G×.×β₂ ⟩
        ∙ sym (D.⋆Assoc _ _ _)
        ∙ D.⟨ F×.×β₂ ⟩⋆⟨ refl ⟩
        ∙ D.⋆Assoc _ _ _
        ∙ D.⟨ refl ⟩⋆⟨ g .snd .isIso.sec ⟩
        ∙ D.⋆IdR _
        ∙ sym (D.⋆IdL _))
      F×≅G× .snd .isIso.ret = F×.,p-extensionality
        (D.⋆Assoc _ _ _
        ∙ D.⟨ refl ⟩⋆⟨ F×.×β₁ ⟩
        ∙ sym (D.⋆Assoc _ _ _)
        ∙ D.⟨ G×.×β₁ ⟩⋆⟨ refl ⟩
        ∙ D.⋆Assoc _ _ _
        ∙ D.⟨ refl ⟩⋆⟨ f .snd .isIso.ret ⟩
        ∙ D.⋆IdR _
        ∙ sym (D.⋆IdL _))
        (D.⋆Assoc _ _ _
        ∙ D.⟨ refl ⟩⋆⟨ F×.×β₂ ⟩
        ∙ sym (D.⋆Assoc _ _ _)
        ∙ D.⟨ G×.×β₂ ⟩⋆⟨ refl ⟩
        ∙ D.⋆Assoc _ _ _
        ∙ D.⟨ refl ⟩⋆⟨ g .snd .isIso.ret ⟩
        ∙ D.⋆IdR _
        ∙ sym (D.⋆IdL _))

      isUniv : isUniversalᴰ F,G-IsoC _ _
        (CartesianCategory.bp (FCC.FreeCartesianCategory Base Q) (A , B))
        ((sym G×.×β₁ , tt) , (sym G×.×β₂ , tt))
      isUniv Γ Γᴰ .inv (u₁ , u₂) ((sq₁ , _) , (sq₂ , _)) .fst =
        G×.,p-extensionality
          (D.⋆Assoc _ _ _
          ∙ D.⟨ refl ⟩⋆⟨ G×.×β₁ ⟩
          ∙ sym (D.⋆Assoc _ _ _)
          ∙ D.⟨ sym (F .F-seq _ _) ∙ cong (F .F-hom) FCC×.×β₁ ⟩⋆⟨ refl ⟩
          ∙ sq₁
          ∙ D.⟨ refl ⟩⋆⟨ sym (cong (G .F-hom) FCC×.×β₁) ∙ G .F-seq _ _ ⟩
          ∙ sym (D.⋆Assoc _ _ _))
          (D.⋆Assoc _ _ _
          ∙ D.⟨ refl ⟩⋆⟨ G×.×β₂ ⟩
          ∙ sym (D.⋆Assoc _ _ _)
          ∙ D.⟨ sym (F .F-seq _ _) ∙ cong (F .F-hom) FCC×.×β₂ ⟩⋆⟨ refl ⟩
          ∙ sq₂
          ∙ D.⟨ refl ⟩⋆⟨ sym (cong (G .F-hom) FCC×.×β₂) ∙ G .F-seq _ _ ⟩
          ∙ sym (D.⋆Assoc _ _ _))
      isUniv Γ Γᴰ .inv _ _ .snd = tt
      isUniv Γ Γᴰ .rightInv _ _ =
        isProp→PathP (λ _ → isProp×
          (isPropΣ (D.isSetHom _ _) λ _ → isPropUnit)
          (isPropΣ (D.isSetHom _ _) λ _ → isPropUnit)) _ _
      isUniv Γ Γᴰ .leftInv _ _ =
        isProp→PathP (λ _ → isPropΣ (D.isSetHom _ _) λ _ → isPropUnit) _ _

    -- A global section of the IsoComma gives a natural isomorphism
    sectionToNatIso : GlobalSection (F,G-IsoC .ChosenReindCategoryᴰ.Cᴰ) →
      NatIso F G
    sectionToNatIso S .NatIso.trans .NatTrans.N-ob x = S .F-obᴰ x .fst
    sectionToNatIso S .NatIso.trans .NatTrans.N-hom f = S .F-homᴰ f .fst
    sectionToNatIso S .NatIso.nIso x = S .F-obᴰ x .snd

    module _ (↑ᴰ : ∀ b → CartesianCategoryᴰ.Cᴰ.ob[_] CCCᴰF,G-IsoC (FCC.↑ b))
      (genᴰ : ∀ e → CartesianCategoryᴰ.Cᴰ.Hom[_][_,_] CCCᴰF,G-IsoC (FCC.gen e)
        (FCC.obᴰ Base Q CCCᴰF,G-IsoC ↑ᴰ (QuiverOver.dom Q e))
        (FCC.obᴰ Base Q CCCᴰF,G-IsoC ↑ᴰ (QuiverOver.cod Q e))) where
      FreeCartesianCatFunctor≅ : NatIso F G
      FreeCartesianCatFunctor≅ =
        sectionToNatIso (FCC.elim Base Q CCCᴰF,G-IsoC ↑ᴰ genᴰ)
