{-

  Proof-relevant λ-definability by Kripke logical relations of
  varying arity (Jung–Tiuryn), glued along the semantic nerve

-}
{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.Definability where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv using (fiber)

open import Cubical.Data.Sigma hiding (_×_)
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation.Base hiding (_⇒_ ; _⟦_⟧)
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Nerve
open import Cubical.Categories.Presheaf.Representable using (UniversalElement)
open import Cubical.Categories.Presheaf.LocallyCartesianClosed
  using (Pullbacks𝓟 ; SliceExponentials𝓟)
open import Cubical.Categories.Presheaf.CCC using (𝓟-CC ; 𝓟-CCC)
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Displayed.Instances.Comma.Properties using
  (CartesianClosedCategoryⱽComma)
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.CartesianClosed.Base
open import Cubical.Categories.Exponentials.Preservation
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Limits.LocallyCartesianClosed
  using (SliceExponentials→DependentProducts)
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Data.Quiver.Base using (QuiverOver)
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Cubical.Categories.Instances.Free.CartesianCategory.Base
  using (↑_; ⊤; _×_)
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.GenElt.Presheaves
open import Cubical.Categories.Displayed.Instances.Weaken.UncurriedProperties

open import Gluing.Conservativity using (nerve)
open import Gluing.CartesianClosedCategory.Renamings
open import Gluing.CartesianClosedCategory.NormalForms
open import Gluing.CartesianClosedCategory.NbE.Base
open import Gluing.CartesianClosedCategory.NbE.Reify

private
  variable ℓQ ℓD : Level

open Functor
open NatTrans
open Section

module _ (Base : Type ℓQ) (Q : QuiverOver (Ob Base) ℓQ)
  (D : CartesianClosedCategory ℓD (ℓQ))
  (↑D : Base → CartesianClosedCategory.ob D)
  (genD : ∀ e → CartesianClosedCategory.C D
    [ recOb Base Q D ↑D (QuiverOver.dom Q e)
      , recOb Base Q D ↑D (QuiverOver.cod Q e) ])
  where
  private
    module Q = QuiverOver Q
    module FREECCC =
      CartesianClosedCategory (FreeCartesianClosedCategory Base Q)
    module D = CartesianClosedCategory D
    R = REN Base Q

  Semantics : Functor FREECCC.C D.C
  Semantics = rec Base Q D ↑D genD

  ⟦_⟧ : ∀ {Γ A} → Term Base Q Γ A
    → D.C [ Semantics ⟅ contextType Base Q Γ ⟆ , Semantics ⟅ A ⟆ ]
  ⟦ t ⟧ = Semantics ⟪ t ⟫

  CartesianSemantics : CartesianFunctor FREECCC.CC D.C
  CartesianSemantics .fst = Semantics
  CartesianSemantics .snd A B =
    D.bp (Semantics ⟅ A ⟆ , Semantics ⟅ B ⟆) .UniversalElement.universal

  SemanticsPreservesTerminal : preservesTerminal' Semantics FREECCC.term
  SemanticsPreservesTerminal = D.term .UniversalElement.universal

  SemanticsPreservesExponentials :
    preservesExponentials (FreeCartesianClosedCategory Base Q) D.CC
      CartesianSemantics
  SemanticsPreservesExponentials A B = veryStrictlyPreservesUniversalElement
    (ExponentialComparison Semantics (λ Γ → FREECCC.bp (Γ , A))
      (λ X → D.bp (X , Semantics ⟅ A ⟆))
      (λ Γ → CartesianSemantics .snd Γ A) B)
    (FREECCC.exps A B) (SemanticExponential .UniversalElement.element)
    (SemanticExponential .UniversalElement.universal)
    (sym (comparisonElement Semantics (λ Γ → FREECCC.bp (Γ , A))
      (λ X → D.bp (X , Semantics ⟅ A ⟆)) (λ Γ → CartesianSemantics .snd Γ A)
      (FREECCC.exps A B)
      ∙ D.⟨ ×A.,p-extensionality (×A.×β₁ ∙ sym (D.⋆IdL _))
          (×A.×β₂ ∙ sym (D.⋆IdL _)) ⟩⋆⟨ refl ⟩
      ∙ D.⋆IdL _))
    where
    SemanticExponential = D.exps (Semantics ⟅ A ⟆) (Semantics ⟅ B ⟆)
    module ×A = BinProductNotation
      (D.bp (SemanticExponential .UniversalElement.vertex , Semantics ⟅ A ⟆))

  open NerveGlue Base Q D.CC CartesianSemantics public
  open NerveReify Base Q D.CC CartesianSemantics SemanticsPreservesTerminal
    SemanticsPreservesExponentials public

  module _
    (↑ᴰ : ∀ o → CartesianClosedCategoryᴰ.Cᴰ.ob[_] NerveMotive (↑ o)) where
    Invariant : ∀ A → D.C [ Semantics ⟅ ⊤ ⟆ , Semantics ⟅ A ⟆ ] → Type ℓQ
    Invariant A d = fiber (obᴰ Base Q NerveMotive ↑ᴰ A .snd .N-ob ⊤) d

    module _
      (genᴰ : ∀ e → CartesianClosedCategoryᴰ.Cᴰ.Hom[_][_,_] NerveMotive (gen e)
        (obᴰ Base Q NerveMotive ↑ᴰ (QuiverOver.dom Q e))
        (obᴰ Base Q NerveMotive ↑ᴰ (QuiverOver.cod Q e))) where
      logicalRelation : Section (NerveFunctor .fst)
        (GENELT (PresheafCategory R ℓQ))
      logicalRelation = elimLocal Base Q NerveFunctor
        (CartesianClosedCategoryⱽComma (𝓟-CC R ℓQ) Id IdentityAdjunction
          (Pullbacks𝓟 R _) (SliceExponentials𝓟 R ℓQ)
          (SliceExponentials→DependentProducts _ (Pullbacks𝓟 R _)
            (SliceExponentials𝓟 R ℓQ)))
        ↑ᴰ genᴰ

      invariant : ∀ {A} (t : Term Base Q ⊤ A) → Invariant A ⟦ t ⟧
      invariant t .fst = logicalRelation .F-homᴰ t .fst .N-ob ⊤ D.id
      invariant t .snd =
        (λ i → logicalRelation .F-homᴰ t .snd i .N-ob ⊤ D.id)
        ∙ D.⟨ D.𝟙extensionality ⟩⋆⟨ refl ⟩ ∙ D.⋆IdL _

  definable : ∀ A (d : D.C [ Semantics ⟅ ⊤ ⟆ , Semantics ⟅ A ⟆ ])
    → Invariant (λ o → Nf[ ↑ o ]) A d
    → Σ[ t ∈ Nf Base Q ⊤ A ] ⟦ ⌈_⌉ Base Q t ⟧ ≡ d
  definable A d (z , p) =
    reify A .fst .N-ob ⊤ z , quoteNf≡ A (Gl A) (reify A) {⊤} z ∙ p

module _ (Base : Type ℓQ) (Q : QuiverOver (Ob Base) ℓQ)
  (↑D : Base → hSet ℓQ)
  (genD : ∀ e → SET ℓQ [ recOb Base Q SETCCC ↑D (QuiverOver.dom Q e)
    , recOb Base Q SETCCC ↑D (QuiverOver.cod Q e) ])
  where
  definableSET : ∀ A (d : ⟨ Semantics Base Q SETCCC ↑D genD ⟅ A ⟆ ⟩)
    → Invariant Base Q SETCCC ↑D genD (λ o → Nf[_] Base Q SETCCC ↑D genD (↑ o))
      A (λ _ → d)
    → Σ[ t ∈ Nf Base Q ⊤ A ] ⟦_⟧ Base Q SETCCC ↑D genD (⌈_⌉ Base Q t) ≡
      (λ _ → d)
  definableSET A d = definable Base Q SETCCC ↑D genD A (λ _ → d)

module _ (Base : Type ℓQ) (Q : QuiverOver (Ob Base) ℓQ)
  (W : Category ℓQ ℓQ)
  (↑D : Base → CartesianClosedCategory.ob (𝓟-CCC W ℓQ))
  (genD : ∀ e → CartesianClosedCategory.C (𝓟-CCC W ℓQ)
    [ recOb Base Q (𝓟-CCC W ℓQ) ↑D (QuiverOver.dom Q e)
    , recOb Base Q (𝓟-CCC W ℓQ) ↑D (QuiverOver.cod Q e) ])
  where
  private
    D = 𝓟-CCC W ℓQ
    module D = CartesianClosedCategory D

  definable𝓟 : ∀ A
    (d : D.C
      [ Semantics Base Q D ↑D genD ⟅ ⊤ ⟆ , Semantics Base Q D ↑D genD ⟅ A ⟆ ])
    → Invariant Base Q D ↑D genD (λ o → Nf[_] Base Q D ↑D genD (↑ o)) A d
    → Σ[ t ∈ Nf Base Q ⊤ A ] ⟦_⟧ Base Q D ↑D genD (⌈_⌉ Base Q t) ≡ d
  definable𝓟 = definable Base Q D ↑D genD
