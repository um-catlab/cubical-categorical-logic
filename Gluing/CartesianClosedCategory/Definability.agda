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
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Cubical.Categories.Instances.Free.CartesianCategory.ProductQuiver
  using (_×_; ↑_; ⊤)
open import
  Cubical.Categories.Instances.Free.CartesianClosedCategory.UncurriedElim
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
  variable ℓQ ℓQ' ℓD : Level

open Functor
open NatTrans
open Section

module _ (Q : ×⇒Quiver ℓQ ℓQ')
  (D : CartesianClosedCategory ℓD (ℓ-max ℓQ ℓQ'))
  (ı : Interpᴰ Q (weakenCCC (FreeCartesianClosedCategory Q) D))
  where
  private
    module Q = ×⇒Quiver Q
    module FREECCC = CartesianClosedCategory (FreeCartesianClosedCategory Q)
    module D = CartesianClosedCategory D
    ℓ = ℓ-max ℓQ ℓQ'
    R = REN Q

  Semantics : Functor FREECCC.C D.C
  Semantics = rec Q D ı

  ⟦_⟧ : ∀ {Γ A} → Term Q Γ A
    → D.C [ Semantics ⟅ contextType Q Γ ⟆ , Semantics ⟅ A ⟆ ]
  ⟦ t ⟧ = Semantics ⟪ t ⟫

  CartesianSemantics : CartesianFunctor FREECCC.CC D.C
  CartesianSemantics .fst = Semantics
  CartesianSemantics .snd A B =
    D.bp (Semantics ⟅ A ⟆ , Semantics ⟅ B ⟆) .UniversalElement.universal

  SemanticsPreservesTerminal : preservesTerminal' Semantics FREECCC.term
  SemanticsPreservesTerminal = D.term .UniversalElement.universal

  SemanticsPreservesExponentials :
    preservesExponentials (FreeCartesianClosedCategory Q) D.CC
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

  open NerveGlue Q D.CC CartesianSemantics public
  open NerveReify Q D.CC CartesianSemantics SemanticsPreservesTerminal
    SemanticsPreservesExponentials public

  logicalRelation : Interpᴰ Q NerveMotive
    → Section (NerveFunctor .fst) (GENELT (PresheafCategory R ℓ))
  logicalRelation = elimLocalComma Q (𝓟-CC R ℓQ') Id NerveFunctor
    IdentityAdjunction (Pullbacks𝓟 R _) (SliceExponentials𝓟 R ℓQ')
    (SliceExponentials→DependentProducts _ (Pullbacks𝓟 R _)
      (SliceExponentials𝓟 R ℓQ'))

  module _ (ıᴰ : Interpᴰ Q NerveMotive) where
    Invariant : ∀ A → D.C [ Semantics ⟅ ⊤ ⟆ , Semantics ⟅ A ⟆ ] → Type ℓ
    Invariant A d = fiber
      (elimOb Q NerveMotive (Interpᴰ.ı-ob ıᴰ) A .snd .N-ob ⊤) d

    invariant : ∀ {A} (t : Term Q ⊤ A) → Invariant A ⟦ t ⟧
    invariant t .fst = logicalRelation ıᴰ .F-homᴰ t .fst .N-ob ⊤ D.id
    invariant t .snd =
      (λ i → logicalRelation ıᴰ .F-homᴰ t .snd i .N-ob ⊤ D.id)
      ∙ D.⟨ D.𝟙extensionality ⟩⋆⟨ refl ⟩ ∙ D.⋆IdL _

  definable : ∀ A (d : D.C [ Semantics ⟅ ⊤ ⟆ , Semantics ⟅ A ⟆ ])
    → Invariant normalFormInterpretation A d
    → Σ[ t ∈ Nf Q ⊤ A ] ⟦ ⌈_⌉ Q t ⟧ ≡ d
  definable A d (z , p) =
    reify A .fst .N-ob ⊤ z , quoteNf≡ A (Gl A) (reify A) {⊤} z ∙ p

module _ (Q : ×⇒Quiver ℓQ ℓQ')
  (ı : Interpᴰ Q (weakenCCC (FreeCartesianClosedCategory Q)
    (SETCCC {ℓ-max ℓQ ℓQ'})))
  where
  definableSET : ∀ A (d : ⟨ Semantics Q SETCCC ı ⟅ A ⟆ ⟩)
    → Invariant Q SETCCC ı (normalFormInterpretation Q SETCCC ı) A (λ _ → d)
    → Σ[ t ∈ Nf Q ⊤ A ] ⟦_⟧ Q SETCCC ı (⌈_⌉ Q t) ≡ (λ _ → d)
  definableSET A d = definable Q SETCCC ı A (λ _ → d)

module _ (Q : ×⇒Quiver ℓQ ℓQ')
  (W : Category (ℓ-max ℓQ ℓQ') (ℓ-max ℓQ ℓQ'))
  (ı : Interpᴰ Q (weakenCCC (FreeCartesianClosedCategory Q)
    (𝓟-CCC W (ℓ-max ℓQ ℓQ'))))
  where
  private
    D = 𝓟-CCC W (ℓ-max ℓQ ℓQ')
    module D = CartesianClosedCategory D

  definable𝓟 : ∀ A (d : D.C [ Semantics Q D ı ⟅ ⊤ ⟆ , Semantics Q D ı ⟅ A ⟆ ])
    → Invariant Q D ı (normalFormInterpretation Q D ı) A d
    → Σ[ t ∈ Nf Q ⊤ A ] ⟦_⟧ Q D ı (⌈_⌉ Q t) ≡ d
  definable𝓟 = definable Q D ı
