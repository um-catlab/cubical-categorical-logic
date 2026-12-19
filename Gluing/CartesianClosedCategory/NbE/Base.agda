{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.NbE.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma hiding (_×_)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation.Base hiding (_⇒_)
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Nerve
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.CartesianClosed.Base
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Cubical.Categories.Instances.Free.CartesianCategory.ProductQuiver
  using (_×_)
open import
  Cubical.Categories.Instances.Free.CartesianClosedCategory.UncurriedElim
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.GenElt.Presheaves
open import Cubical.Categories.Presheaf.LocallyCartesianClosed
  using (Pullbacks𝓟 ; SliceExponentials𝓟)
open import Cubical.Categories.Presheaf.CCC using (𝓟-CC)
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Limits.LocallyCartesianClosed
  using (SliceExponentials→DependentProducts)

open import Gluing.Conservativity using (nerve)
open import Gluing.CartesianClosedCategory.Renamings
open import Gluing.CartesianClosedCategory.NormalForms

private
  variable ℓQ ℓQ' ℓD : Level

open Functor
open NatTrans

module NfPresheaf (Q : ×⇒Quiver ℓQ ℓQ') where
  NfPsh : ×⇒Quiver.obExpr Q → Presheaf (REN Q) (ℓ-max ℓQ ℓQ')
  NfPsh A .F-ob Γ = Nf Q Γ A , isSetNf
  NfPsh A .F-hom = renNf Q
  NfPsh A .F-id = funExt (renNf-id Q)
  NfPsh A .F-seq f g = funExt λ n → sym (renNf-seq Q g f n)

module NerveGlue (Q : ×⇒Quiver ℓQ ℓQ')
  (D : CartesianCategory ℓD (ℓ-max ℓQ ℓQ'))
  (F : CartesianFunctor
    (FreeCartesianClosedCategory Q .CartesianClosedCategory.CC)
    (D .CartesianCategory.C))
  where
  open NfPresheaf Q
  private
    module Q = ×⇒Quiver Q
    module FREECCC = CartesianClosedCategory (FreeCartesianClosedCategory Q)
    module D = CartesianCategory D
    ℓ = ℓ-max ℓQ ℓQ'
    R = REN Q
    module GenElt = Categoryᴰ (GENELT (PresheafCategory R ℓ))

  NerveFunctor : CartesianFunctor FREECCC.CC (PresheafCategory R ℓ)
  NerveFunctor = compCF {C = FREECCC.CC} {D = D}
    (nerve (F .fst ∘F RenamingTerm Q)
    , RightAdjointProf-pres-bp _ D.bp)
    F

  private
    G = NerveFunctor .fst

  NerveMotive :
    CartesianClosedCategoryᴰ (FreeCartesianClosedCategory Q) _ _
  NerveMotive = elimLocalCommaMotive Q (𝓟-CC R ℓQ') Id NerveFunctor
    IdentityAdjunction (Pullbacks𝓟 R _) (SliceExponentials𝓟 R ℓQ')
    (SliceExponentials→DependentProducts _ (Pullbacks𝓟 R _)
      (SliceExponentials𝓟 R ℓQ'))

  private
    module Motive = CartesianClosedCategoryᴰ NerveMotive
  module GL = ChosenReindNotation
    (reindexChosenReind (GENELTReind (PresheafCategory R ℓ)) G)

  module F⟨×⟩ (A B : Q.obExpr) = BinProductNotation
    (preservesUniversalElement→UniversalElement
      (preservesBinProdCones (F .fst) A B) (FREECCC.bp (A , B)) (F .snd A B))

  Nf[_] : ∀ A → GenElt.ob[ G ⟅ A ⟆ ]
  Nf[ A ] .fst = NfPsh A
  Nf[ A ] .snd .N-ob _ n = F .fst ⟪ ⌈_⌉ Q n ⟫
  Nf[ A ] .snd .N-hom ρ = funExt λ n →
    cong (F .fst ⟪_⟫) (renNf-natural Q ρ n) ∙ F .fst .F-seq _ _

  module _ (A B : Q.obExpr) (X : GenElt.ob[ G ⟅ A ⟆ ])
    (Y : GenElt.ob[ G ⟅ B ⟆ ]) {Γ} where
    private
      XY : Motive.Cᴰ.ob[ A × B ]
      XY = Motive.bpᴰ X Y .fst
    module _ (z : ⟨ XY .fst .F-ob Γ ⟩) where
      pairBase = z .fst .fst .fst .snd
      cX : ⟨ X .fst .F-ob Γ ⟩
      cX = z .fst .fst .fst .fst
      cY : ⟨ Y .fst .F-ob Γ ⟩
      cY = z .fst .snd .fst .fst
      eX : X .snd .N-ob Γ cX ≡ (G ⟪ π₁ ⟫) .N-ob Γ pairBase
      eX = z .fst .fst .snd
      eY : Y .snd .N-ob Γ cY ≡ (G ⟪ π₂ ⟫) .N-ob Γ pairBase
      eY = z .fst .snd .snd ∙ cong ((G ⟪ π₂ ⟫) .N-ob Γ) (sym (z .snd))

    pairElt : (x : ⟨ X .fst .F-ob Γ ⟩) (y : ⟨ Y .fst .F-ob Γ ⟩)
      → ⟨ XY .fst .F-ob Γ ⟩
    pairElt x y =
      ( ((x , pxy) , sym (F⟨×⟩.×β₁ A B))
      , ((y , pxy) , sym (F⟨×⟩.×β₂ A B)))
      , refl
      where
      pxy = F⟨×⟩._,p_ A B (X .snd .N-ob Γ x) (Y .snd .N-ob Γ y)

    pairElt-η : (z : ⟨ XY .fst .F-ob Γ ⟩) {x : ⟨ X .fst .F-ob Γ ⟩}
      {y : ⟨ Y .fst .F-ob Γ ⟩}
      → cX z ≡ x → cY z ≡ y → z ≡ pairElt x y
    pairElt-η z {x} {y} p q = ΣPathPProp (λ _ → isSetAt (A × B) _ _)
      (ΣPathP
        ( ΣPathPProp (λ _ → isSetAt A _ _) (ΣPathP (p , b))
        , ΣPathPProp (λ _ → isSetAt B _ _) (ΣPathP (q , sym (z .snd) ∙ b))))
      where
      isSetAt : ∀ C → isSet ⟨ (G ⟅ C ⟆) .F-ob Γ ⟩
      isSetAt C = (G ⟅ C ⟆) .F-ob Γ .snd
      b : pairBase z
        ≡ F⟨×⟩._,p_ A B (X .snd .N-ob Γ x) (Y .snd .N-ob Γ y)
      b = sym (F⟨×⟩.,p≡ A B
        (sym (cong (X .snd .N-ob Γ) p) ∙ eX z)
        (sym (cong (Y .snd .N-ob Γ) q) ∙ eY z))

  module _ {A B} (f : Expr Q A B) (P : GenElt.ob[ G ⟅ A ⟆ ])
    (P' : GenElt.ob[ G ⟅ B ⟆ ]) (φ : GL.Hom[ f ][ P , P' ]) {Γ}
    (z : ⟨ P .fst .F-ob Γ ⟩) where
    quoteSquare : P' .snd .N-ob Γ (φ .fst .N-ob Γ z)
      ≡ (G ⟪ f ⟫) .N-ob Γ (P .snd .N-ob Γ z)
    quoteSquare i = φ .snd i .N-ob Γ z

    homNatural : ∀ {Δ} (ρ : R [ Δ , Γ ])
      → φ .fst .N-ob Δ (P .fst .F-hom ρ z)
        ≡ P' .fst .F-hom ρ (φ .fst .N-ob Γ z)
    homNatural ρ = funExt⁻ (φ .fst .N-hom ρ) z

  module _ (A : Q.obExpr) (P : GenElt.ob[ G ⟅ A ⟆ ])
    (φ : GL.Hom[ idₑ {Γ = A} ][ P , Nf[ A ] ])
    {Γ} (z : ⟨ P .fst .F-ob Γ ⟩) where
    quoteNf≡ : F .fst ⟪ ⌈_⌉ Q (φ .fst .N-ob Γ z) ⟫ ≡ P .snd .N-ob Γ z
    quoteNf≡ = quoteSquare (idₑ {Γ = A}) P Nf[ A ] φ {Γ} z
      ∙ cong (P .snd .N-ob Γ z D.⋆_) (F .fst .F-id) ∙ D.⋆IdR _
