{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.NbE.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation.Base hiding (_⇒_)
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Nerve
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.CartesianClosed.Base
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import
  Cubical.Categories.Instances.Free.CartesianClosedCategory.UncurriedElim
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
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
  variable ℓQ ℓQ' : Level

open Functor
open NatTrans

module _ (Q : ×⇒Quiver ℓQ ℓQ') where
  private
    module Q = ×⇒Quiver Q
    module FREECCC = CartesianClosedCategory (FreeCartesianClosedCategory Q)
    ℓ = ℓ-max ℓQ ℓQ'
    module GenElt = Categoryᴰ (GENELT (PresheafCategory (REN Q) ℓ))

  NbEMotive : CartesianClosedCategoryᴰ (FreeCartesianClosedCategory Q) _ _
  NbEMotive = elimLocalCommaMotive Q (𝓟-CC (REN Q) ℓQ') Id
    ( nerve (RenamingTerm Q)
    , RightAdjointProf-pres-bp (RenamingTerm Q) FREECCC.bp)
    IdentityAdjunction (Pullbacks𝓟 (REN Q) _) (SliceExponentials𝓟 (REN Q) ℓQ')
    (SliceExponentials→DependentProducts _ (Pullbacks𝓟 (REN Q) _)
      (SliceExponentials𝓟 (REN Q) ℓQ'))

module NfPresheaf (Q : ×⇒Quiver ℓQ ℓQ') where
  private
    module Q = ×⇒Quiver Q
    ℓ = ℓ-max ℓQ ℓQ'
    module GenElt = Categoryᴰ (GENELT (PresheafCategory (REN Q) ℓ))

  NfPsh : Q.obExpr → Presheaf (REN Q) ℓ
  NfPsh A .F-ob Γ = Nf Q Γ A , isSetNf
  NfPsh A .F-hom = renNf Q
  NfPsh A .F-id = funExt (renNf-id Q)
  NfPsh A .F-seq f g = funExt λ n → sym (renNf-seq Q g f n)

  Nf[_] : ∀ A → GenElt.ob[ nerve (RenamingTerm Q) ⟅ A ⟆ ]
  Nf[ A ] .fst = NfPsh A
  Nf[ A ] .snd .N-ob _ = ⌈_⌉ Q
  Nf[ A ] .snd .N-hom ρ = funExt (renNf-natural Q ρ)

module _ (Q : ×⇒Quiver ℓQ ℓQ') where
  private
    module Q = ×⇒Quiver Q
    ℓ = ℓ-max ℓQ ℓQ'
    module GenElt = Categoryᴰ (GENELT (PresheafCategory (REN Q) ℓ))
    module Motive = CartesianClosedCategoryᴰ (NbEMotive Q)

  module _ (A B : Q.obExpr)
    (X : GenElt.ob[ nerve (RenamingTerm Q) ⟅ A ⟆ ])
    (Y : GenElt.ob[ nerve (RenamingTerm Q) ⟅ B ⟆ ]) {Γ} where
    private
      XY = Motive.bpᴰ X Y .fst
    module _ (z : ⟨ XY .fst .F-ob Γ ⟩) where
      pairBase = z .fst .fst .fst .snd
      cX : ⟨ X .fst .F-ob Γ ⟩
      cX = z .fst .fst .fst .fst
      cY : ⟨ Y .fst .F-ob Γ ⟩
      cY = z .fst .snd .fst .fst
      eX : X .snd .N-ob Γ cX ≡ pairBase ⋆ₑ π₁
      eX = z .fst .fst .snd
      eY : Y .snd .N-ob Γ cY ≡ pairBase ⋆ₑ π₂
      eY = z .fst .snd .snd ∙ cong (_⋆ₑ π₂) (sym (z .snd))
