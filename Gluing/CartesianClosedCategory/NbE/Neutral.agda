{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.NbE.Neutral where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation.Base hiding (_⇒_)
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Instances.GenElt.Presheaves

open import Gluing.Conservativity using (nerve)
open import Gluing.CartesianClosedCategory.Renamings
open import Gluing.CartesianClosedCategory.NormalForms
open import Gluing.CartesianClosedCategory.NbE.Base

private
  variable ℓQ ℓQ' : Level

open Functor
open NatTrans

module NePresheaf (Q : ×⇒Quiver ℓQ ℓQ') where
  private
    module Q = ×⇒Quiver Q
    ℓ = ℓ-max ℓQ ℓQ'
    module GenElt = Categoryᴰ (GENELT (PresheafCategory (REN Q) ℓ))

  NePsh : Q.obExpr → Presheaf (REN Q) ℓ
  NePsh A .F-ob Γ = Ne Q Γ A , isSetNe
  NePsh A .F-hom = renNe Q
  NePsh A .F-id = funExt (renNe-id Q)
  NePsh A .F-seq f g = funExt λ n → sym (renNe-seq Q g f n)

  Ne[_] : ∀ A → GenElt.ob[ nerve (RenamingTerm Q) ⟅ A ⟆ ]
  Ne[ A ] .fst = NePsh A
  Ne[ A ] .snd .N-ob _ = ⌈_⌉ₑ Q
  Ne[ A ] .snd .N-hom ρ = funExt (renNe-natural Q ρ)

module _ (Q : ×⇒Quiver ℓQ ℓQ') where
  private
    module Q = ×⇒Quiver Q
    module Motive = CartesianClosedCategoryᴰ (NbEMotive Q)

  open NfPresheaf Q
  open NePresheaf Q

  genNe : ∀ e → Motive.Cᴰ.Hom[ ↑ₑ e ][ Nf[ Q.dom e ] , Ne[ Q.cod e ] ]
  genNe e .fst .N-ob _ = gen e
  genNe e .fst .N-hom ρ = refl
  genNe e .snd = makeNatTransPath refl

  fstNe : ∀ {A B} → Motive.Cᴰ.Hom[ π₁ ][ Ne[ A × B ] , Ne[ A ] ]
  fstNe .fst .N-ob _ = fst'
  fstNe .fst .N-hom ρ = refl
  fstNe .snd = makeNatTransPath refl

  sndNe : ∀ {A B} → Motive.Cᴰ.Hom[ π₂ ][ Ne[ A × B ] , Ne[ B ] ]
  sndNe .fst .N-ob _ = snd'
  sndNe .fst .N-hom ρ = refl
  sndNe .snd = makeNatTransPath refl

  appNe : ∀ {A B}
    → Motive.Cᴰ.Hom[ eval ][ Motive.bpᴰ Ne[ A ⇒ B ] Nf[ A ] .fst , Ne[ B ] ]
  appNe {A} {B} .fst .N-ob _ z =
    app (cX Q (A ⇒ B) A Ne[ A ⇒ B ] Nf[ A ] z)
      (cY Q (A ⇒ B) A Ne[ A ⇒ B ] Nf[ A ] z)
  appNe .fst .N-hom ρ = refl
  appNe {A} {B} .snd = makeNatTransPath (funExt λ _ → funExt λ z →
    cong (_⋆ₑ eval)
      (cong₂ ⟨_,_⟩ (eX Q (A ⇒ B) A Ne[ A ⇒ B ] Nf[ A ] z)
        (eY Q (A ⇒ B) A Ne[ A ⇒ B ] Nf[ A ] z)
      ∙ sym ×η))
