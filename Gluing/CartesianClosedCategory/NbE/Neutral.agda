{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.NbE.Neutral where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation.Base hiding (_⇒_)
open import Cubical.Categories.Presheaf.Base
open import Cubical.Data.Quiver.Base using (QuiverOver)
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Cubical.Categories.Instances.Free.CartesianCategory.Base
  using (↑_; ⊤; _×_)
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.CartesianClosed.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Instances.GenElt.Presheaves

open import Gluing.Conservativity using (nerve)
open import Gluing.CartesianClosedCategory.Renamings
open import Gluing.CartesianClosedCategory.NormalForms
open import Gluing.CartesianClosedCategory.NbE.Base

private
  variable ℓQ ℓD : Level

open Functor
open NatTrans

module NePresheaf (Base : Type ℓQ) (Q : QuiverOver (Ob Base) ℓQ) where
  NePsh : Ob Base → Presheaf (REN Base Q) (ℓQ)
  NePsh A .F-ob Γ = Ne Base Q Γ A , isSetNe
  NePsh A .F-hom = renNe Base Q
  NePsh A .F-id = funExt (renNe-id Base Q)
  NePsh A .F-seq f g = funExt λ n → sym (renNe-seq Base Q g f n)

module NerveNeutral (Base : Type ℓQ) (Q : QuiverOver (Ob Base) ℓQ)
  (D : CartesianCategory ℓD (ℓQ))
  (F : CartesianFunctor
    (FreeCartesianClosedCategory Base Q .CartesianClosedCategory.CC)
    (D .CartesianCategory.C))
  where
  open NePresheaf Base Q
  open NerveGlue Base Q D F
  private
    module Q = QuiverOver Q
    module D = CartesianCategory D
    G = NerveFunctor .fst
    module Motive = CartesianClosedCategoryᴰ NerveMotive
    module GenElt = Categoryᴰ (GENELT (PresheafCategory (REN Base Q) ℓQ))

  Ne[_] : ∀ A → GenElt.ob[ G ⟅ A ⟆ ]
  Ne[ A ] .fst = NePsh A
  Ne[ A ] .snd .N-ob _ n = F .fst ⟪ ⌈_⌉ₑ Base Q n ⟫
  Ne[ A ] .snd .N-hom ρ = funExt λ n →
    cong (F .fst ⟪_⟫) (renNe-natural Base Q ρ n) ∙ F .fst .F-seq _ _

  genNe : ∀ e → GL.Hom[ gen e ][ Nf[ Q.dom e ] , Ne[ Q.cod e ] ]
  genNe e .fst .N-ob _ = gen e
  genNe e .fst .N-hom ρ = refl
  genNe e .snd = makeNatTransPath (funExt λ _ → funExt λ _ → F .fst .F-seq _ _)

  fstNe : ∀ {A B} → GL.Hom[ π₁ ][ Ne[ A × B ] , Ne[ A ] ]
  fstNe .fst .N-ob _ = fst'
  fstNe .fst .N-hom ρ = refl
  fstNe .snd = makeNatTransPath (funExt λ _ → funExt λ _ → F .fst .F-seq _ _)

  sndNe : ∀ {A B} → GL.Hom[ π₂ ][ Ne[ A × B ] , Ne[ B ] ]
  sndNe .fst .N-ob _ = snd'
  sndNe .fst .N-hom ρ = refl
  sndNe .snd = makeNatTransPath (funExt λ _ → funExt λ _ → F .fst .F-seq _ _)

  appNe : ∀ {A B}
    → GL.Hom[ eval {A = A} {B = B} ][
      Motive.bpᴰ Ne[ A ⇒ B ] Nf[ A ] .fst , Ne[ B ] ]
  appNe {A} {B} .fst .N-ob _ z =
    app (cX (A ⇒ B) A Ne[ A ⇒ B ] Nf[ A ] z)
      (cY (A ⇒ B) A Ne[ A ⇒ B ] Nf[ A ] z)
  appNe .fst .N-hom ρ = refl
  appNe {A} {B} .snd = makeNatTransPath (funExt λ _ → funExt λ z →
    F .fst .F-seq _ _
    ∙ cong (D._⋆ F .fst ⟪ eval {A = A} {B = B} ⟫)
      (F⟨×⟩.,p-extensionality (A ⇒ B) A
        (sym (F .fst .F-seq _ _)
          ∙ cong (F .fst ⟪_⟫) (×β₁ _ _)
          ∙ eX (A ⇒ B) A Ne[ A ⇒ B ] Nf[ A ] z)
        (sym (F .fst .F-seq _ _)
          ∙ cong (F .fst ⟪_⟫) (×β₂ _ _)
          ∙ eY (A ⇒ B) A Ne[ A ⇒ B ] Nf[ A ] z)))
