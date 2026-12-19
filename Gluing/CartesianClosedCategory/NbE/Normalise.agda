{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.NbE.Normalise where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)

open import Cubical.Data.Sigma hiding (_×_)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Quiver.Base

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation.Base hiding (_⇒_)
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Nerve
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.CartesianClosed.Base
open import Cubical.Categories.Exponentials.Preservation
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
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Cubical.Categories.Instances.Free.CartesianCategory.ProductQuiver
  using (_×_; ↑_; ⊤)
open import Cubical.Categories.Instances.Free.CartesianCategory.Base
  using (FreeCartesianCategory)
open import Cubical.Categories.Instances.Free.CartesianCategory.Variables
  using (normVar; normVar≡)
open import
  Cubical.Categories.Instances.Free.CartesianClosedCategory.UncurriedElim

open import Gluing.Conservativity using (nerve)
open import Gluing.CartesianClosedCategory.Renamings
open import Gluing.CartesianClosedCategory.NormalForms
open import Gluing.CartesianClosedCategory.NbE.Base
open import Gluing.CartesianClosedCategory.NbE.Reify

private
  variable ℓQ ℓQ' : Level

open Functor
open NatTrans
open Section

module _ (Q : ×⇒Quiver ℓQ ℓQ') where
  private
    module Q = ×⇒Quiver Q
    module FREECCC = CartesianClosedCategory (FreeCartesianClosedCategory Q)
    ℓ = ℓ-max ℓQ ℓQ'
    rT = renamingTerm Q
    module RENCC = CartesianCategory (FreeCartesianCategory (RenQuiver Q))
    ctx = contextType Q
    IdCF = IdCartesianFunctor (FreeCartesianClosedCategory Q)

  open NfPresheaf Q
  open NerveGlue Q FREECCC.CC IdCF public
  open NerveReify Q FREECCC.CC IdCF
    (IdPreservesTerminal (FreeCartesianClosedCategory Q))
    (IdPreservesExponentials (FreeCartesianClosedCategory Q)) public

  NbESection : Section (NerveFunctor .fst)
    (GENELT (PresheafCategory (REN Q) ℓ))
  NbESection = elimLocalComma Q (𝓟-CC (REN Q) ℓQ') Id NerveFunctor
    IdentityAdjunction (Pullbacks𝓟 (REN Q) _) (SliceExponentials𝓟 (REN Q) ℓQ')
    (SliceExponentials→DependentProducts _ (Pullbacks𝓟 (REN Q) _)
      (SliceExponentials𝓟 (REN Q) ℓQ')) normalFormInterpretation

  reflectRenaming : ∀ {Δ} Γ (ρ : Ren Q Δ Γ)
    → fiber (Gl (ctx Γ) .snd .N-ob Δ) (rT ρ)
  reflectRenaming (↑ A) ρ = reflect A .fst .N-ob _ x
    , (λ i → reflect A .snd i .N-ob _ x)
      ∙ ⋆ₑIdR _
      ∙ cong rT (normVar≡ Q.obExpr _ ρ)
    where
    x : Ne Q _ A
    x = var (normVar Q.obExpr _ ρ)
  reflectRenaming (Γ × Γ') ρ =
    ( ( ((reflectRenaming Γ (ρ RENCC.⋆ RENCC.π₁) .fst , rT ρ)
        , reflectRenaming Γ (ρ RENCC.⋆ RENCC.π₁) .snd)
      , ((reflectRenaming Γ' (ρ RENCC.⋆ RENCC.π₂) .fst , rT ρ)
        , reflectRenaming Γ' (ρ RENCC.⋆ RENCC.π₂) .snd))
    , refl)
    , refl
  reflectRenaming ⊤ ρ = rT ρ , refl

  module _ Γ {A} (t : Term Q Γ A) where
    private
      envElt : fst (Gl (ctx Γ) .fst .F-ob Γ)
      envElt = reflectRenaming Γ RENCC.id .fst

      value : fst (Gl A .fst .F-ob Γ)
      value = NbESection .F-homᴰ t .fst .N-ob Γ envElt

    normalise : Nf Q Γ A
    normalise = reify A .fst .N-ob Γ value

    soundness : ⌈_⌉ Q normalise ≡ t
    soundness = quoteNf≡ A (Gl A) (reify A) {Γ} value
      ∙ quoteSquare t (Gl (ctx Γ)) (Gl A) (NbESection .F-homᴰ t) {Γ} envElt
      ∙ cong (_⋆ₑ t) (reflectRenaming Γ RENCC.id .snd) ∙ ⋆ₑIdL t

private
  module Examples where
    data Base : Type where
      a : Base

    Q : ×⇒Quiver ℓ-zero ℓ-zero
    Q .×⇒Quiver.ob = Base
    Q .×⇒Quiver.Q .QuiverOver.mor = ⊥
    Q .×⇒Quiver.Q .QuiverOver.dom ()
    Q .×⇒Quiver.Q .QuiverOver.cod ()

    Tm = Expr Q

    app' : ∀ {Γ A B} → Tm Γ (A ⇒ B) → Tm Γ A → Tm Γ B
    app' t u = ⟨ t , u ⟩ ⋆ₑ eval

    v₀ : ∀ {Γ A} → Tm (Γ × A) A
    v₀ = π₂

    v₁ : ∀ {Γ A B} → Tm ((Γ × A) × B) A
    v₁ = π₁ ⋆ₑ π₂

    v₂ : ∀ {Γ A B C} → Tm (((Γ × A) × B) × C) A
    v₂ = π₁ ⋆ₑ (π₁ ⋆ₑ π₂)

    z₁ : ∀ {Γ A B} → Var Q ((Γ × (↑ A)) × (↑ B)) A
    z₁ = vs Q (vz Q)

    x₀ : ∀ {Γ} → Nf Q (Γ × (↑ (↑ a))) (↑ a)
    x₀ = ne (var (vz Q))

    K : ∀ {Γ} A B → Tm Γ (A ⇒ (B ⇒ A))
    K A B = λ- (λ- v₁)

    S : ∀ {Γ} A B C → Tm Γ ((A ⇒ (B ⇒ C)) ⇒ ((A ⇒ B) ⇒ (A ⇒ C)))
    S A B C = λ- (λ- (λ- (app' (app' v₂ v₀) (app' v₁ v₀))))

    _ : normalise Q ⊤ (app' (app' (S (↑ a) ((↑ a) ⇒ (↑ a)) (↑ a))
          (K (↑ a) ((↑ a) ⇒ (↑ a)))) (K (↑ a) (↑ a)))
      ≡ lam x₀
    _ = refl

    _ : normalise Q ⊤ {((↑ a) ⇒ (↑ a)) ⇒ ((↑ a) ⇒ (↑ a))}
          (λ- (λ- (app' v₁ (app' v₁ v₀))))
      ≡ lam (lam (ne (app (var z₁) (ne (app (var z₁) x₀)))))
    _ = refl

    _ : normalise Q (⊤ × (↑ ((↑ a) ⇒ (↑ a)))) v₀ ≡ lam (ne (app (var z₁) x₀))
    _ = refl
