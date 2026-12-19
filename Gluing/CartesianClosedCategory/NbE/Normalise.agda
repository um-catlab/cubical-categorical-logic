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
open import Cubical.Data.Quiver.Base using (QuiverOver)
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Cubical.Categories.Instances.Free.CartesianCategory.Base
  using (↑_; ⊤; _×_)
import Cubical.Categories.Instances.Free.CartesianCategory.Base as FreeCC
open import Cubical.Categories.Instances.Free.CartesianCategory.Variables
  using (noArrows; normVar; normVar≡)
open import Cubical.Categories.Displayed.Instances.Comma.Properties using
  (CartesianClosedCategoryⱽComma)

open import Gluing.Conservativity using (nerve)
open import Gluing.CartesianClosedCategory.Renamings
open import Gluing.CartesianClosedCategory.NormalForms
open import Gluing.CartesianClosedCategory.NbE.Base
open import Gluing.CartesianClosedCategory.NbE.Reify

private
  variable ℓQ : Level

open Functor
open NatTrans
open Section

module _ (Base : Type ℓQ) (Q : QuiverOver (Ob Base) ℓQ) where
  private
    module Q = QuiverOver Q
    module FREECCC =
      CartesianClosedCategory (FreeCartesianClosedCategory Base Q)
    rT = renamingTerm Base Q
    module RENCC =
      CartesianCategory
        (FreeCC.FreeCartesianCategory (Ob Base) (noArrows (Ob Base)))
    ctx = contextType Base Q
    IdCF = IdCartesianFunctor (FreeCartesianClosedCategory Base Q)

  open NfPresheaf Base Q
  open NerveGlue Base Q FREECCC.CC IdCF public
  open NerveReify Base Q FREECCC.CC IdCF
    (IdPreservesTerminal (FreeCartesianClosedCategory Base Q))
    (IdPreservesExponentials (FreeCartesianClosedCategory Base Q)) public

  NbESection : Section (NerveFunctor .fst)
    (GENELT (PresheafCategory (REN Base Q) ℓQ))
  NbESection = elimLocal Base Q NerveFunctor
    (CartesianClosedCategoryⱽComma (𝓟-CC (REN Base Q) ℓQ) Id IdentityAdjunction
      (Pullbacks𝓟 (REN Base Q) _) (SliceExponentials𝓟 (REN Base Q) ℓQ)
      (SliceExponentials→DependentProducts _ (Pullbacks𝓟 (REN Base Q) _)
        (SliceExponentials𝓟 (REN Base Q) ℓQ)))
    (λ o → Nf[ ↑ o ]) normalFormGen

  reflectRenaming : ∀ {Δ} Γ (ρ : Ren Base Q Δ Γ)
    → fiber (Gl (ctx Γ) .snd .N-ob Δ) (rT ρ)
  reflectRenaming (↑ A) ρ = reflect A .fst .N-ob _ x
    , (λ i → reflect A .snd i .N-ob _ x)
      ∙ ⋆IdR _
      ∙ cong rT (normVar≡ (Ob Base) _ ρ)
    where
    x : Ne Base Q _ A
    x = var (normVar (Ob Base) _ ρ)
  reflectRenaming (Γ × Γ') ρ =
    ( ( ((reflectRenaming Γ (ρ RENCC.⋆ RENCC.π₁) .fst , rT ρ)
        , reflectRenaming Γ (ρ RENCC.⋆ RENCC.π₁) .snd)
      , ((reflectRenaming Γ' (ρ RENCC.⋆ RENCC.π₂) .fst , rT ρ)
        , reflectRenaming Γ' (ρ RENCC.⋆ RENCC.π₂) .snd))
    , refl)
    , refl
  reflectRenaming ⊤ ρ = rT ρ , refl

  module _ Γ {A} (t : Term Base Q Γ A) where
    private
      envElt : fst (Gl (ctx Γ) .fst .F-ob Γ)
      envElt = reflectRenaming Γ RENCC.id .fst

      value : fst (Gl A .fst .F-ob Γ)
      value = NbESection .F-homᴰ t .fst .N-ob Γ envElt

    normalise : Nf Base Q Γ A
    normalise = reify A .fst .N-ob Γ value

    soundness : ⌈_⌉ Base Q normalise ≡ t
    soundness = quoteNf≡ A (Gl A) (reify A) {Γ} value
      ∙ quoteSquare t (Gl (ctx Γ)) (Gl A) (NbESection .F-homᴰ t) {Γ} envElt
      ∙ cong (_⋆ t) (reflectRenaming Γ RENCC.id .snd) ∙ ⋆IdL t

private
  module Examples where
    data Base : Type where
      a : Base

    Q : QuiverOver (Ob Base) ℓ-zero
    Q .QuiverOver.mor = ⊥
    Q .QuiverOver.dom ()
    Q .QuiverOver.cod ()

    Tm = Hom Base Q

    app' : ∀ {Γ A B} → Tm Γ (A ⇒ B) → Tm Γ A → Tm Γ B
    app' t u = ⟨ t , u ⟩ ⋆ eval

    v₀ : ∀ {Γ A} → Tm (Γ × A) A
    v₀ = π₂

    v₁ : ∀ {Γ A B} → Tm ((Γ × A) × B) A
    v₁ = π₁ ⋆ π₂

    v₂ : ∀ {Γ A B C} → Tm (((Γ × A) × B) × C) A
    v₂ = π₁ ⋆ (π₁ ⋆ π₂)

    z₁ : ∀ {Γ A B} → Var Base Q ((Γ × (↑ A)) × (↑ B)) A
    z₁ = vs Base Q (vz Base Q)

    x₀ : ∀ {Γ} → Nf Base Q (Γ × (↑ (↑ a))) (↑ a)
    x₀ = ne (var (vz Base Q))

    K : ∀ {Γ} A B → Tm Γ (A ⇒ (B ⇒ A))
    K A B = lam (lam v₁)

    S : ∀ {Γ} A B C → Tm Γ ((A ⇒ (B ⇒ C)) ⇒ ((A ⇒ B) ⇒ (A ⇒ C)))
    S A B C = lam (lam (lam (app' (app' v₂ v₀) (app' v₁ v₀))))

    _ : normalise Base Q ⊤ (app' (app' (S (↑ a) ((↑ a) ⇒ (↑ a)) (↑ a))
          (K (↑ a) ((↑ a) ⇒ (↑ a)))) (K (↑ a) (↑ a)))
      ≡ lam x₀
    _ = refl

    _ : normalise Base Q ⊤ {((↑ a) ⇒ (↑ a)) ⇒ ((↑ a) ⇒ (↑ a))}
          (lam (lam (app' v₁ (app' v₁ v₀))))
      ≡ lam (lam (ne (app (var z₁) (ne (app (var z₁) x₀)))))
    _ = refl

    _ : normalise Base Q (⊤ × (↑ ((↑ a) ⇒ (↑ a)))) v₀ ≡ lam
      (ne (app (var z₁) x₀))
    _ = refl
