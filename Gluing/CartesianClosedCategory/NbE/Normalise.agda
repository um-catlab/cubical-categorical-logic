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
open import Gluing.CartesianClosedCategory.NbE.Neutral
open import Gluing.CartesianClosedCategory.NbE.Reify

private
  variable ℓQ ℓQ' : Level

open Functor
open NatTrans
open Section

module _ (Q : ×⇒Quiver ℓQ ℓQ') where
  open NfPresheaf Q
  open NePresheaf Q

  private
    module Q = ×⇒Quiver Q
    ℓ = ℓ-max ℓQ ℓQ'
    N = nerve (RenamingTerm Q)
    rT = renamingTerm Q
    module RENCC = CartesianCategory (FreeCartesianCategory (RenQuiver Q))
    ctx = contextType Q
    module GL = ChosenReindNotation
      (reindexChosenReind (GENELTReind (PresheafCategory (REN Q) ℓ)) N)

  ı-hom : ∀ e → GL.Hom[ ↑ₑ e ][ Gl Q (Q.dom e)
    , Gl Q (Q.cod e) ]
  ı-hom e = GL.reind⟨ ⋆ₑIdR _ ∙ ⋆ₑIdL _ ⟩
    ((reify Q (Q.dom e) GL.⋆ᴰ genNe Q e)
      GL.⋆ᴰ reflect Q (Q.cod e))

  ı : Interpᴰ Q (NbEMotive Q)
  ı = interpᴰ (λ o → Nf[ ↑ o ]) ı-hom

  NbESection : Section N (GENELT (PresheafCategory (REN Q) ℓ))
  NbESection = elimLocalComma Q (𝓟-CC (REN Q) ℓQ') Id
    (N , RightAdjointProf-pres-bp (RenamingTerm Q) _) IdentityAdjunction
    (Pullbacks𝓟 (REN Q) _) (SliceExponentials𝓟 (REN Q) ℓQ')
    (SliceExponentials→DependentProducts _ (Pullbacks𝓟 (REN Q) _)
      (SliceExponentials𝓟 (REN Q) ℓQ')) ı

  reflectRenaming : ∀ {Δ} Γ (ρ : Ren Q Δ Γ)
    → fiber (Gl Q (ctx Γ) .snd .N-ob Δ) (rT ρ)
  reflectRenaming (↑ A) ρ = reflect Q A .fst .N-ob _ x
    , (λ i → reflect Q A .snd i .N-ob _ x)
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
      envElt : fst (Gl Q (ctx Γ) .fst .F-ob Γ)
      envElt = reflectRenaming Γ RENCC.id .fst

      value : fst (Gl Q A .fst .F-ob Γ)
      value = NbESection .F-homᴰ t .fst .N-ob Γ envElt

    normalise : Nf Q Γ A
    normalise = reify Q A .fst .N-ob Γ value

    soundness : ⌈_⌉ Q normalise ≡ t
    soundness = quoteNf≡ Q A (reify Q A) value
      ∙ (λ i → NbESection .F-homᴰ t .snd i .N-ob Γ envElt)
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
