{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.Renamings where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Limits.CartesianClosed.Base
open import Cubical.Data.Quiver.Base using (QuiverOver)
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
  using (Ob; Hom; FreeCartesianClosedCategory)
import Cubical.Categories.Instances.Free.CartesianCategory.Base as FreeCC
open FreeCC using
  (↑_; ⊤; _×_; id; _⋆_; ⋆IdL; ⋆IdR; ⋆Assoc; π₁; π₂; ⟨_,_⟩; ×β₁; ×β₂; ×η)
open import Cubical.Categories.Instances.Free.CartesianCategory.Variables
  using (noArrows; normVar; normVar≡)

private
  variable ℓQ : Level

open Functor

module _ (B : Type ℓQ) (Q : QuiverOver (Ob B) ℓQ) where
  private
    module FREECCC = CartesianClosedCategory (FreeCartesianClosedCategory B Q)

  REN : Category ℓQ ℓQ
  REN = FreeCC.FreeCat (Ob B) (noArrows (Ob B))

  Ctx : Type ℓQ
  Ctx = FreeCC.Ob (Ob B)

  Ren : Ctx → Ctx → Type ℓQ
  Ren = FreeCC.Hom (Ob B) (noArrows (Ob B))

  Var : Ctx → Ob B → Type ℓQ
  Var = Cubical.Categories.Instances.Free.CartesianCategory.Variables.Var (Ob B)

  RenamingTerm : Functor REN FREECCC.C
  RenamingTerm = FreeCC.rec (Ob B) (noArrows (Ob B)) FREECCC.CC (λ A → A) λ ()

  contextType : Ctx → Ob B
  contextType = RenamingTerm .F-ob

  renamingTerm : ∀ {Δ Γ} → Ren Δ Γ → Hom B Q (contextType Δ) (contextType Γ)
  renamingTerm = RenamingTerm .F-hom

  Term : Ctx → Ob B → Type ℓQ
  Term Γ A = Hom B Q (contextType Γ) A

  ren : ∀ {Δ Γ A} → Ren Δ Γ → Var Γ A → Var Δ A
  ren ρ v = normVar (Ob B) _ (ρ ⋆ v)

  ren≡ : ∀ {Δ Γ A} (ρ : Ren Δ Γ) (v : Var Γ A) → ren ρ v ≡ ρ ⋆ v
  ren≡ ρ v = normVar≡ (Ob B) _ (ρ ⋆ v)

  renId : ∀ {Γ A} (v : Var Γ A) → ren id v ≡ v
  renId v = ren≡ id v ∙ ⋆IdL v

  ren⋆ : ∀ {Θ Δ Γ A} (σ : Ren Θ Δ) (ρ : Ren Δ Γ) (v : Var Γ A)
    → ren σ (ren ρ v) ≡ ren (σ ⋆ ρ) v
  ren⋆ σ ρ v = cong (normVar (Ob B) _)
    (cong (σ ⋆_) (ren≡ ρ v) ∙ sym (⋆Assoc σ ρ v))

  extendRenaming : ∀ {Δ Γ} A → Ren Δ Γ → Ren (Δ × (↑ A)) (Γ × (↑ A))
  extendRenaming A ρ = ⟨ π₁ ⋆ ρ , π₂ ⟩

  extend-id : ∀ {Γ} A → extendRenaming {Γ} A id ≡ id
  extend-id A = cong₂ ⟨_,_⟩ (⋆IdR π₁ ∙ sym (⋆IdL π₁)) (sym (⋆IdL π₂))
    ∙ sym (×η _)

  extend-seq : ∀ {Θ Δ Γ} A (σ : Ren Θ Δ) (ρ : Ren Δ Γ)
    → extendRenaming A σ ⋆ extendRenaming A ρ ≡ extendRenaming A (σ ⋆ ρ)
  extend-seq A σ ρ = ×η _
    ∙ cong₂ ⟨_,_⟩
        (⋆Assoc σ⁺ ρ⁺ π₁ ∙ cong (σ⁺ ⋆_) (×β₁ _ _) ∙ sym (⋆Assoc σ⁺ π₁ ρ)
          ∙ cong (_⋆ ρ) (×β₁ _ _) ∙ ⋆Assoc π₁ σ ρ)
        (⋆Assoc σ⁺ ρ⁺ π₂ ∙ cong (σ⁺ ⋆_) (×β₂ _ _) ∙ ×β₂ _ _)
    where
    σ⁺ = extendRenaming A σ
    ρ⁺ = extendRenaming A ρ

  wkRen : ∀ {Γ} A → Ren (Γ × (↑ A)) Γ
  wkRen A = π₁

  vz : ∀ {Γ A} → Var (Γ × (↑ A)) A
  vz = π₂

  weakening-natural : ∀ {Δ Γ} A (ρ : Ren Δ Γ)
    → extendRenaming A ρ ⋆ wkRen A ≡ wkRen A ⋆ ρ
  weakening-natural A ρ = ×β₁ _ _

  vs : ∀ {Γ A B} → Var Γ A → Var (Γ × (↑ B)) A
  vs v = π₁ ⋆ v
