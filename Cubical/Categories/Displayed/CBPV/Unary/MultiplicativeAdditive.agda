-- Multiplicative-additive unary CBPV categories: U and F types together
-- with finite value (co)products and finite computation products.
{-# OPTIONS --lossy-unification --prop #-}
module Cubical.Categories.Displayed.CBPV.Unary.MultiplicativeAdditive where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma

open import Cubical.Categories.Instances.WalkingArrow
  renaming (WalkingArrow to KIND; Vertex to Kind; l to 𝒱; r to 𝒞)
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Additive

private
  variable
    ℓ ℓ' ℓ'' ℓᴰ ℓᴰ' ℓᴰᴰ ℓᴰᴰ' : Level

MultAddCBPVCat : ∀ ℓ ℓ' → Type (ℓ-suc (ℓ-max ℓ ℓ'))
MultAddCBPVCat ℓ ℓ' = Σ[ C ∈ MultCBPVCat ℓ ℓ' ] hasAdd (C .fst)

MultAddCBPVCatEq : ∀ ℓ ℓ' → Type (ℓ-suc (ℓ-max ℓ ℓ'))
MultAddCBPVCatEq ℓ ℓ' = Σ[ C ∈ MultCBPVCatEq ℓ ℓ' ] hasAddEq (C .fst)

forgetMultAddEq : MultAddCBPVCatEq ℓ ℓ' → MultAddCBPVCat ℓ ℓ'
forgetMultAddEq C .fst = forgetEq (C .fst)
forgetMultAddEq C .snd = hasAddEq→hasAdd (C .fst .fst) (C .snd)

MultAddCBPVCatᴰ : ∀ (C : MultAddCBPVCat ℓ ℓ') ℓᴰ ℓᴰ' → Type _
MultAddCBPVCatᴰ C ℓᴰ ℓᴰ' =
  Σ[ Cᴰ ∈ MultCBPVCatᴰ (C .fst) ℓᴰ ℓᴰ' ]
    hasAddᴰ (ChosenReindCategoryᴰ.Cᴰ (Cᴰ .fst)) (C .snd)

module MultAddCBPVCatᴰNotation
  (C : MultAddCBPVCat ℓ ℓ') (Cᴰ : MultAddCBPVCatᴰ C ℓᴰ ℓᴰ') where
  open hasAddᴰNotation (ChosenReindCategoryᴰ.Cᴰ (Cᴰ .fst .fst)) (C .snd)
    (Cᴰ .snd) public

MultAddCBPVCatⱽ : ∀ (C : CBPVCat ℓ ℓ') ℓᴰ ℓᴰ' → Type _
MultAddCBPVCatⱽ C ℓᴰ ℓᴰ' =
  Σ[ Cⱽ ∈ MultCBPVCatⱽ C ℓᴰ ℓᴰ' ]
    hasAddⱽ (ChosenReindCategoryᴰ.Cᴰ (Cⱽ .fst))

MultAddCBPVCatⱽ→ᴰ : {C : MultAddCBPVCat ℓ ℓ'}
  → MultAddCBPVCatⱽ (C .fst .fst) ℓᴰ ℓᴰ'
  → MultAddCBPVCatᴰ C ℓᴰ ℓᴰ'
MultAddCBPVCatⱽ→ᴰ Cⱽ .fst = MultCBPVCatⱽ→ᴰ (Cⱽ .fst)
MultAddCBPVCatⱽ→ᴰ {C = C} Cⱽ .snd =
  hasAddⱽ→ᴰ (Cⱽ .fst .fst) (C .snd) (Cⱽ .snd)

module _ {C : MultAddCBPVCat ℓ ℓ'}
  (Cⱽ : MultAddCBPVCatⱽ (C .fst .fst) ℓᴰ ℓᴰ')
  {A₁ A₂ : ValueOb (C .fst .fst)}
  (A₁ᴰ : Categoryᴰ.ob[_] (ChosenReindCategoryᴰ.Cᴰ (Cⱽ .fst .fst)) (𝒱 , A₁))
  (A₂ᴰ : Categoryᴰ.ob[_] (ChosenReindCategoryᴰ.Cᴰ (Cⱽ .fst .fst)) (𝒱 , A₂))
  where

  MultAddCBPVCatⱽ→ᴰ-σ₁ =
    hasAddⱽ→ᴰ-σ₁ (Cⱽ .fst .fst) (C .snd) (Cⱽ .snd) A₁ᴰ A₂ᴰ

  MultAddCBPVCatⱽ→ᴰ-σ₂ =
    hasAddⱽ→ᴰ-σ₂ (Cⱽ .fst .fst) (C .snd) (Cⱽ .snd) A₁ᴰ A₂ᴰ

MultAddCBPVCatⱽReindex : {C : CBPVCat ℓ ℓ'} {D : CBPVCat ℓ'' ℓᴰ}
  → MultAddCBPVCatⱽ D ℓᴰᴰ ℓᴰᴰ'
  → Functorⱽ C D
  → MultAddCBPVCatⱽ C ℓᴰᴰ ℓᴰᴰ'
MultAddCBPVCatⱽReindex Dⱽ F .fst = MultCBPVCatⱽReindex (Dⱽ .fst) F
MultAddCBPVCatⱽReindex Dⱽ F .snd =
  hasAddⱽReindex (Dⱽ .fst .fst) (Dⱽ .snd) F
