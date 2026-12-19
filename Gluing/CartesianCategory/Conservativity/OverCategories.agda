{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianCategory.Conservativity.OverCategories where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Quiver.Base
open import Cubical.Data.Quiver.More using (mapQuiverOver)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Limits.Cartesian.Base

import Cubical.Categories.Instances.Free.Category.Generated as FC
import Cubical.Categories.Instances.Free.CartesianCategory.Base as FCC

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Presheaf.LocallyCartesianClosed using
  (Pullbacks𝓟)
open import Cubical.Categories.Displayed.Instances.GenElt.Presheaves
open import Cubical.Categories.Presheaf.Base using (PresheafCategory)
open import Cubical.Categories.Presheaf.StrictHom

open import Gluing.Conservativity

private
  variable ℓQ : Level

open Category hiding (_⋆_)
open Functor
open Categoryᴰ
open Section

module _ (B : Type ℓQ) (Q : QuiverOver B ℓQ) where
  private module Q = QuiverOver Q

  FREE : Category _ _
  FREE = FC.FreeCat B Q

  private module FREE = Category FREE

  FREE-1,× : CartesianCategory _ _
  FREE-1,× = FCC.FreeCartesianCategory B (mapQuiverOver FCC.↑_ Q)

  private
    module FREE-1,× = CartesianCategory FREE-1,×
    ℓ = ℓQ

  ⊆ : Functor FREE FREE-1,×.C
  ⊆ = FC.rec B Q FREE-1,×.C FCC.↑_ FCC.gen

  extension : Functor FREE-1,×.C (PRESHEAF FREE _)
  extension = FCC.rec B (mapQuiverOver FCC.↑_ Q) (Cartesian-PRESHEAF FREE ℓQ)
    (YOStrict ⟅_⟆) λ f → YOStrict ⟪ FC.gen f ⟫

  commutes : YOStrict ≡ extension ∘F ⊆
  commutes = FC.FreeCatFunctor≡ B Q _ _ (λ _ → refl) (λ _ → refl)

  ⊆-Faithful : isFaithful ⊆
  ⊆-Faithful = isFaithful-YOStrict-factor commutes

  S : Section (nerve ⊆) (GENELT (PresheafCategory FREE ℓ))
  S = FCC.elimLocalComma B (mapQuiverOver FCC.↑_ Q) Id (nerve ⊆)
    IdentityAdjunction
    (Pullbacks𝓟 FREE ℓ)
    (ImageOb ⊆) λ e → ImageHom ⊆ (FC.gen e)

  ⊆-Full : isFull ⊆
  ⊆-Full o o' f =
    ∣ imagePreimage ⊆ (S .F-homᴰ f) (Category.id FREE , ⊆ .F-id) ∣₁

  ⊆-FullyFaithful : isFullyFaithful ⊆
  ⊆-FullyFaithful = isFull+Faithful→isFullyFaithful {F = ⊆} ⊆-Full ⊆-Faithful
