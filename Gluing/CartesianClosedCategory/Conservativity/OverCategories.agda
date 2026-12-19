{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.Conservativity.OverCategories where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Quiver.Base
open import Cubical.Data.Quiver.More using (mapQuiverOver)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Presheaf
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.CartesianClosed.Base

import Cubical.Categories.Instances.Free.Category.Generated as FC
import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base as FCCC

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Limits.LocallyCartesianClosed
  using (SliceExponentials→DependentProducts)
open import Cubical.Categories.Presheaf.LocallyCartesianClosed
  using (Pullbacks𝓟 ; SliceExponentials𝓟)
open import Cubical.Categories.Displayed.Instances.GenElt.Presheaves
open import Cubical.Categories.Presheaf.CCC
open import Cubical.Categories.Presheaf.StrictHom
open import Cubical.Categories.Presheaf.Nerve using (RightAdjointProf-pres-bp)
open import Cubical.Categories.Limits.BinProduct.More

open import Gluing.Conservativity

private
  variable ℓQ : Level

open Category hiding (_⋆_)
open Functor
open Categoryᴰ
open Section
open NatTrans

module _ (B : Type ℓQ) (Q : QuiverOver B ℓQ) where
  private
    module Q = QuiverOver Q
    ×⇒Q = mapQuiverOver FCCC.↑_ Q

  FREE : Category _ _
  FREE = FC.FreeCat B Q

  private module FREE = Category FREE

  FREE-1,×,⇒ : CartesianClosedCategory _ _
  FREE-1,×,⇒ = FCCC.FreeCartesianClosedCategory B ×⇒Q

  private
    module FREE-1,×,⇒ = CartesianClosedCategory FREE-1,×,⇒
    ℓ = ℓQ

  ⊆ : Functor FREE FREE-1,×,⇒.C
  ⊆ = FC.rec B Q FREE-1,×,⇒.C FCCC.↑_ FCCC.gen

  extension : Functor FREE-1,×,⇒.C (PRESHEAF FREE _)
  extension = FCCC.rec B ×⇒Q (CCC-PRESHEAF FREE ℓQ)
    (YOStrict ⟅_⟆) λ f → YOStrict ⟪ FC.gen f ⟫

  commutes : YOStrict ≡ extension ∘F ⊆
  commutes = FC.FreeCatFunctor≡ B Q _ _ (λ _ → refl) (λ _ → refl)

  ⊆-Faithful : isFaithful ⊆
  ⊆-Faithful = isFaithful-YOStrict-factor commutes

  private
    nerve-pres-bp :
      preservesProvidedBinProducts (nerve ⊆)
       (FREE-1,×,⇒.CC .CartesianCategory.bp)
    nerve-pres-bp =
      RightAdjointProf-pres-bp ⊆ (FREE-1,×,⇒.CC .CartesianCategory.bp)

  S : Section (nerve ⊆) (GENELT (PresheafCategory FREE ℓ))
  S = FCCC.elimLocalComma B ×⇒Q (𝓟-CC FREE ℓ-zero) Id (nerve ⊆ , nerve-pres-bp)
    IdentityAdjunction (Pullbacks𝓟 FREE _) (SliceExponentials𝓟 FREE ℓ-zero)
    (SliceExponentials→DependentProducts _ (Pullbacks𝓟 FREE _)
      (SliceExponentials𝓟 FREE ℓ-zero))
    (ImageOb ⊆) λ e → ImageHom ⊆ (FC.gen e)

  ⊆-Full : isFull ⊆
  ⊆-Full o o' f =
    ∣ imagePreimage ⊆ (S .F-homᴰ f) (Category.id FREE , ⊆ .F-id) ∣₁

  ⊆-FullyFaithful : isFullyFaithful ⊆
  ⊆-FullyFaithful = isFull+Faithful→isFullyFaithful {F = ⊆} ⊆-Full ⊆-Faithful
