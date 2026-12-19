{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianCategory.Conservativity.OverCategories.Forded where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Quiver.Base
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Limits.Cartesian.Base

open import Cubical.Categories.Instances.Free.Category.Forded as FC
open import Cubical.Categories.Instances.Free.CartesianCategory.Forded as FCC
open import
  Cubical.Categories.Instances.Free.CartesianCategory.ProductQuiver
  hiding (_×_)

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Presheaf.LocallyCartesianClosed using (Pullbacks𝓟)
open import Cubical.Categories.Displayed.Instances.GenElt.Presheaves
open import Cubical.Categories.Presheaf.Base using (PresheafCategory)
open import Cubical.Categories.Presheaf.StrictHom

open import Gluing.Conservativity

private
  variable ℓQ ℓQ' : Level

open Category
open Functor
open Categoryᴰ
open Section

module _ (Q : Quiver ℓQ ℓQ') where
  private module Q = QuiverOver (Q .snd)

  FREE : Category _ _
  FREE = FreeCat Q

  private module FREE = Category FREE

  FREE-1,× : CartesianCategory _ _
  FREE-1,× = FreeCartesianCategory (Quiver→×Quiver Q)

  private
    module FREE-1,× = CartesianCategory FREE-1,×
    ℓ = ℓ-max ℓQ ℓQ'

  ı : FC.Interp Q FREE-1,×.C
  ı .HetQG._$g_ = ↑_
  ı .HetQG._<$g>_ = FCC.↑ₑ (Quiver→×Quiver Q)

  ⊆ : Functor FREE FREE-1,×.C
  ⊆ = FC.rec Q ı

  extension : Functor FREE-1,×.C (PRESHEAF FREE _)
  extension = FCC.rec (Quiver→×Quiver Q) (Cartesian-PRESHEAF FREE (ℓ-max ℓQ ℓQ'))
    (mkElimInterpᴰ (YOStrict ⟅_⟆) λ f → YOStrict ⟪ ⇑ _ f ⟫)

  commutes : YOStrict ≡ extension ∘F ⊆
  commutes = FreeCatFunctor≡ Q _ _
    (record { _$gᴰ_ = λ _ → refl ; _<$g>ᴰ_ = λ _ → refl })

  ⊆-Faithful : isFaithful ⊆
  ⊆-Faithful = isFaithful-YOStrict-factor commutes

  S : Section (nerve ⊆) (GENELT (PresheafCategory FREE ℓ))
  S = FCC.elimLocalComma (Quiver→×Quiver Q) Id (nerve ⊆) IdentityAdjunction
    (Pullbacks𝓟 FREE ℓ)
    (mkElimInterpᴰ (ImageOb ⊆) λ e → ImageHom ⊆ (FC.⇑ Q e))

  ⊆-Full : isFull ⊆
  ⊆-Full o o' f = ∣ imagePreimage ⊆ (S .F-homᴰ f) (FREE .id , ⊆ .F-id) ∣₁

  ⊆-FullyFaithful : isFullyFaithful ⊆
  ⊆-FullyFaithful = isFull+Faithful→isFullyFaithful {F = ⊆} ⊆-Full ⊆-Faithful
