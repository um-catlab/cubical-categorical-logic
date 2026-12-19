{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.Conservativity.OverCategories.Forded where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Quiver.Base
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Presheaf
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.CartesianClosed.Base

open import Cubical.Categories.Instances.Free.Category.Forded as FC
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Forded as FCCC
open import
  Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
  hiding (_×_)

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
  variable ℓQ ℓQ' : Level

open Category
open Functor
open Categoryᴰ
open Section
open NatTrans

module _ (Q : Quiver ℓQ ℓQ') where
  private
    module Q = QuiverOver (Q .snd)
    ×⇒Q = Quiver→×⇒Quiver Q
    module ×⇒Q = ×⇒Quiver ×⇒Q

  FREE : Category _ _
  FREE = FreeCat Q

  private module FREE = Category FREE

  FREE-1,×,⇒ : CartesianClosedCategory _ _
  FREE-1,×,⇒ = FreeCartesianClosedCategory ×⇒Q

  private
    module FREE-1,×,⇒ = CartesianClosedCategory FREE-1,×,⇒
    ℓ = ℓ-max ℓQ ℓQ'

  ı : FC.Interp Q FREE-1,×,⇒.C
  ı .HetQG._$g_ = ↑_
  ı .HetQG._<$g>_ = FCCC.↑ₑ ×⇒Q

  ⊆ : Functor FREE FREE-1,×,⇒.C
  ⊆ = FC.rec Q ı

  extension : Functor FREE-1,×,⇒.C (PRESHEAF FREE _)
  extension = FCCC.rec ×⇒Q (CCC-PRESHEAF FREE (ℓ-max ℓQ ℓQ'))
    (mkElimInterpᴰ (YOStrict ⟅_⟆) λ f → YOStrict ⟪ ⇑ _ f ⟫)

  commutes : YOStrict ≡ extension ∘F ⊆
  commutes = FreeCatFunctor≡ Q _ _
    (record { _$gᴰ_ = λ _ → refl ; _<$g>ᴰ_ = λ _ → refl })

  ⊆-Faithful : isFaithful ⊆
  ⊆-Faithful = isFaithful-YOStrict-factor commutes

  private
    nerve-pres-bp :
      preservesProvidedBinProducts (nerve ⊆)
       (FREE-1,×,⇒.CC .CartesianCategory.bp)
    nerve-pres-bp =
      RightAdjointProf-pres-bp ⊆ (FREE-1,×,⇒.CC .CartesianCategory.bp)

  S : Section (nerve ⊆) (GENELT (PresheafCategory FREE ℓ))
  S = FCCC.elimLocalComma ×⇒Q (𝓟-CC FREE ℓ-zero) Id (nerve ⊆ , nerve-pres-bp)
    IdentityAdjunction (Pullbacks𝓟 FREE _) (SliceExponentials𝓟 FREE ℓ-zero)
    (SliceExponentials→DependentProducts _ (Pullbacks𝓟 FREE _)
      (SliceExponentials𝓟 FREE ℓ-zero))
    (mkElimInterpᴰ (ImageOb ⊆) λ e → ImageHom ⊆ (FC.⇑ Q e))

  ⊆-Full : isFull ⊆
  ⊆-Full o o' f = ∣ imagePreimage ⊆ (S .F-homᴰ f) (FREE .id , ⊆ .F-id) ∣₁

  ⊆-FullyFaithful : isFullyFaithful ⊆
  ⊆-FullyFaithful = isFull+Faithful→isFullyFaithful {F = ⊆} ⊆-Full ⊆-Faithful
