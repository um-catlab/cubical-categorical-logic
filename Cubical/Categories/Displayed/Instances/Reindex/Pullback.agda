{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Reindex.Pullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv.Dependent.More
open import Cubical.Foundations.Equiv.Dependent.ReindOver

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.TotalCategory

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.ChosenReind
import Cubical.Categories.Displayed.Reasoning as Reasoning
import Cubical.Categories.Displayed.Instances.Reindex.Base as Reindex

private
  variable
    ℓC ℓC' ℓD ℓD' ℓDᴰ ℓDᴰ' : Level

open Category
open Functor
open Functorᴰ

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (Dᴰ : Categoryᴰ D ℓDᴰ ℓDᴰ') (F : Functor C D)
  where
  private
    module C = Category C
    module D = Category D
    module Dᴰ = Categoryᴰ Dᴰ
    module ∫Dᴰ = Category (∫C Dᴰ)
    module R = Reasoning Dᴰ

  open Categoryᴰ

  PullbackReindex : Categoryᴰ C ℓDᴰ (ℓ-max ℓD' ℓDᴰ')
  PullbackReindex .ob[_] x = Dᴰ.ob[ F ⟅ x ⟆ ]
  PullbackReindex .Hom[_][_,_] {x} {y} f a b =
    Σ[ gᴰ ∈ ∫C Dᴰ [ (F ⟅ x ⟆ , a) , (F ⟅ y ⟆ , b) ] ] (gᴰ .fst ≡ F ⟪ f ⟫)
  PullbackReindex .idᴰ = ∫Dᴰ.id , sym (F .F-id)
  PullbackReindex ._⋆ᴰ_ (gᴰ , p) (hᴰ , q) =
    gᴰ ∫Dᴰ.⋆ hᴰ , cong₂ D._⋆_ p q ∙ sym (F .F-seq _ _)
  PullbackReindex .⋆IdLᴰ (gᴰ , p) =
    ΣPathPProp (λ _ → D.isSetHom _ _) (∫Dᴰ.⋆IdL gᴰ)
  PullbackReindex .⋆IdRᴰ (gᴰ , p) =
    ΣPathPProp (λ _ → D.isSetHom _ _) (∫Dᴰ.⋆IdR gᴰ)
  PullbackReindex .⋆Assocᴰ (gᴰ , p) (hᴰ , q) (kᴰ , r) =
    ΣPathPProp (λ _ → D.isSetHom _ _) (∫Dᴰ.⋆Assoc gᴰ hᴰ kᴰ)
  PullbackReindex .isSetHomᴰ =
    isSetΣ ∫Dᴰ.isSetHom (λ _ → isProp→isSet (D.isSetHom _ _))

  open ChosenReind
  open ChosenReindCategoryᴰ using (chosenReind)

  PullbackReindexReind : ChosenReindCategoryᴰ C ℓDᴰ (ℓ-max ℓD' ℓDᴰ')
  PullbackReindexReind .ChosenReindCategoryᴰ.Cᴰ = PullbackReindex
  PullbackReindexReind .chosenReind .homReind =
    ΣReindOver constReindOver substReindOver

  private
    module PullbackReindexReind = ChosenReindNotation PullbackReindexReind

  _ : ∀ {x y} {f g : C [ x , y ]} {a b} (e : f ≡ g)
    (φ : PullbackReindexReind.Hom[ f ][ a , b ])
    → PullbackReindexReind.reind⟨ e ⟩ φ .fst ≡ φ .fst
  _ = λ e φ → refl

  toPullbackReindex : Functorⱽ (Reindex.reindex Dᴰ F) PullbackReindex
  toPullbackReindex .F-obᴰ a = a
  toPullbackReindex .F-homᴰ {f = f} fᴰ = (F ⟪ f ⟫ , fᴰ) , refl
  toPullbackReindex .F-idᴰ =
    ΣPathPProp (λ _ → D.isSetHom _ _) (sym (R.reind-filler _ _))
  toPullbackReindex .F-seqᴰ fᴰ gᴰ =
    ΣPathPProp (λ _ → D.isSetHom _ _) (sym (R.reind-filler _ _))

  fromPullbackReindex : Functorⱽ PullbackReindex (Reindex.reindex Dᴰ F)
  fromPullbackReindex .F-obᴰ a = a
  fromPullbackReindex .F-homᴰ (gᴰ , p) = R.reind p (gᴰ .snd)
  fromPullbackReindex .F-idᴰ = refl
  fromPullbackReindex .F-seqᴰ (gᴰ , p) (hᴰ , q) = R.rectify $ R.≡out $
    sym (R.reind-filler _ _)
    ∙ R.⟨ R.reind-filler _ _ ⟩⋆⟨ R.reind-filler _ _ ⟩
    ∙ R.reind-filler _ _
