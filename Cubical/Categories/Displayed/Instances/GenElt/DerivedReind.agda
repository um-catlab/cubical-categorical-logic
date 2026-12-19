{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.GenElt.DerivedReind where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Comma
open import Cubical.Categories.Displayed.Instances.Graph.ChosenReind
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.TotalCategory.ChosenReind
open import Cubical.Categories.Displayed.Instances.Functor.ChosenReind
open import Cubical.Categories.Displayed.Instances.BinProduct.ChosenReind

private
  variable
    ℓC ℓC' ℓD ℓD' ℓCᴰ ℓCᴰ' : Level

module _ (C : Category ℓC ℓC') where
  private
    module GENELTReind = ChosenReindNotation (GENELTReind C)
    module CommaIdId = ChosenReindNotation (∫CᴰslReind (CommaReind (Id {C = C}) (Id {C = C})))

  _ : ∀ {x} → CommaIdId.ob[ x ] ≡ GENELTReind.ob[ x ]
  _ = refl

  _ : ∀ {x y} {f : C [ x , y ]} {a b}
    → CommaIdId.Hom[ f ][ a , b ] ≡ GENELTReind.Hom[ f ][ a , b ]
  _ = refl

  _ : ∀ {x y} {f g : C [ x , y ]} {a b} (e : f ≡ g)
    (φ : CommaIdId.Hom[ f ][ a , b ])
    → CommaIdId.reind⟨ e ⟩ φ ≡ GENELTReind.reind⟨ e ⟩ φ
  _ = λ e φ → refl

  private
    module ArrowLeg = ChosenReindNotation (∫CᴰslReind (GraphReind (CommaRelator {C = C} Id Id)))

  _ : ArrowLeg.Cᴰ ≡ GENELT C
  _ = refl

  _ : ∀ {x y} {f g : C [ x , y ]} {a b} (e : f ≡ g)
    (φ : ArrowLeg.Hom[ f ][ a , b ])
    → ArrowLeg.reind⟨ e ⟩ φ ≡ GENELTReind.reind⟨ e ⟩ φ
  _ = λ e φ → refl

module _ {C : Category ℓC ℓC'} (D : Category ℓD ℓD')
  (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  open NatTransᴰ
  private
    module FUNCTORᴰGENELT =
      ChosenReindNotation (FUNCTORᴰReind Cᴰ (GENELTReind D))
    module GENELT² = ChosenReindNotation (GENELTReind D ×ᴰReind GENELTReind D)

  _ : ∀ {F G : Functor C D} {α β : NatTrans F G} {Fᴰ Gᴰ} (e : α ≡ β)
    (αᴰ : FUNCTORᴰGENELT.Hom[ α ][ Fᴰ , Gᴰ ]) {c} (cᴰ : Categoryᴰ.ob[ Cᴰ ] c)
    → FUNCTORᴰGENELT.reind⟨ e ⟩ αᴰ .N-obᴰ cᴰ .fst ≡ αᴰ .N-obᴰ cᴰ .fst
  _ = λ e αᴰ cᴰ → refl

  _ : ∀ {x y} {f g : D [ x , y ]} {a b} (e : f ≡ g)
    (φ : GENELT².Hom[ f ][ a , b ])
    → (GENELT².reind⟨ e ⟩ φ .fst .fst , GENELT².reind⟨ e ⟩ φ .snd .fst)
      ≡ (φ .fst .fst , φ .snd .fst)
  _ = λ e φ → refl
