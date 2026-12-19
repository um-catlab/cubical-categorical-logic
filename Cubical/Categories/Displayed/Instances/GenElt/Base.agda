{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.GenElt.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.Comma.Base
  using (Commaᴰ ; CommaRelator ; CommaLegReind)
open import Cubical.Categories.Displayed.Instances.Graph.Fibration
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryL
open import Cubical.Foundations.Equiv.Dependent.More
open import Cubical.Foundations.Equiv.Dependent.ReindOver
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

module _ (C : Category ℓC ℓC') where
  private
    module C = Category C

  GENELT : Categoryᴰ C (ℓ-max ℓC ℓC') (ℓ-max ℓC' ℓC')
  GENELT = ∫Cᴰsl (Commaᴰ {C = C} Id Id)

  private
    module GENELT = Categoryᴰ GENELT

  _ : ∀ {x} → GENELT.ob[ x ] ≡ (Σ[ e ∈ C.ob ] C [ e , x ])
  _ = refl

  _ : ∀ {x y} {h : C [ x , y ]} {a : GENELT.ob[ x ]} {b : GENELT.ob[ y ]}
    → GENELT.Hom[ h ][ a , b ]
      ≡ (Σ[ k ∈ C [ a .fst , b .fst ] ] (k C.⋆ b .snd ≡ a .snd C.⋆ h))
  _ = refl

  GENELT≡ : ∀ {x y} {h h' : C [ x , y ]} {a b} (q : h ≡ h')
    {φ : GENELT.Hom[ h ][ a , b ]} {ψ : GENELT.Hom[ h' ][ a , b ]}
    → φ .fst ≡ ψ .fst → PathP (λ i → GENELT.Hom[ q i ][ a , b ]) φ ψ
  GENELT≡ = ∫CᴰslGraph≡ (CommaRelator {C = C} Id Id)

  open ChosenReind
  open ChosenReindCategoryᴰ using (chosenReind)

  GENELTReind : ChosenReindCategoryᴰ C (ℓ-max ℓC ℓC') (ℓ-max ℓC' ℓC')
  GENELTReind = CommaLegReind {C = C} Id Id

  _ : ChosenReindCategoryᴰ.Cᴰ GENELTReind ≡ GENELT
  _ = refl

  private
    module GENELTReind = ChosenReindNotation GENELTReind

  _ : ∀ {x y} {f g : C [ x , y ]} {a b} (e : f ≡ g)
    (φ : GENELTReind.Hom[ f ][ a , b ])
    → GENELTReind.reind⟨ e ⟩ φ ≡ (φ .fst , φ .snd ∙ cong (a .snd C.⋆_) e)
  _ = λ e φ → refl

  private
    module GENELTFibers = Fibers GENELT
    module GENELT^opFibers = Fibers (GENELT ^opᴰ)

  GENELT-reind-fst : ∀ {x y} {f g : C [ x , y ]} {a b} (e : f ≡ g)
    (φ : GENELTFibers.Hom[ f ][ a , b ])
    → GENELTFibers.reind e φ .fst ≡ φ .fst
  GENELT-reind-fst = ∫CᴰslGraph-reind-fst (CommaRelator {C = C} Id Id)

  GENELT^op-reind-fst : ∀ {x y} {f g : C [ y , x ]} {a b} (e : f ≡ g)
    (φ : GENELT^opFibers.Hom[ f ][ a , b ])
    → GENELT^opFibers.reind e φ .fst ≡ φ .fst
  GENELT^op-reind-fst = ∫CᴰslGraph^op-reind-fst (CommaRelator {C = C} Id Id)

  _ : ∀ {x y z} {f : C [ x , y ]} {g : C [ y , z ]} {a b c}
    (φ : GENELT.Hom[ f ][ a , b ]) (ψ : GENELT.Hom[ g ][ b , c ])
    → (φ GENELT.⋆ᴰ ψ) .fst ≡ φ .fst C.⋆ ψ .fst
  _ = λ φ ψ → refl
