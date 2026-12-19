{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.GenElt.Limits where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Pullback.Alt
  using (Pullback; Pullbacks; Slice; Slice≡)
open import Cubical.Categories.Instances.TotalCategory using (∫C)
open import Cubical.Categories.Displayed.Instances.Graph.Presheaf
  using (Element)
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.Graph.Fibration
open import Cubical.Categories.Bifunctor using (appR)
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Displayed.Instances.Comma.Base
  using (CommaRelator)
open import Cubical.Categories.Displayed.Instances.Comma.Properties
open import Cubical.Foundations.Isomorphism

private
  variable
    ℓC ℓC' : Level

open PshHom
open PshIso
open UniversalElement

module _ {C : Category ℓC ℓC'} where
  private
    module C = Category C
    module GenElt = Fibers (GENELT C)

  TerminalsⱽGENELT : Terminalsⱽ (GENELTReind C)
  TerminalsⱽGENELT = TerminalsⱽComma Id Id IdentityAdjunction

  _ : ∀ x → TerminalsⱽGENELT x .fst ≡ (x , C.id)
  _ = λ x → refl

  _ : ∀ x {Γ} (c : GenElt.ob[ Γ ]) (k : C [ Γ , x ])
    → TerminalsⱽGENELT x .snd .nIso (Γ , c , k) .fst _ .fst ≡ c .snd C.⋆ k
  _ = λ x c k → refl

  module _ {m} (a b : GenElt.ob[ m ])
    (pbab : Pullback C (a .snd) (b .snd)) where
    private
      module pbab = UniversalElementNotation pbab

      Element≡ : ∀ {x y}
        {f g : ∫C (Element (appR (CommaRelator {C = C} Id Id) m)) [ x , y ]}
        → f .fst ≡ g .fst → f ≡ g
      Element≡ = ΣPathPProp (λ _ → C.isSetHom _ _)

    PullbackElement :
      BinProduct (∫C (Element (appR (CommaRelator {C = C} Id Id) m))) (a , b)
    PullbackElement .vertex = pbab .vertex
    PullbackElement .element = pbab .element
    PullbackElement .universal Γ = isoToIsEquiv (iso _
      (λ (p₁ , p₂) → pbab.intro (p₁ , p₂))
      (λ p → ΣPathP
        ( Element≡ (cong (λ q → q .fst .fst) pbab.β)
        , Element≡ (cong (λ q → q .snd .fst) pbab.β)))
      (λ h → pbab.intro≡ (ΣPathP (Slice≡ C refl , Slice≡ C refl))))

    BinProductⱽGENELT : BinProductⱽ (GENELTReind C) a b
    BinProductⱽGENELT = BinProductⱽ∫CᴰslGraph (CommaRelator {C = C} Id Id)
      a b PullbackElement

  bpsElement : Pullbacks C → ∀ m
    → BinProducts (∫C (Element (appR (CommaRelator {C = C} Id Id) m)))
  bpsElement pb m (p , q) = PullbackElement p q (pb (p .snd) (q .snd))

  BinProductsⱽGENELT : Pullbacks C → BinProductsⱽ (GENELTReind C)
  BinProductsⱽGENELT = BinProductsⱽComma Id Id IdentityAdjunction
