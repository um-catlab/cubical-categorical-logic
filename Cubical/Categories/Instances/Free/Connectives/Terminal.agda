module Cubical.Categories.Instances.Free.Connectives.Terminal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_,_)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Categories.Category.Base using (Category; _[_,_])
open import Cubical.Categories.Presheaf.Constructions.Unit using (UnitPsh)
open import Cubical.Categories.Presheaf.Representable.More
  using (isPshIso→isUniversal; isUniversal→UniversalElement)
open import Cubical.Categories.Limits.Terminal.More using (Terminal')
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
  using (Terminalᴰ; module TerminalᴰNotation)
open import Cubical.Categories.Instances.Free.Connectives.Category

module _ {ℓ} (Ob : Type ℓ) (Hom : Ob → Ob → Type ℓ)
  (C : CategoryOps Ob Hom) where
  open CategoryOps C

  record TerminalOps : Type ℓ where
    field
      ⊤ : Ob
      ! : ∀ {A} → Hom A ⊤
      !η : ∀ {A} (f : Hom A ⊤) → f ≡ !

module _ {ℓ} (C : Category ℓ ℓ) (T : TerminalOps _ _ (opsOf C)) where
  open TerminalOps T

  terminal : Terminal' C
  terminal = isUniversal→UniversalElement (UnitPsh {C = C}) {v = ⊤} {e = tt}
    (isPshIso→isUniversal (UnitPsh {C = C}) λ _ →
      (λ _ → !) , (λ _ → refl) , λ h → sym (!η h))

  module TerminalMethods {ℓᴰ ℓᴰ'} (Cᴰ : ChosenReindCategoryᴰ C ℓᴰ ℓᴰ')
    (termᴰ : Terminalᴰ Cᴰ terminal) where
    open ChosenReindNotation Cᴰ using (ob[_]; Hom[_][_,_]; _≡[_]_; rectify)

    ⊤ᴰ : ob[ ⊤ ]
    ⊤ᴰ = termᴰ .fst

    !ᴰ : ∀ {A Aᴰ} → Hom[ ! {A} ][ Aᴰ , termᴰ .fst ]
    !ᴰ = TerminalᴰNotation.introᴰ Cᴰ {term = terminal} termᴰ tt

    !ηᴰ : ∀ {A Aᴰ} (f : C [ A , ⊤ ]) (fᴰ : Hom[ f ][ Aᴰ , termᴰ .fst ])
      → fᴰ ≡[ !η f ] TerminalᴰNotation.introᴰ Cᴰ {term = terminal} termᴰ tt
    !ηᴰ f fᴰ = rectify (TerminalᴰNotation.ηᴰ Cᴰ {term = terminal} termᴰ fᴰ)
