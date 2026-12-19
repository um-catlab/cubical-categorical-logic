module Cubical.Categories.Instances.Free.Connectives.Initial where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category.Base using (Category; _^op)
open import Cubical.Categories.Limits.Terminal.More using (Initial')
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
  using (Terminalᴰ)
open import Cubical.Categories.Instances.Free.Connectives.Category
open import Cubical.Categories.Instances.Free.Connectives.Terminal

module _ {ℓ} (Ob : Type ℓ) (Hom : Ob → Ob → Type ℓ)
  (C : CategoryOps Ob Hom) where
  record InitialOps : Type ℓ where
    field
      ⊥ : Ob
      ¡ : ∀ {A} → Hom ⊥ A
      ¡η : ∀ {A} (f : Hom ⊥ A) → f ≡ ¡

module _ {ℓ} (C : Category ℓ ℓ) (I : InitialOps _ _ (opsOf C)) where
  open InitialOps I

  asTerminalOps : TerminalOps _ _ (opsOf (C ^op))
  asTerminalOps = record { ⊤ = ⊥ ; ! = ¡ ; !η = ¡η }

  initial : Initial' C
  initial = terminal (C ^op) asTerminalOps

  module InitialMethods {ℓᴰ ℓᴰ'} (Cᴰ : ChosenReindCategoryᴰ C ℓᴰ ℓᴰ')
    (initᴰ : Terminalᴰ (ChosenReind^op Cᴰ) initial) =
    TerminalMethods (C ^op) asTerminalOps (ChosenReind^op Cᴰ) initᴰ
      renaming (⊤ᴰ to ⊥ᴰ; !ᴰ to ¡ᴰ; !ηᴰ to ¡ηᴰ)
