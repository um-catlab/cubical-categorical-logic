module Cubical.Categories.Instances.Free.Connectives.Delay where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_,_)
open import Cubical.Categories.Category.Base using (Category; _[_,_])
open import Cubical.Categories.FixedPoint using (fixed-point)
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.FixedPoint using (fixed-pointᴰ)
open import Cubical.Categories.Instances.Free.Connectives.Category
open import Cubical.Categories.Instances.Free.Connectives.Terminal

module _ {ℓ} (Ob : Type ℓ) (Hom : Ob → Ob → Type ℓ) (C : CategoryOps Ob Hom)
  (T : TerminalOps Ob Hom C) where
  open CategoryOps C
  open TerminalOps T

  record DelayOps : Type ℓ where
    field
      δ : ∀ {B} → Hom B B
      fix : ∀ {B} → Hom B B → Hom ⊤ B
      fix-gfix : ∀ {B} (M : Hom B B) → fix M ⋆ (δ ⋆ M) ≡ fix M

module _ {ℓ} (C : Category ℓ ℓ) (T : TerminalOps _ _ (opsOf C))
  (D : DelayOps _ _ (opsOf C) T) where
  open TerminalOps T
  open DelayOps D
  private
    module C = Category C

  guardedFixedPoints : ∀ {B} (M : C [ B , B ]) → fixed-point C ⊤ (δ C.⋆ M)
  guardedFixedPoints M = fix M , fix-gfix M

  module DelayMethods {ℓᴰ ℓᴰ'} (Cᴰ : ChosenReindCategoryᴰ C ℓᴰ ℓᴰ')
    (⊤ᴰ : ChosenReindNotation.ob[_] Cᴰ ⊤)
    (δᴰ : ∀ {B Bᴰ} → ChosenReindNotation.Hom[_][_,_] Cᴰ (δ {B}) Bᴰ Bᴰ)
    (fixᴰ : ∀ {B Bᴰ} {M : C [ B , B ]}
      (Mᴰ : ChosenReindNotation.Hom[_][_,_] Cᴰ M Bᴰ Bᴰ)
      → fixed-pointᴰ Cᴰ (guardedFixedPoints M) ⊤ᴰ
        (ChosenReindNotation._⋆ᴰ_ Cᴰ δᴰ Mᴰ)) where
    private
      module Cᴰ = ChosenReindNotation Cᴰ

    fixᴰ' : ∀ {B Bᴰ} (M : C [ B , B ]) → Cᴰ.Hom[ M ][ Bᴰ , Bᴰ ]
      → Cᴰ.Hom[ fix M ][ ⊤ᴰ , Bᴰ ]
    fixᴰ' _ Mᴰ = fixᴰ Mᴰ .fst

    fix-gfixᴰ : ∀ {B Bᴰ} (M : C [ B , B ]) (Mᴰ : Cᴰ.Hom[ M ][ Bᴰ , Bᴰ ])
      → fixᴰ' M Mᴰ Cᴰ.⋆ᴰ (δᴰ Cᴰ.⋆ᴰ Mᴰ) Cᴰ.≡[ fix-gfix M ] fixᴰ' M Mᴰ
    fix-gfixᴰ _ Mᴰ = fixᴰ Mᴰ .snd
