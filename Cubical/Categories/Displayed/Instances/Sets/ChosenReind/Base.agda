{-

  Dependent sets with a chosen reindexing on the fibres: an object over
  X is a family P : X → hSet together with a ReindOver P. The extra
  structure is contractible, but it lets displayed homs be reindexed
  without transport.

-}
{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.More
open import Cubical.Foundations.Equiv.Dependent.More

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Sets.Base
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects.Base

private
  variable
    ℓ ℓ' : Level

open ChosenReind
open ChosenReindCategoryᴰ
open ReindOver

-- A reindexing is determined by its action, provided it fixes refl
module _ {B : Type ℓ} {Q : B → Type ℓ'}
  (r : ∀ {b b'} → b ≡ b' → Q b → Q b')
  (r-refl : ∀ {b} (q : Q b) → r refl q ≡ q) where
  mkReindOver : ReindOver Q
  mkReindOver .reind⟨_⟩ = r
  mkReindOver .reind-filler {b} e q =
    J (λ b' e → Path (Σ B Q) (b , q) (b' , r e q))
      (ΣPathP (refl , sym (r-refl q))) e

CRSetᴰ : ∀ ℓ' → hSet ℓ → Type (ℓ-max ℓ (ℓ-suc ℓ'))
CRSetᴰ ℓ' X = Σ[ P ∈ (⟨ X ⟩ → hSet ℓ') ] ReindOver (λ x → ⟨ P x ⟩)

module _ {X : hSet ℓ} (P : CRSetᴰ ℓ' X) where
  reindCR : ∀ {x x'} → x ≡ x' → ⟨ P .fst x ⟩ → ⟨ P .fst x' ⟩
  reindCR = P .snd .reind⟨_⟩

  reindCR-filler : ∀ {x x'} (e : x ≡ x') (p : ⟨ P .fst x ⟩)
    → PathP (λ i → ⟨ P .fst (e i) ⟩) p (reindCR e p)
  reindCR-filler e p =
    hSetReasoning.rectifyOut X (λ x → ⟨ P .fst x ⟩) {e' = e}
      (P .snd .reind-filler e p)

  reindCR-refl : ∀ {x} (p : ⟨ P .fst x ⟩) → reindCR refl p ≡ p
  reindCR-refl p = sym (reindCR-filler refl p)

module _ ℓ ℓ' where
  CRSETᴰ : ChosenReindCategoryᴰ (SET ℓ) (ℓ-max ℓ (ℓ-suc ℓ')) (ℓ-max ℓ ℓ')
  CRSETᴰ .Cᴰ = ChangeOfObjectsᴰ (SETᴰ ℓ ℓ') {X = CRSetᴰ ℓ'} fst
  CRSETᴰ .chosenReind .reind⟨_⟩ {b = Q} e fᴰ x p =
    reindCR Q (funExt⁻ e x) (fᴰ x p)
  CRSETᴰ .chosenReind .reind-filler {b = Q} e fᴰ i x p =
    reindCR-filler Q (funExt⁻ e x) (fᴰ x p) i
