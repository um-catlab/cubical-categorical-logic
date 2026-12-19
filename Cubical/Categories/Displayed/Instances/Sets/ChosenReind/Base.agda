{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.More
open import Cubical.Foundations.Equiv.Dependent.More
open import Cubical.Foundations.Equiv.Dependent.ReindOver

open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty
open import Cubical.Data.Sum

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Sets.Base
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects.Base

private
  variable
    ℓ ℓ' : Level

open ChosenReind using (homReind)
open ChosenReindCategoryᴰ

CRSetᴰ : ∀ ℓ' → hSet ℓ → Type (ℓ-max ℓ (ℓ-suc ℓ'))
CRSetᴰ ℓ' X = Σ[ P ∈ (⟨ X ⟩ → hSet ℓ') ] ReindOver (λ x → ⟨ P x ⟩)

module _ {X : hSet ℓ} (P : CRSetᴰ ℓ' X) where
  reindCR : ∀ {x x'} → x ≡ x' → ⟨ P .fst x ⟩ → ⟨ P .fst x' ⟩
  reindCR = P .snd .ReindOver.reind

  reindCR-filler : ∀ {x x'} (e : x ≡ x') (p : ⟨ P .fst x ⟩)
    → PathP (λ i → ⟨ P .fst (e i) ⟩) p (reindCR e p)
  reindCR-filler = P .snd .ReindOver.reind-filler

  ∫reindCR : ∀ {x x'} (e : x ≡ x') (p : ⟨ P .fst x ⟩)
    → Path (Σ[ x ∈ ⟨ X ⟩ ] ⟨ P .fst x ⟩) (x' , reindCR e p) (x , p)
  ∫reindCR e p i = e (~ i) , reindCR-filler e p (~ i)

  ∫rectify : ∀ {x} {p q : ⟨ P .fst x ⟩}
    → Path (Σ[ x ∈ ⟨ X ⟩ ] ⟨ P .fst x ⟩) (x , p) (x , q) → p ≡ q
  ∫rectify = hSetReasoning.rectifyOut X (λ x → ⟨ P .fst x ⟩) {e' = refl}

  reindCR-refl : ∀ {x} (p : ⟨ P .fst x ⟩) → reindCR refl p ≡ p
  reindCR-refl p = ∫rectify (∫reindCR refl p)

  reindCR-comp : ∀ {x x' x''} {e : x ≡ x'} {e' : x' ≡ x''} {e'' : x ≡ x''}
    (p : ⟨ P .fst x ⟩) → reindCR e' (reindCR e p) ≡ reindCR e'' p
  reindCR-comp {e = e} {e'} {e''} p =
    ∫rectify (∫reindCR e' _ ∙ ∫reindCR e p ∙ sym (∫reindCR e'' p))

module _ ℓ ℓ' where
  CRSETᴰ : ChosenReindCategoryᴰ (SET ℓ) (ℓ-max ℓ (ℓ-suc ℓ')) (ℓ-max ℓ ℓ')
  CRSETᴰ .Cᴰ = ChangeOfObjectsᴰ (SETᴰ ℓ ℓ') {X = CRSetᴰ ℓ'} fst
  CRSETᴰ .chosenReind .homReind {b = Q} =
    ΠReindOver λ x → ΠReindOver λ _ → reindexReindOver (λ k → k x) (Q .snd)

module _ {X Y : hSet ℓ} (f : ⟨ X ⟩ → ⟨ Y ⟩) where
  reindexCR : CRSetᴰ ℓ' Y → CRSetᴰ ℓ' X
  reindexCR Q .fst x = Q .fst (f x)
  reindexCR Q .snd = reindexReindOver f (Q .snd)

  ΣAlongCR : CRSetᴰ ℓ' X → CRSetᴰ (ℓ-max ℓ ℓ') Y
  ΣAlongCR P .fst y .fst = ΣAlong f (λ x → ⟨ P .fst x ⟩) y
  ΣAlongCR P .fst y .snd = isSetΣ (isSetΣ (X .snd) λ x → P .fst x .snd)
    λ _ → isProp→isSet (Y .snd _ _)
  ΣAlongCR P .snd = ΣAlongReindOver f _

  ΠAlongCR : CRSetᴰ ℓ' X → CRSetᴰ (ℓ-max ℓ ℓ') Y
  ΠAlongCR P .fst y .fst = ΠAlong f (λ x → ⟨ P .fst x ⟩) y
  ΠAlongCR P .fst y .snd = isSetΠ2 λ x _ → P .fst x .snd
  ΠAlongCR P .snd = ΠAlongReindOver f _

module _ {X : hSet ℓ} where
  ⊤CR : CRSetᴰ ℓ' X
  ⊤CR .fst _ = Unit* , isSetUnit*
  ⊤CR .snd = constReindOver

  ⊥CR : CRSetᴰ ℓ' X
  ⊥CR .fst _ = ⊥* , isProp→isSet isProp⊥*
  ⊥CR .snd = constReindOver

  _×CR_ : CRSetᴰ ℓ' X → CRSetᴰ ℓ' X → CRSetᴰ ℓ' X
  (P ×CR Q) .fst x = _ , isSet× (P .fst x .snd) (Q .fst x .snd)
  (P ×CR Q) .snd = ×ReindOver (P .snd) (Q .snd)

  _⊎CR_ : CRSetᴰ ℓ' X → CRSetᴰ ℓ' X → CRSetᴰ ℓ' X
  (P ⊎CR Q) .fst x = _ , isSet⊎ (P .fst x .snd) (Q .fst x .snd)
  (P ⊎CR Q) .snd = ⊎ReindOver (P .snd) (Q .snd)

  _⇒CR_ : CRSetᴰ ℓ' X → CRSetᴰ ℓ' X → CRSetᴰ ℓ' X
  (P ⇒CR Q) .fst x = _ , isSet→ (Q .fst x .snd)
  (P ⇒CR Q) .snd = →ReindOver (P .snd) (Q .snd)

module _ {X Y : hSet ℓ} where
  ∀CR : CRSetᴰ ℓ' (⟨ Y ⟩ × ⟨ X ⟩ , isSet× (Y .snd) (X .snd))
    → CRSetᴰ (ℓ-max ℓ ℓ') Y
  ∀CR P .fst y = _ , isSetΠ λ x → P .fst (y , x) .snd
  ∀CR P .snd = ΠReindOver λ x → reindexReindOver (_, x) (P .snd)
