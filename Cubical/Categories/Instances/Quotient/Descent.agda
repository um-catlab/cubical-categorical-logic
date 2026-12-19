{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Instances.Quotient.Descent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
open import Cubical.HITs.SetQuotients as SetQuotients
  renaming ([_] to ⟦_⟧) hiding (elim)

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Quotient
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.More
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Section.Base
import Cubical.Categories.Displayed.Reasoning as Reasoning

open PshHom

private
  variable
    ℓ ℓ' ℓq ℓD ℓD' ℓDᴰ ℓDᴰ' ℓP ℓQ ℓ≈ : Level

module _ (C : Category ℓ ℓ') where
  open Category C

  module _ (_~_ : {x y : ob} (f g : Hom[ x , y ] ) → Type ℓq)
           (~refl : {x y : ob} (f : Hom[ x , y ] ) → f ~ f)
           (~cong : {x y z : ob}
                    (f f' : Hom[ x , y ]) → f ~ f'
                  → (g g' : Hom[ y , z ]) → g ~ g'
                  → (f ⋆ g) ~ (f' ⋆ g')) where
    private
      C/~ = QuotientCategory C _~_ ~refl ~cong
      QF = QuoFunctor C _~_ ~refl ~cong
      module C/~ = Category C/~

    module _ {P : Presheaf C ℓP} {Q : Presheaf C/~ ℓQ}
      (α : PshHet QF P Q)
      (_≈_ : ∀ {c} → ⟨ P ⟅ c ⟆ ⟩ → ⟨ P ⟅ c ⟆ ⟩ → Type ℓ≈)
      (α-resp : ∀ {c} (p p' : ⟨ P ⟅ c ⟆ ⟩) → p ≈ p'
        → α .N-ob c p ≡ α .N-ob c p')
      (α-quotient : ∀ c → isEquiv
        (SetQuotients.rec ((Q ⟅ c ⟆) .snd) (α .N-ob c) α-resp))
      (ue : UniversalElement C P)
      where
      private
        module P = PresheafNotation P
        module Q = PresheafNotation Q
        module ue = UniversalElementNotation ue
        α/ : ∀ c → (⟨ P ⟅ c ⟆ ⟩ / _≈_) ≃ ⟨ Q ⟅ c ⟆ ⟩
        α/ c = _ , α-quotient c

      module _ (intro-resp : ∀ {c} (p p' : ⟨ P ⟅ c ⟆ ⟩) → p ≈ p'
        → ue.intro p ~ ue.intro p') where
        quotientPreservesUniversalElement : preservesUniversalElement α ue
        quotientPreservesUniversalElement c = isIsoToIsEquiv
          (introQ , sec , ret)
          where
          introQ : ⟨ Q ⟅ c ⟆ ⟩ → C/~ [ c , ue.vertex ]
          introQ q = SetQuotients.rec squash/ (λ p → ⟦ ue.intro p ⟧)
            (λ p p' r → eq/ _ _ (intro-resp p p' r)) (invEq (α/ c) q)

          sec : ∀ q → introQ q Q.⋆ α .N-ob _ ue.element ≡ q
          sec q = cong (λ x → introQ x Q.⋆ α .N-ob _ ue.element)
              (sym (secEq (α/ c) q))
            ∙ elimProp
              {P = λ x → introQ (equivFun (α/ c) x) Q.⋆ α .N-ob _ ue.element
                ≡ equivFun (α/ c) x}
              (λ _ → Q.isSetPsh _ _)
              (λ p → cong (λ x → SetQuotients.rec squash/
                    (λ p → ⟦ ue.intro p ⟧)
                    (λ p p' r → eq/ _ _ (intro-resp p p' r)) x
                    Q.⋆ α .N-ob _ ue.element)
                  (retEq (α/ c) ⟦ p ⟧)
                ∙ sym (α .N-hom _ _ (ue.intro p) ue.element)
                ∙ cong (α .N-ob c) ue.β)
              (invEq (α/ c) q)
            ∙ secEq (α/ c) q

          ret : ∀ f → introQ (f Q.⋆ α .N-ob _ ue.element) ≡ f
          ret = elimProp (λ _ → squash/ _ _) λ f →
            cong (λ x → SetQuotients.rec squash/ (λ p → ⟦ ue.intro p ⟧)
                (λ p p' r → eq/ _ _ (intro-resp p p' r)) (invEq (α/ c) x))
              (sym (α .N-hom _ _ f ue.element))
            ∙ cong (SetQuotients.rec squash/ (λ p → ⟦ ue.intro p ⟧)
                (λ p p' r → eq/ _ _ (intro-resp p p' r)))
              (retEq (α/ c) ⟦ f P.⋆ ue.element ⟧)
            ∙ cong ⟦_⟧ (sym ue.η)

        quotientUniversalElement : UniversalElement C/~ Q
        quotientUniversalElement =
          preservesUniversalElement→UniversalElement α ue
            quotientPreservesUniversalElement

    module _ {D : Category ℓD ℓD'} (F : Functor C/~ D)
      (Dᴰ : Categoryᴰ D ℓDᴰ ℓDᴰ')
      (S : Section (F ∘F QF) Dᴰ)
      where
      private
        module Dᴰ = Categoryᴰ Dᴰ
        module R = Reasoning Dᴰ
        module S = Section S

      module _ (S-resp : ∀ {x y} (f g : Hom[ x , y ]) (r : f ~ g)
        → PathP (λ i → Dᴰ.Hom[ F ⟪ eq/ f g r i ⟫ ][ S.F-obᴰ x , S.F-obᴰ y ])
            (S.F-homᴰ f) (S.F-homᴰ g)) where
        descendSection : Section F Dᴰ
        descendSection .Section.F-obᴰ = S.F-obᴰ
        descendSection .Section.F-homᴰ = SetQuotients.elim (λ _ → Dᴰ.isSetHomᴰ)
          S.F-homᴰ S-resp
        descendSection .Section.F-idᴰ = R.rectify S.F-idᴰ
        descendSection .Section.F-seqᴰ =
          elimProp2 (λ _ _ → isOfHLevelPathP' 1 Dᴰ.isSetHomᴰ _ _)
            λ f g → R.rectify (S.F-seqᴰ f g)

module _ {A : Type ℓP} {B : Type ℓQ}
  (R : A → A → Type ℓ≈) (S : B → B → Type ℓq)
  (R-refl : ∀ a → R a a) (S-refl : ∀ b → S b b)
  where
  ProductRelation : A × B → A × B → Type (ℓ-max ℓ≈ ℓq)
  ProductRelation (a , b) (a' , b') = R a a' × S b b'

  quotientProductIsEquiv :
    (resp : ∀ p p' → ProductRelation p p'
      → (⟦ p .fst ⟧ , ⟦ p .snd ⟧) ≡ (⟦ p' .fst ⟧ , ⟦ p' .snd ⟧))
    → isEquiv {A = (A × B) / ProductRelation} {B = (A / R) × (B / S)}
      (SetQuotients.rec (isSet× squash/ squash/)
        (λ p → ⟦ p .fst ⟧ , ⟦ p .snd ⟧) resp)
  quotientProductIsEquiv resp = isoToIsEquiv (iso _
    (uncurry (rec2 squash/ (λ a b → ⟦ a , b ⟧)
      (λ a a' b r → eq/ _ _ (r , S-refl b))
      (λ a b b' s → eq/ _ _ (R-refl a , s))))
    (uncurry (elimProp2 (λ _ _ → isSet× squash/ squash/ _ _) λ _ _ → refl))
    (elimProp (λ _ → squash/ _ _) λ _ → refl))
