{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.ωSets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma
open import Cubical.Data.Nat
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.ωSet
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Functor.More using (Idᴰ)
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.FixedPoint
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.Reindex.Cartesian
  using (TerminalsⱽReindexChosenReind)
open import Cubical.Categories.Displayed.Instances.Reindex.Fibration
  using (isFibrationReindexChosenReind)
open import Cubical.Categories.Displayed.Instances.Codomain.Base hiding (Δ)
open import Cubical.Categories.Displayed.Instances.Codomain.Limits
open import Cubical.Categories.Displayed.Instances.Codomain.Fibration
open import Cubical.Categories.Displayed.Instances.Codomain.Guarded

open Functor
open Functorᴰ

module _ (ℓ : Level) where
  ΔF : Functor (SET ℓ) (ωSET ℓ)
  ΔF .F-ob X = Δ ⟨ X ⟩ , λ _ → X .snd
  ΔF .F-hom f = (λ _ → f) , λ _ x x' e → cong f e
  ΔF .F-id = refl
  ΔF .F-seq f g = refl

  ωSETCod : Categoryᴰ (SET ℓ) (ℓ-suc ℓ) ℓ
  ωSETCod = reindexChosenReind (Codomain (ωSET ℓ)) ΔF

  ωSETCodReind : ChosenReind ωSETCod
  ωSETCodReind = reindexReind (Codomain (ωSET ℓ)) ΔF

  private
    module ωSETCod = Categoryᴰ ωSETCod

  module _ {X : hSet ℓ} (P : ⟨ X ⟩ → ωSet ℓ) where
    ∫ωT : ωType ℓ
    ∫ωT .fst n = Σ[ x ∈ ⟨ X ⟩ ] P x .fst .fst n
    ∫ωT .snd n z = z .fst , P (z .fst) .fst .snd n (z .snd)

    Σω : ωSETCod.ob[ X ]
    Σω .fst = ∫ωT , λ n → isSetΣ (X .snd) λ x → P x .snd n
    Σω .snd .fst n = fst
    Σω .snd .snd n z z' e = cong fst e

  module _ {X Y : hSet ℓ} {h : ⟨ X ⟩ → ⟨ Y ⟩} {P : ωSETCod.ob[ X ]}
    {Q : ωSETCod.ob[ Y ]} where
    Pointwiseω : Type ℓ
    Pointwiseω =
      Σ[ g ∈ (∀ n (z : P .fst .fst .fst n)
        → Σ[ w ∈ Q .fst .fst .fst n ] Q .snd .fst n w ≡ h (P .snd .fst n z)) ]
        (∀ n z z' → P .fst .fst .snd n z ≡ z'
          → Q .fst .fst .snd n (g (suc n) z .fst) ≡ g n z' .fst)

    mkω : Pointwiseω → ωSETCod.Hom[ h ][ P , Q ]
    mkω g .fst .fst n z = g .fst n z .fst
    mkω g .fst .snd = g .snd
    mkω g .snd = ωHom≡ {Y = ΔF ⟅ Y ⟆} λ i n z → g .fst n z .snd i

instance
  ωSETCodReindInst : ∀ {ℓ} → ChosenReind (ωSETCod ℓ)
  ωSETCodReindInst = ωSETCodReind _

module _ {ℓ : Level} where
  private
    module ω = Category (ωSET ℓ)
    module Cod = Fibers (Codomain (ωSET ℓ))

  module _ {B : ωSet ℓ} {a : Cod.ob[ B ]}
    (f : Cod.v[ B ] [ ▷Codomain PullbacksωSET ▷F nextNT a , a ]) where
    private
      A = a .fst
      p = a .snd

      Pext = PullbackωEq {L = ▷ωSet A} {M = ▷ωSet B} {R = B}
        (▷Hom p) next

      f-π : ∀ n w → p .fst n (f .fst .fst n w) ≡ w .fst .snd
      f-π n w i = f .snd i .fst n w

      gfixCodomain-it : ∀ n (b : B .fst .fst n)
        → Σ[ x ∈ A .fst .fst n ] p .fst n x ≡ b
      gfixCodomain-it zero b .fst = f .fst .fst zero ((tt* , b) , refl)
      gfixCodomain-it zero b .snd = f-π zero _
      gfixCodomain-it (suc n) b .fst = f .fst .fst (suc n)
        ( (gfixCodomain-it n (B .fst .snd n b) .fst , b)
        , gfixCodomain-it n (B .fst .snd n b) .snd)
      gfixCodomain-it (suc n) b .snd = f-π (suc n) _

      gfixCodomain-nat : ∀ n b
        → A .fst .snd n (gfixCodomain-it (suc n) b .fst)
          ≡ gfixCodomain-it n (B .fst .snd n b) .fst
      gfixCodomain-nat zero b = f .fst .snd zero _ _ (Pext refl)
      gfixCodomain-nat (suc n) b = f .fst .snd (suc n) _ _
        (Pext (≡-× (gfixCodomain-nat n (B .fst .snd (suc n) b)) refl))

      gfixCodomain : Cod.v[ B ] [ TerminalsⱽCodomain B .fst , a ]
      gfixCodomain .fst .fst n b = gfixCodomain-it n b .fst
      gfixCodomain .fst .snd n b b' e =
        gfixCodomain-nat n b ∙ cong (λ b → gfixCodomain-it n b .fst) e
      gfixCodomain .snd = ωHom≡ {Y = B} λ i n b → gfixCodomain-it n b .snd i

      nf = nextCodomainHom PullbacksωSET ▷F nextNT a

      gfixCodomain-fixed-pt : ∀ n b
        → f .fst .fst n
            (nextCodomainHom PullbacksωSET ▷F nextNT a .fst .fst n
              (gfixCodomain-it n b .fst))
          ≡ gfixCodomain-it n b .fst
      gfixCodomain-fixed-pt zero b =
        cong (f .fst .fst zero) (Pext (≡-× refl (gfixCodomain-it zero b .snd)))
      gfixCodomain-fixed-pt (suc n) b = cong (f .fst .fst (suc n))
        (Pext (≡-× (gfixCodomain-nat n b) (gfixCodomain-it (suc n) b .snd)))

    guarded-fixed-pointsⱽωSET : fixed-pointⱽ (Codomain (ωSET ℓ)) B
      (TerminalsⱽCodomain B .fst)
      (nextCodomainHom PullbacksωSET ▷F nextNT a Cod.⋆ⱽ f)
    guarded-fixed-pointsⱽωSET .fst = gfixCodomain
    guarded-fixed-pointsⱽωSET .snd = Codomain≡ (ωSET ℓ) refl
      ( Codomain-reind-fst (ωSET ℓ) (ω.⋆IdL ω.id)
          (gfixCodomain Cod.⋆ᴰ (nf Cod.⋆ⱽ f))
      ∙ cong (ω._⋆_ {x = B} {y = A} {z = A} (gfixCodomain .fst))
          (Codomain-reind-fst (ωSET ℓ) (ω.⋆IdL ω.id) (nf Cod.⋆ᴰ f))
      ∙ ωHom≡ {Y = A} (funExt λ n → funExt (gfixCodomain-fixed-pt n)))

  ωSETCod-Guarded : GuardedLogic (SET ℓ) (ℓ-suc ℓ) ℓ
  ωSETCod-Guarded = reindexGuardedLogicChosenReind (ΔF ℓ)
    (GuardedLogicCodomain PullbacksωSET ▷F nextNT guarded-fixed-pointsⱽωSET)
    ⦃ CodomainReind (ωSET ℓ) ⦄
