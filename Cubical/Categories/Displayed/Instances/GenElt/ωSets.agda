{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.GenElt.ωSets where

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
  using (TerminalsⱽReindex)
open import Cubical.Categories.Displayed.Instances.Reindex.Fibration
  using (isFibrationReindex)
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Limits
open import Cubical.Categories.Displayed.Instances.GenElt.Fibration
open import Cubical.Categories.Displayed.Instances.GenElt.Guarded

open Functor
open Functorᴰ

module _ (ℓ : Level) where
  ΔF : Functor (SET ℓ) (ωSET ℓ)
  ΔF .F-ob X = Δ ⟨ X ⟩ , λ _ → X .snd
  ΔF .F-hom f = (λ _ → f) , λ _ x x' e → cong f e
  ΔF .F-id = refl
  ΔF .F-seq f g = refl

  ωSETGenElt : ChosenReindCategoryᴰ (SET ℓ) (ℓ-suc ℓ) ℓ
  ωSETGenElt = reindexChosenReind (GENELTReind (ωSET ℓ)) ΔF

  private
    module ωSETGenElt = ChosenReindNotation ωSETGenElt

  module _ {X : hSet ℓ} (P : ⟨ X ⟩ → ωSet ℓ) where
    ∫ωT : ωType ℓ
    ∫ωT .fst n = Σ[ x ∈ ⟨ X ⟩ ] P x .fst .fst n
    ∫ωT .snd n z = z .fst , P (z .fst) .fst .snd n (z .snd)

    Σω : ωSETGenElt.ob[ X ]
    Σω .fst = ∫ωT , λ n → isSetΣ (X .snd) λ x → P x .snd n
    Σω .snd .fst n = fst
    Σω .snd .snd n z z' e = cong fst e

module _ {ℓ : Level} where
  private
    module GenElt = ChosenReindNotation (GENELTReind (ωSET ℓ))

  module _ {B : ωSet ℓ} {a : GenElt.ob[ B ]}
    (f : GenElt.v[ B ] [ ▷GENELT PullbacksωSET ▷F nextNT a , a ]) where
    private
      Pext = PullbackωEq {L = ▷ωSet (a .fst)} {M = ▷ωSet B} {R = B}
        (▷Hom (a .snd)) next

      f-π : ∀ n w → a .snd .fst n (f .fst .fst n w) ≡ w .fst .snd
      f-π n w i = f .snd i .fst n w

      gfixGENELT-it : ∀ n (b : B .fst .fst n)
        → Σ[ x ∈ a .fst .fst .fst n ] a .snd .fst n x ≡ b
      gfixGENELT-it zero b .fst = f .fst .fst zero ((tt* , b) , refl)
      gfixGENELT-it zero b .snd = f-π zero _
      gfixGENELT-it (suc n) b .fst = f .fst .fst (suc n)
        ( (gfixGENELT-it n (B .fst .snd n b) .fst , b)
        , gfixGENELT-it n (B .fst .snd n b) .snd)
      gfixGENELT-it (suc n) b .snd = f-π (suc n) _

      gfixGENELT-nat : ∀ n b
        → a .fst .fst .snd n (gfixGENELT-it (suc n) b .fst)
          ≡ gfixGENELT-it n (B .fst .snd n b) .fst
      gfixGENELT-nat zero b = f .fst .snd zero _ _ (Pext refl)
      gfixGENELT-nat (suc n) b = f .fst .snd (suc n) _ _
        (Pext (≡-× (gfixGENELT-nat n (B .fst .snd (suc n) b)) refl))

      gfixGENELT : GenElt.v[ B ] [ TerminalsⱽGENELT B .fst , a ]
      gfixGENELT .fst .fst n b = gfixGENELT-it n b .fst
      gfixGENELT .fst .snd n b b' e =
        gfixGENELT-nat n b ∙ cong (λ b → gfixGENELT-it n b .fst) e
      gfixGENELT .snd = ωHom≡ {Y = B} λ i n b → gfixGENELT-it n b .snd i

      gfixGENELT-fixed-pt : ∀ n b
        → f .fst .fst n
            (nextGENELTHom PullbacksωSET ▷F nextNT a .fst .fst n
              (gfixGENELT-it n b .fst))
          ≡ gfixGENELT-it n b .fst
      gfixGENELT-fixed-pt zero b =
        cong (f .fst .fst zero) (Pext (≡-× refl (gfixGENELT-it zero b .snd)))
      gfixGENELT-fixed-pt (suc n) b = cong (f .fst .fst (suc n))
        (Pext (≡-× (gfixGENELT-nat n b) (gfixGENELT-it (suc n) b .snd)))

    guarded-fixed-pointsⱽωSET : fixed-pointⱽ (GENELTReind (ωSET ℓ)) B
      (TerminalsⱽGENELT B .fst)
      (nextGENELTHom PullbacksωSET ▷F nextNT a GenElt.⋆ⱽ f)
    guarded-fixed-pointsⱽωSET =
      fixed-pointⱽGENELT PullbacksωSET ▷F nextNT f gfixGENELT
        (ωHom≡ {Y = a .fst} (funExt λ n → funExt (gfixGENELT-fixed-pt n)))

  ωSETGenElt-Guarded : GuardedLogic (SET ℓ) (ℓ-suc ℓ) ℓ
  ωSETGenElt-Guarded = reindexGuardedLogic (ΔF ℓ)
    (GuardedLogicGENELT PullbacksωSET ▷F nextNT guarded-fixed-pointsⱽωSET)
