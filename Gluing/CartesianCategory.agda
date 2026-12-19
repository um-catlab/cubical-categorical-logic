{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianCategory where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Relation.Nullary hiding (⟪_⟫)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Properties
open import Cubical.Data.Bool
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Quiver.Base

open import Cubical.Categories.Category renaming (isIso to isIsoC)
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Free.CartesianCategory.Base
open import Cubical.Categories.Instances.Free.CartesianCategory.UncurriedElim as FreeCC
open import
    Cubical.Categories.Instances.Free.CartesianCategory.ProductQuiver
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Instances.Sets hiding (PullbacksSET)
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Instances.Sets.More
open import Cubical.Categories.Instances.Sets.Properties

open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Sets
open import Gluing.Canonicity

open import Cubical.Tactics.CategorySolver.Reflection

open Category
open Section

-- TODO: add an object that nothing uses, for a second example
module _ where
  data OB : Type ℓ-zero where
    ans : OB

  discreteOB : Discrete OB
  discreteOB = sectionDiscrete {A = ℕ}
    (λ _ → ans)
    (λ _ → 0)
    (λ { ans → refl })
    discreteℕ

  isSetOB : isSet OB
  isSetOB = Discrete→isSet discreteOB

  data MOR : Type ℓ-zero where
    t,f : MOR

  discreteMOR : Discrete MOR
  discreteMOR = sectionDiscrete {A = ℕ}
    (λ _ → t,f)
    (λ _ → 0)
    (λ { t,f → refl })
    discreteℕ

  isSetMOR : isSet MOR
  isSetMOR = Discrete→isSet discreteMOR

  dom cod : MOR → ProdExpr OB

  dom t,f = ⊤
  cod t,f = (↑ ans) × (↑ ans)

  QUIVER : ×Quiver _ _
  QUIVER .×Quiver.ob = OB
  QUIVER .×Quiver.Q .QuiverOver.mor = MOR
  QUIVER .×Quiver.Q .QuiverOver.dom = dom
  QUIVER .×Quiver.Q .QuiverOver.cod = cod

  private module Q = ×Quiver QUIVER

  FREECC : CartesianCategory _ _
  FREECC = FreeCartesianCategory QUIVER

  private
    module FREECC = CartesianCategory FREECC
  open TerminalNotation FREECC.term
  open BinProductsNotation FREECC.bp

  [ans] : FREECC.C .ob
  [ans] = ↑ ans

  [t] [f] : FREECC.C [ 𝟙 , [ans] ]
  [t] = (↑ₑ (t,f)) ⋆ₑ Exp.π₁
  [f] = (↑ₑ (t,f)) ⋆ₑ Exp.π₂

  [t]≠[f] : ¬ ([t] ≡ [f])
  [t]≠[f] p = true≢false (cong n p)
    where
    sem : Functor (FREECC.C) (SET ℓ-zero)
    sem = FreeCC.rec _
      SETCC
      (mkInterpᴰ (λ { ans → Bool , isSetBool })
                 (λ { t,f (lift tt) → true , false }))
    n : FREECC.C [ 𝟙 , [ans] ] → Bool
    n e = (sem ⟪ e ⟫) tt*

  quoteBool : Bool → FREECC.C [ 𝟙 , [ans] ]
  quoteBool = if_then [t] else [f]

  private
    const : ∀ {o} (g : FREECC.C [ 𝟙 , o ]) (e : FREECC.C [ 𝟙 , 𝟙 ])
      → g ≡ e ⋆⟨ FREECC.C ⟩ g
    const g e =
      sym (FREECC.C .⋆IdL _) ∙ cong₂ (seq' FREECC.C) 𝟙extensionality refl

  Canonicalize : Section (FREECC.C [ 𝟙 ,-]) (GENELT (SET ℓ-zero))
  Canonicalize = elimLocalComma QUIVER Id (FREECC.C [ 𝟙 ,-]) IdentityAdjunction
    PullbacksSET
    (mkInterpᴰ (λ { ans → (Bool , isSetBool) , quoteBool })
    (λ { t,f → (λ z → let p = z ⋆⟨ FREECC.C ⟩ ↑ₑ t,f in
      ((((true , p) , const [t] z ∙ sym (FREECC.C .⋆Assoc _ _ _))
      , ((false , p) , const [f] z ∙ sym (FREECC.C .⋆Assoc _ _ _)))
      , refl))
      , refl }))

  canonicity : ∀ e → fiber quoteBool e
  canonicity = canonicalize {ℓC = ℓ-zero} {ℓC' = ℓ-zero} {C = FREECC.C} 𝟙
    Canonicalize (FREECC.C .id , refl)

  decide : FREECC.C [ 𝟙 , [ans] ] → Bool
  decide e = canonicity e .fst

  private
    module Examples where
      _ : decide ((⟨ [f] , [t] ⟩ ⋆ₑ Exp.π₂) ⋆ₑ idₑ) ≡ true
      _ = refl

      _ : decide (⟨ [f] , [t] ⟩ ⋆ₑ Exp.π₁) ≡ false
      _ = refl
