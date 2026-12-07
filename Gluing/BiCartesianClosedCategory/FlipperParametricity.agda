{-# OPTIONS --lossy-unification #-}
module Gluing.BiCartesianClosedCategory.FlipperParametricity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)

open import Cubical.Data.Bool
import Cubical.Data.Empty as Empty
open import Cubical.Data.Nat hiding (_+_)
open import Cubical.Data.Sum as Sum renaming (rec to rec⊎)
open import Cubical.Data.Unit
open import Cubical.Data.Sigma as Sigma hiding (_×_)
open import Cubical.Data.Quiver.Base
open import Cubical.Functions.FunExtEquiv using (funExtDep)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Limits.BiCartesianClosed.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Sets
open import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Forded as FreeBiCCC
  renaming ([_,_] to [_,+_])
open import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Quiver
open import Gluing.BiCartesianClosedCategory.BinaryLogicalRelation
open import Gluing.BiCartesianClosedCategory.IdentityExtension

open Functor
open Section

module _ where
  data OB : Type where
    X : OB

  private
    embedClosed : BiCCCExpr Empty.⊥ → BiCCCExpr OB
    embedClosed = recBiCCCExpr λ ()

  data MOR : Type ℓ-zero where
    init flip read : MOR

  open QuiverOver

  FlipperQuiver : +×⇒Quiver ℓ-zero ℓ-zero
  FlipperQuiver .+×⇒Quiver.ob = OB
  FlipperQuiver .+×⇒Quiver.Q .mor = MOR
  FlipperQuiver .+×⇒Quiver.Q .dom init = ⊤
  FlipperQuiver .+×⇒Quiver.Q .cod init = ↑ X
  FlipperQuiver .+×⇒Quiver.Q .dom flip = ↑ X
  FlipperQuiver .+×⇒Quiver.Q .cod flip = ↑ X
  FlipperQuiver .+×⇒Quiver.Q .dom read = ↑ X
  FlipperQuiver .+×⇒Quiver.Q .cod read = ⊤ + ⊤

  private
    module FREE =
      BiCartesianClosedCategory
        (FreeBiCartesianClosedCategory FlipperQuiver)

  InterpBoolData :
    Interpretation FlipperQuiver SETBiCCC SETCodBCCCⱽ
  InterpBoolData =
    FreeBiCCC.mkElimInterpᴰ (λ{X → Bool , isSetBool})
        λ {init → λ _ → true
         ; flip → not
         ; read → if_then inl _ else inr _}

  InterpBool : CartesianFunctor FREE.CC (SET _)
  InterpBool =
    interpretation FlipperQuiver SETBiCCC SETCodBCCCⱽ
      InterpBoolData

  even : ℕ → Lift ℓ-zero Unit ⊎ Lift ℓ-zero Unit
  even zero = inl _
  even (suc zero) = inr _
  even (suc (suc n)) = even n

  evenb : ℕ → Bool
  evenb n = Sum.rec (λ _ → true) (λ _ → false) (even n)

  evenb-suc : ∀ n → evenb (suc n) ≡ not (evenb n)
  evenb-suc zero = refl
  evenb-suc (suc zero) = refl
  evenb-suc (suc (suc n)) = evenb-suc n

  InterpNatData :
    Interpretation FlipperQuiver SETBiCCC SETCodBCCCⱽ
  InterpNatData =
    FreeBiCCC.mkElimInterpᴰ
      (λ {X  → ℕ , isSetℕ })
      λ {init → λ _ → zero
        ; flip → suc
        ; read → even}

  InterpNat : CartesianFunctor FREE.CC (SET _)
  InterpNat =
    interpretation FlipperQuiver SETBiCCC SETCodBCCCⱽ
      InterpNatData

  BoolNatRelationOb : ∀ o → Categoryᴰ.ob[ Codomain (SET ℓ-zero) ]
    ((pointwise FlipperQuiver SETBiCCC SETCodBCCCⱽ
      InterpBoolData InterpNatData) .fst .F-ob (↑ o))
  BoolNatRelationOb X = (ℕ , isSetℕ) , λ n → evenb n , n

  readRelation : ∀ n →
    fiber
      (FreeBiCCC.elimOb FlipperQuiver
        (FreeBiCCC.elimLocalMotive FlipperQuiver
          (pointwise FlipperQuiver SETBiCCC SETCodBCCCⱽ
            InterpBoolData InterpNatData)
          SETCodBCCCⱽ)
        BoolNatRelationOb
        (+×⇒Quiver.cod FlipperQuiver read) .snd)
      ((pointwise FlipperQuiver SETBiCCC SETCodBCCCⱽ
        InterpBoolData InterpNatData) .fst .F-hom
        (↑ₑ FlipperQuiver read) (evenb n , n))
  readRelation zero = inl (tt* , lift tt) , refl
  readRelation (suc zero) = inr (tt* , lift tt) , refl
  readRelation (suc (suc n)) = readRelation n

  BoolNatRelationGenerators :
    LogicalRelationGenerators FlipperQuiver SETBiCCC SETCodBCCCⱽ
      InterpBoolData InterpNatData
  BoolNatRelationGenerators =
    FreeBiCCC.mkElimInterpᴰ BoolNatRelationOb
      λ { init → (λ _ → zero) , refl
        ; flip → suc , funExt λ n → ΣPathP (evenb-suc n , refl)
        ; read → (λ n → readRelation n .fst) , funExt λ n → readRelation n .snd }

  FlipperLogicalRelation =
    logicalRelation FlipperQuiver SETBiCCC SETCodBCCCⱽ
      InterpBoolData InterpNatData BoolNatRelationGenerators

  infix 4 _≈_
  _≈_ : ∀ {A : BiCCCExpr Empty.⊥} →
    InterpBool .fst .F-ob (embedClosed A) .fst →
    InterpNat .fst .F-ob (embedClosed A) .fst →
    Type
  _≈_ {A = A} x y =
    PathP
      (λ i →
        closedInterpretation≡ FlipperQuiver
          InterpBoolData InterpNatData BoolNatRelationGenerators A i)
      x y

  flipper-representation-independence :
    (A B : BiCCCExpr Empty.⊥)
      (client : FREE.C [ embedClosed A , embedClosed B ]) →
    _≈_ {A = A ⇒ B}
      (InterpBool .fst .F-hom client)
      (InterpNat .fst .F-hom client)
  flipper-representation-independence A B client =
    funExtDep λ {x} {y} p →
      identityExtensionHom FlipperQuiver
        InterpBoolData InterpNatData BoolNatRelationGenerators
        A B client x y p

  private
    module Examples where
      isInl : ∀ {ℓa ℓb} {X : Type ℓa} {Y : Type ℓb} → X ⊎ Y → Bool
      isInl (inl _) = true
      isInl (inr _) = false

      client : Expr FlipperQuiver ⊤ (⊤ + ⊤)
      client = (↑ₑ FlipperQuiver init ⋆ₑ ↑ₑ FlipperQuiver flip)
        ⋆ₑ ↑ₑ FlipperQuiver read

      _ : isInl
        (FlipperLogicalRelation .F-homᴰ client .fst (tt* , tt*))
        ≡ false
      _ = refl

      _ : (i : I) → isInl
        (flipper-representation-independence ⊤ (⊤ + ⊤) client i tt*) ≡ false
      _ = λ i → refl
