{-# OPTIONS --lossy-unification #-}
module Gluing.BiCartesianClosedCategory.StackParametricity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Bool
import Cubical.Data.Empty as Empty
open import Cubical.Data.List hiding ([_])
open import Cubical.Data.List.Properties
open import Cubical.Data.Quiver.Base
open import Cubical.Data.Sigma as Sigma hiding (_×_)
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit
import Cubical.Data.Equality as Eq
open import Cubical.Functions.FunExtEquiv using (funExtDep)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.BiCartesianClosed.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Sets
open import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Forded
  as FreeBiCCC renaming ([_,_] to [_,+_])
open import Gluing.BiCartesianClosedCategory.BinaryLogicalRelation
open import Gluing.BiCartesianClosedCategory.IdentityExtension

open Functor
open Section

data OB : Type where
  stack : OB

private
  embedClosed : BiCCCExpr Empty.⊥ → BiCCCExpr OB
  embedClosed = recBiCCCExpr λ ()

data MOR : Type where
  emptyStack : MOR
  push : MOR
  pop : MOR
open QuiverOver

two : BiCCCExpr OB
two = ⊤ + ⊤

Two : Type
Two = Unit* {ℓ-zero} ⊎ Unit* {ℓ-zero}

encodeBool : Bool → Two
encodeBool true = inl tt*
encodeBool false = inr tt*

decodeBool : Two → Bool
decodeBool (inl _) = true
decodeBool (inr _) = false

StackQuiver : +×⇒Quiver ℓ-zero ℓ-zero
StackQuiver .+×⇒Quiver.ob = OB
StackQuiver .+×⇒Quiver.Q .mor = MOR
StackQuiver .+×⇒Quiver.Q .dom emptyStack = ⊤
StackQuiver .+×⇒Quiver.Q .cod emptyStack = ↑ stack
StackQuiver .+×⇒Quiver.Q .dom push = two × (↑ stack)
StackQuiver .+×⇒Quiver.Q .cod push = ↑ stack
StackQuiver .+×⇒Quiver.Q .dom pop = ↑ stack
StackQuiver .+×⇒Quiver.Q .cod pop = ⊤ + (two × (↑ stack))

private
  module FREE =
    BiCartesianClosedCategory
      (FreeBiCartesianClosedCategory StackQuiver)

headPop : List Bool →
  Unit* {ℓ-zero} ⊎ (Σ[ _ ∈ Two ] (List Bool))
headPop [] = inl tt*
headPop (b ∷ xs) = inr (encodeBool b , xs)

reversePoppedStack :
  Unit* {ℓ-zero} ⊎ (Σ[ _ ∈ Two ] (List Bool)) →
  Unit* ⊎ (Σ[ _ ∈ Two ] (List Bool))
reversePoppedStack (inl u) = inl u
reversePoppedStack (inr (b , xs)) = inr (b , rev xs)

reversePop : List Bool →
  Unit* ⊎ (Σ[ _ ∈ Two ] (List Bool))
reversePop ys = reversePoppedStack (headPop (rev ys))

HeadFirstInterpretation :
  Interpretation StackQuiver SETBiCCC SETGenEltBCCCⱽ
HeadFirstInterpretation =
  FreeBiCCC.mkElimInterpᴰ
    (λ { stack → List Bool , isOfHLevelList 0 isSetBool })
    λ { emptyStack → λ _ → []
      ; push → λ (b , xs) → decodeBool b ∷ xs
      ; pop → headPop }

HeadFirst : CartesianFunctor FREE.CC (SET ℓ-zero)
HeadFirst =
  interpretation StackQuiver SETBiCCC SETGenEltBCCCⱽ
    HeadFirstInterpretation

ReverseStoredInterpretation :
  Interpretation StackQuiver SETBiCCC SETGenEltBCCCⱽ
ReverseStoredInterpretation =
  FreeBiCCC.mkElimInterpᴰ
    (λ { stack → List Bool , isOfHLevelList 0 isSetBool })
    λ { emptyStack → λ _ → []
      ; push → λ (b , xs) → xs ++ (decodeBool b ∷ [])
      ; pop → reversePop }

ReverseStored : CartesianFunctor FREE.CC (SET ℓ-zero)
ReverseStored =
  interpretation StackQuiver SETBiCCC SETGenEltBCCCⱽ
    ReverseStoredInterpretation

private
  sameTwo : ∀ {b c : Two} (u : Unit* {ℓ-zero} Sigma.× Unit* {ℓ-zero})
    → (b' : Unit* {ℓ-zero} → Two)
    → (b' (u .fst) , b' (u .snd)) ≡ (b , c) → b ≡ c
  sameTwo u b' p =
    cong fst (sym p) ∙ cong b' (isPropUnit* (u .fst) (u .snd)) ∙ cong snd p

  pushHead : ∀ {b c : Two} {xs ys ys' : List Bool}
    (u : Unit* {ℓ-zero} Sigma.× Unit* {ℓ-zero}) (b' : Unit* {ℓ-zero} → Two)
    → (b' (u .fst) , b' (u .snd)) ≡ (b , c)
    → (rev ys' , ys') ≡ (xs , ys)
    → rev (ys ++ (decodeBool c ∷ [])) ≡ decodeBool b ∷ xs
  pushHead {c = c} {ys = ys} u b' e r =
    rev-snoc ys (decodeBool c)
    ∙ cong₂ _∷_ (cong decodeBool (sym (sameTwo u b' e)))
      (cong (λ w → rev (w .snd)) (sym r) ∙ cong fst r)

  snd₂ : ∀ {A B C D : Type} → (A Sigma.× B) Sigma.× (C Sigma.× D) → B Sigma.× D
  snd₂ v = v .fst .snd , v .snd .snd

  popPath : ∀ {xs ys} → xs ≡ rev ys
    → (headPop xs , reversePoppedStack (headPop xs))
      ≡ (headPop xs , reversePop ys)
  popPath q = ΣPathP (refl ,
    cong (λ zs → reversePoppedStack (headPop zs)) q)

StackPointwise : CartesianFunctor FREE.CC (SET ℓ-zero)
StackPointwise = pointwise StackQuiver SETBiCCC SETGenEltBCCCⱽ
  HeadFirstInterpretation ReverseStoredInterpretation

StackRelationOb : ∀ o → Categoryᴰ.ob[ GENELT (SET ℓ-zero) ]
  (StackPointwise .fst .F-ob (↑ o))
StackRelationOb stack =
  (List Bool , isOfHLevelList 0 isSetBool) , λ ys → rev ys , ys

popRelation : ∀ xs ys → xs ≡ rev ys →
  fiber
    (FreeBiCCC.elimOb StackQuiver
      (FreeBiCCC.elimLocalMotive StackQuiver StackPointwise SETGenEltBCCCⱽ)
      StackRelationOb
      (+×⇒Quiver.cod StackQuiver pop) .snd)
    (StackPointwise .fst .F-hom (↑ₑ StackQuiver pop) (xs , ys))
popRelation [] ys q = inl (tt* , tt*) , popPath q
popRelation (true ∷ xs) ys q =
  inr ((((inl (tt* , tt*) , (encodeBool true , xs) , (encodeBool true , rev xs))
      , refl)
    , ((rev xs , (encodeBool true , xs) , (encodeBool true , rev xs))
      , ΣPathP (rev-rev xs , refl)))
    , refl)
  , popPath q
popRelation (false ∷ xs) ys q =
  inr ((((inr (tt* , tt*)
      , (encodeBool false , xs) , (encodeBool false , rev xs))
      , refl)
    , ((rev xs , (encodeBool false , xs) , (encodeBool false , rev xs))
      , ΣPathP (rev-rev xs , refl)))
    , refl)
  , popPath q

StackRelationGenerators :
  LogicalRelationGenerators StackQuiver SETBiCCC SETGenEltBCCCⱽ
    HeadFirstInterpretation ReverseStoredInterpretation
StackRelationGenerators =
  FreeBiCCC.mkElimInterpᴰ StackRelationOb
    λ { emptyStack → (λ _ → []) , refl
      ; push →
        (λ ((((_ , (_ , (c , ys))) , _) , _) , _) → ys ++ (decodeBool c ∷ []))
        , funExt λ
          { ((((inl u , ((b , xs) , (c , ys))) , e) , ((ys' , _) , p)) , q) →
              ΣPathP (pushHead u inl e (p ∙ cong snd₂ (sym q)) , refl)
          ; ((((inr u , ((b , xs) , (c , ys))) , e) , ((ys' , _) , p)) , q) →
              ΣPathP (pushHead u inr e (p ∙ cong snd₂ (sym q)) , refl) }
      ; pop → (λ ys → popRelation (rev ys) ys refl .fst)
        , funExt λ ys → popRelation (rev ys) ys refl .snd
      }

StackLogicalRelation =
  logicalRelation StackQuiver SETBiCCC SETGenEltBCCCⱽ
    HeadFirstInterpretation ReverseStoredInterpretation
    StackRelationGenerators

infix 4 _≈_
_≈_ : ∀ {A : BiCCCExpr Empty.⊥} →
  HeadFirst .fst .F-ob (embedClosed A) .fst →
  ReverseStored .fst .F-ob (embedClosed A) .fst →
  Type
_≈_ {A = A} x y =
  PathP
    (λ i →
      closedInterpretation≡ StackQuiver
        HeadFirstInterpretation ReverseStoredInterpretation
        StackRelationGenerators A i)
    x y

stack-representation-independence :
  (A B : BiCCCExpr Empty.⊥)
    (client : FREE.C [ embedClosed A , embedClosed B ]) →
  _≈_ {A = A ⇒ B}
    (HeadFirst .fst .F-hom client)
    (ReverseStored .fst .F-hom client)
stack-representation-independence A B client =
  funExtDep λ {x} {y} p →
    identityExtensionHom StackQuiver
      HeadFirstInterpretation ReverseStoredInterpretation
      StackRelationGenerators A B client x y p

private
  module Examples where
    client : Expr StackQuiver ⊤ (⊤ + ⊤)
    client =
      ((⟨ !ₑ Eq.refl ⋆ₑ σ₁ Eq.refl Eq.refl , ↑ₑ StackQuiver emptyStack ⟩
          Eq.refl
        ⋆ₑ ↑ₑ StackQuiver push) ⋆ₑ ↑ₑ StackQuiver pop)
      ⋆ₑ [ !ₑ Eq.refl ⋆ₑ σ₂ Eq.refl Eq.refl ,+ π₁ Eq.refl Eq.refl ] Eq.refl

    _ : Sum.rec (λ _ → true) (λ _ → false)
      (StackLogicalRelation .F-homᴰ client .fst (tt* , tt*))
        ≡ true
    _ = refl

    _ : (i : I) → Sum.rec (λ _ → true) (λ _ → false)
      (stack-representation-independence ⊤ (⊤ + ⊤) client i tt*) ≡ true
    _ = λ i → refl
