{-
  A family of marks on apex objects composes by pairing. Comparisons
  act on marks, including their higher paths. No choice of morphisms is
  required. A family with contractible marked fibers over the left
  leg presents a choice of representatives.

  Import this module qualified, e.g. as M, for M.Hom and M.Action.
-}
module Cubical.Categories.Span.Marked where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels using (isPropRetract)
open import Cubical.Categories.Category using (Category)
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Properties
open import Cubical.Categories.Span.Horizontal
open import Cubical.Categories.Span.Inverse
import Cubical.Categories.Span.Coherence as Laws
open import Cubical.WildCat.Base
open import Cubical.WildCat.Properties
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Functor

open WildCat
open wildIsIso
open WildBicategory
open WildNatIso
open WildNatTrans

module _ {ℓ ℓ'} where
  private variable
    A B C D : Category ℓ ℓ'

  record Marked (A B : Category ℓ ℓ') : Type (ℓ-suc (ℓ-max ℓ ℓ')) where
    constructor marked
    field
      base : Span A B ℓ ℓ'
      Mark : Category.ob (Span.apex base) → Type ℓ

  open Marked

  one : (A : Category ℓ ℓ') → Marked A A
  one A = marked (idSpan A) (λ _ → Unit*)

  seq : Marked A B → Marked B C → Marked A C
  seq (marked S M) (marked T N) =
    marked (composeSpan S T) (λ { ((x , y) , _) → M x × N y })

  Action : (X Y : Marked A B) → SpanMap (X .base) (Y .base) → Type ℓ
  Action X Y m = ∀ x → X .Mark x → Y .Mark (SpanMap.map m ⟅ x ⟆)

  Hom : Marked A B → Marked A B → Type (ℓ-max ℓ ℓ')
  Hom X Y = Σ[ m ∈ SpanMap (X .base) (Y .base) ] Action X Y m

  private
    over : {X Y : Marked A B} {f g : Hom X Y} (p : f .fst ≡ g .fst) →
      PathP (λ i → Action X Y (p i)) (f .snd) (g .snd) → f ≡ g
    over p q i = p i , q i

  MarkedCat : (A B : Category ℓ ℓ') → WildCat _ _
  MarkedCat A B .ob = Marked A B
  MarkedCat A B .Hom[_,_] = Hom
  MarkedCat A B .id = idSpanMap _ , (λ _ u → u)
  MarkedCat A B ._⋆_ (f , k) (g , l) =
    f ⋆S g , (λ x u → l _ (k x u))
  MarkedCat A B .⋆IdL {X} {Y} f =
    over {X = X} {Y} (⋆S-idL (f .fst)) (λ _ → f .snd)
  MarkedCat A B .⋆IdR {X} {Y} f =
    over {X = X} {Y} (⋆S-idR (f .fst)) (λ _ → f .snd)
  MarkedCat A B .⋆Assoc {X} {_} {_} {Y} f g h = over {X = X} {Y}
    (⋆S-assoc (f .fst) (g .fst) (h .fst))
    (λ _ x u → h .snd _ (g .snd _ (f .snd x u)))

  tensor : {X X' : Marked A B} {Y Y' : Marked B C} →
    Hom X X' → Hom Y Y' → Hom (seq X Y) (seq X' Y')
  tensor (f , k) (g , l) = horizontal f g ,
    (λ x u → k _ (u .fst) , l _ (u .snd))

  private
    invert : {X Y : Marked A B} (e : SpanIso (X .base) (Y .base))
      (p : Action X Y (isoMap e))
      (q : Action Y X (Inverse.inverse e)) →
      PathP (λ i → Action Y Y (Inverse.sec e i))
        (λ x u → p _ (q x u)) (λ _ u → u) →
      PathP (λ i → Action X X (Inverse.Other.law e i))
        (λ x u → q _ (p x u)) (λ _ u → u) →
      wildIsIso {C = MarkedCat A B} {x = X} {y = Y} (isoMap e , p)
    invert e p q s r .inv' = Inverse.inverse e , q
    invert {Y = Y} e p q s r .sect = over {X = Y} {Y} (Inverse.sec e) s
    invert {A = A} {B} {X} {Y} e p q s r .retr =
      twoSections (MarkedCat A B) {X} {Y}
      (isoMap e , p) (Inverse.inverse e , q) (Inverse.Other.back e , p)
      (over {X = Y} {Y} (Inverse.sec e) s)
      (over {X = X} {X} (Inverse.Other.law e) r)

  private
    dropL : (X : Marked A B) → Hom (seq (one A) X) X
    dropL X = isoMap (composeSpan-idL (X .base)) ,
      (λ _ u → u .snd)

    dropR : (X : Marked A B) → Hom (seq X (one B)) X
    dropR X = isoMap (composeSpan-idR (X .base)) ,
      (λ _ u → u .fst)

    regroup : (X : Marked A B) (Y : Marked B C) (Z : Marked C D) →
      Hom (seq (seq X Y) Z) (seq X (seq Y Z))
    regroup X Y Z = isoMap (composeSpan-assoc (X .base) (Y .base) (Z .base)) ,
      (λ { _ ((u , v) , w) → u , v , w })

  MarkedSpans : WildBicategory (ℓ-suc (ℓ-max ℓ ℓ'))
    (ℓ-suc (ℓ-max ℓ ℓ')) (ℓ-max ℓ ℓ')
  MarkedSpans .Obj = Category ℓ ℓ'
  MarkedSpans .hom = MarkedCat
  MarkedSpans .unit = one
  MarkedSpans .comp₁ A B C .WildFunctor.F-ob (X , Y) = seq X Y
  MarkedSpans .comp₁ A B C .WildFunctor.F-hom
    {X , Y} {U , V} (f , g) = tensor {X = X} {U} {Y} {V} f g
  MarkedSpans .comp₁ A B C .WildFunctor.F-id {X , Y} =
    over {X = seq X Y} {seq X Y}
      (horizontal-id (X .base) (Y .base)) (λ _ _ u → u)
  MarkedSpans .comp₁ A B C .WildFunctor.F-seq
    {X , Y} {_} {Z , W} (f , g) (h , k) =
    over {X = seq X Y} {seq Z W}
      (interchange (f .fst) (g .fst) (h .fst) (k .fst))
      (λ _ x u → h .snd _ (f .snd _ (u .fst)) ,
                 k .snd _ (g .snd _ (u .snd)))
  MarkedSpans .unitorL A B .trans .N-ob = dropL
  MarkedSpans .unitorL A B .trans .N-hom {X} {Y} f =
    over {X = seq (one A) X} {Y} (Laws.idL-natural (f .fst))
      (λ _ _ u → f .snd _ (u .snd))
  MarkedSpans .unitorL A B .isIs X =
    invert {X = seq (one A) X} {X}
      (composeSpan-idL (X .base)) (dropL X .snd)
      (λ _ u → tt* , u)
      (λ _ _ u → u) (λ _ _ u → u)
  MarkedSpans .unitorR A B .trans .N-ob = dropR
  MarkedSpans .unitorR A B .trans .N-hom {X} {Y} f =
    over {X = seq X (one B)} {Y} (Laws.idR-natural (f .fst))
      (λ _ _ u → f .snd _ (u .fst))
  MarkedSpans .unitorR A B .isIs X =
    invert {X = seq X (one B)} {X}
      (composeSpan-idR (X .base)) (dropR X .snd)
      (λ _ u → u , tt*)
      (λ _ _ u → u) (λ _ _ u → u)
  MarkedSpans .associator A B C D .trans .N-ob (X , Y , Z) = regroup X Y Z
  MarkedSpans .associator A B C D .trans .N-hom
    {X , Y , Z} {U , V , W} (f , g , h) =
    over {X = seq (seq X Y) Z} {seq U (seq V W)}
      (Laws.assoc-natural (f .fst) (g .fst) (h .fst))
      (λ _ _ u → f .snd _ (u .fst .fst) ,
                 g .snd _ (u .fst .snd) , h .snd _ (u .snd))
  MarkedSpans .associator A B C D .isIs (X , Y , Z) =
    invert {X = seq (seq X Y) Z} {seq X (seq Y Z)}
      (composeSpan-assoc (X .base) (Y .base) (Z .base))
      (regroup X Y Z .snd)
      ((λ { _ (u , v , w) → (u , v) , w }))
      (λ _ _ u → u) (λ _ _ u → u)
  MarkedSpans .triangle A B C X Y =
    over {X = seq (seq X (one B)) Y} {seq X Y}
      (Laws.triangle (X .base) (Y .base))
      (λ _ _ u → u .fst .fst , u .snd)
  MarkedSpans .pentagon A B C D E X Y Z W =
    over {X = seq (seq (seq X Y) Z) W} {seq X (seq Y (seq Z W))}
      (Laws.pentagon (X .base) (Y .base) (Z .base) (W .base))
      (λ { _ _ (((u , v) , w) , z) → u , v , w , z })

  open Span
  open Functor

  Unique : Marked A B → Type ℓ
  Unique {A = A} X = (a : Category.ob A) → isProp
    (Σ[ x ∈ Category.ob (X .base .apex) ] X .Mark x ×
      (X .base .left ⟅ x ⟆ ≡ a))

  uniqueOne : (A : Category ℓ ℓ') → Unique (one A)
  uniqueOne A a (x , _ , p) (y , _ , q) i =
    let z = isPropSingl (x , sym p) (y , sym q) i
    in z .fst , tt* , sym (z .snd)

  uniqueSeq : (X : Marked A B) (Y : Marked B C) →
    Unique X → Unique Y → Unique (seq X Y)
  uniqueSeq X Y m n a
    (((x , y) , p) , (u , v) , r) (((x' , y') , q) , (u' , v') , r') i =
    let l = m a (x , u , r) (x' , u' , r')
        k = isProp→PathP (λ j → n (X .base .right ⟅ l j .fst ⟆))
              (y , v , sym p) (y' , v' , sym q)
    in ((l i .fst , k i .fst) , sym (k i .snd .snd)) ,
       (l i .snd .fst , k i .snd .fst) , l i .snd .snd

  module _ (S : Span A B ℓ ℓ') (s : SplitSurjectiveOb (S .left)) where
    graph : Marked A B
    graph = marked S (fiber (λ a → s a .fst))

    uniqueGraph : Unique graph
    uniqueGraph a = isPropRetract out back back-out
      (subst (λ K → isProp (fiber K a))
        (sym (funExt (λ b → s b .snd)))
        (λ { (x , p) (y , q) i →
          let z = isPropSingl (x , sym p) (y , sym q) i
          in z .fst , sym (z .snd) }))
      where
      P = λ x → S .left ⟅ x ⟆ ≡ a
      X = Σ[ x ∈ Category.ob (S .apex) ] graph .Mark x × P x
      Y = fiber (λ b → S .left ⟅ s b .fst ⟆) a
      out : X → Y
      out (x , (b , p) , q) = b , subst P (sym p) q
      back : Y → X
      back (b , q) = s b .fst , (b , refl) , q
      back-out : ∀ w → back (out w) ≡ w
      back-out (x , (b , p) , q) i =
        p i , (b , λ j → p (i ∧ j)) , subst-filler P (sym p) q (~ i)
