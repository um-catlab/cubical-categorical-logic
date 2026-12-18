{-
  Spans with chosen lifts of morphisms and maps preserving those lifts.
  The choices need not preserve identities or composition.

  For fixed endpoints, a split full left leg chooses a lift of each
  morphism between their images. A span map preserves these choices
  exactly when it sends selected morphisms to selected morphisms.
  This formulation avoids transporting the input morphism along the
  map's triangle. In a composite, a morphism is selected exactly when
  both of its components are selected.
-}
module Cubical.Categories.Span.Split where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Properties
open import Cubical.Categories.Span.Inverse
open import Cubical.WildCat.Base using (WildCatIso; wildiso)
open import Cubical.Categories.Span.Bicategory
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Displayed
open import Cubical.WildCat.Bicategory.HomProperty₂

open Span
open SpanMap
open Functor
open Decoration

module _ {ℓ ℓ'} where
  private variable
    A B C : Category ℓ ℓ'

  Chosen : (A B : Category ℓ ℓ') → Span A B ℓ ℓ' → Type (ℓ-max ℓ ℓ')
  Chosen A B S = SplitFull (S .left)

  choices : Decoration (Spans ℓ ℓ') (λ A → A) Chosen
  choices .one A x y f = f , refl
  choices .seq A B C {S} {T} = LeftLeg.lifts₁ split S T

  private
    Base = decorated (Spans ℓ ℓ') (λ A → A) choices
    SplitSpan : Category ℓ ℓ' → Category ℓ ℓ' → Type (ℓ-suc (ℓ-max ℓ ℓ'))
    SplitSpan A B = Σ (Span A B ℓ ℓ') (Chosen A B)

  module Selection {A B : Category ℓ ℓ'} (F : SplitSpan A B) where
    private
      S : Span A B ℓ ℓ'
      S = F .fst
      u = F .snd

    Selected : ∀ x y → S .apex [ x , y ] → Type ℓ'
    Selected x y f = u x y (S .left .F-hom f) .fst ≡ f

    selected : ∀ x y h → Selected x y (u x y h .fst)
    selected x y h = cong (λ g → u x y g .fst) (u x y h .snd)

  open Selection

  Preserves : (F G : SplitSpan A B) → SpanMap (F .fst) (G .fst) →
    Type (ℓ-max ℓ ℓ')
  Preserves F G m = ∀ x y f → Selected F x y f →
    Selected G (m .map ⟅ x ⟆) (m .map ⟅ y ⟆) (m .map .F-hom f)

  module Pair {A B C : Category ℓ ℓ'}
              (F : SplitSpan A B) (G : SplitSpan B C) where
    private
      S : Span A B ℓ ℓ'
      S = F .fst
      T : Span B C ℓ ℓ'
      T = G .fst
      module L = LeftLeg split S T
      module P = L.P
      FG : SplitSpan A C
      FG = composeSpan S T , L.lifts₁ (F .snd) (G .snd)

    Components : ∀ x y → P.apex [ x , y ] → Type ℓ'
    Components x y h =
      Selected F (P.π₁ ⟅ x ⟆) (P.π₁ ⟅ y ⟆) (h .fst .fst) ×
      Selected G (P.π₂ ⟅ x ⟆) (P.π₂ ⟅ y ⟆) (h .fst .snd)

    decompose : ∀ x y h → Selected FG x y h → Components x y h
    decompose x y h p = subst (Components x y) p
      (selected F _ _ (S .left .F-hom (h .fst .fst)) ,
       selected G _ _ (P.Hom.across₁ x y
         (F .snd _ _ (S .left .F-hom (h .fst .fst)) .fst)))

    combine : ∀ x y h → Components x y h → Selected FG x y h
    combine x y h (p , q) = Σ≡Prop (P.unique x y) (λ i → p i , r i)
      where
      r = cong (λ g → G .snd (P.π₂ ⟅ x ⟆) (P.π₂ ⟅ y ⟆) g .fst)
            (cong (P.Hom.across₁ x y) p ∙ fromPathP (h .snd)) ∙ q

  preserving : HomProperty₂ {r = ℓ-max ℓ ℓ'} Base
  preserving .HomProperty₂.over = Preserves
  preserving .HomProperty₂.prop F G m = isPropΠ4 λ _ _ _ _ →
    Category.isSetHom (G .fst .apex) _ _
  preserving .HomProperty₂.ids F x y f p = p
  preserving .HomProperty₂.vertical F G K {u} p q x y f s =
    q (u .map ⟅ x ⟆) (u .map ⟅ y ⟆) (u .map .F-hom f) (p x y f s)
  preserving .HomProperty₂.compose₂ F F' G G' {u} {v} p q x y f s =
    Pair.combine F' G' _ _ _
      (p _ _ _ (parts .fst) , q _ _ _ (parts .snd))
    where
    parts = Pair.decompose F G x y f s
  preserving .HomProperty₂.left {a} F =
    (λ x y f p → Pair.decompose E F x y f p .snd) ,
    (λ x y f p → Pair.combine E F _ _ _ (refl , p))
    where
    E = idSpan a , choices .one a
  preserving .HomProperty₂.right {b = b} F =
    (λ x y f p → Pair.decompose F E x y f p .fst) ,
    (λ x y f p → Pair.combine F E _ _ _ (p , refl))
    where
    E = idSpan b , choices .one b
  preserving .HomProperty₂.assoc F G K =
    (λ x y f p i →
      let ((u , v) , q) , w = p i .fst
      in (u , (v , w) , p i .snd) , q) ,
    (λ x y f p i →
      let u , (v , w) , q = p i .fst
      in (((u , v) , p i .snd) , w) , q)

  SplitSpans : WildBicategory _ _ _
  SplitSpans = restrict Base preserving

  splitIso : (F G : SplitSpan A B) (e : SpanIso (F .fst) (G .fst)) →
    Preserves F G (isoMap e) → Preserves G F (Inverse.inverse e) →
    WildCatIso (WildBicategory.hom SplitSpans A B) F G
  splitIso F G e p q = wildiso
    (isoMap e , p) (Inverse.inverse e , q)
    (Σ≡Prop (HomProperty₂.prop preserving G G) (Inverse.sec e))
    (Σ≡Prop (HomProperty₂.prop preserving F F) (Inverse.ret e))

  -- At the object level the chosen preimage and its path also
  -- rebracket definitionally. Object paths need not be propositions.
  module _ {D : Category ℓ ℓ'} (S : Span A B ℓ ℓ') (T : Span B C ℓ ℓ')
           (U : Span C D ℓ ℓ') where
    private
      module ST = LeftLeg split S T
      module TU = LeftLeg split T U
      module L = LeftLeg split (composeSpan S T) U
      module R = LeftLeg split S (composeSpan T U)
      α = SpanIso.forward (composeSpan-assoc S T U)

    covers-assoc : (s : SplitSurjectiveOb (S .left))
      (t : SplitSurjectiveOb (T .left)) (u : SplitSurjectiveOb (U .left))
      (a : Category.ob A) →
      let x , p = L.covers₁ (ST.covers₁ s t) u a
      in (α ⟅ x ⟆ , p) ≡ R.covers₁ s (TU.covers₁ t u) a
    covers-assoc s t u a = refl

    lifts-assoc : (s : SplitFull (S .left)) (t : SplitFull (T .left))
      (u : SplitFull (U .left)) (x y : L.P.Obj) (f : _) →
      let h , p = L.lifts₁ (ST.lifts₁ s t) u x y f
      in (α .F-hom h , p) ≡
         R.lifts₁ s (TU.lifts₁ t u) (α ⟅ x ⟆) (α ⟅ y ⟆) f
    lifts-assoc s t u x y f = refl
