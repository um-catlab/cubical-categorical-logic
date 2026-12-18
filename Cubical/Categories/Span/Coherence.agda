{-
  Triangle and pentagon for spans of functors. A map remembers both
  commuting paths. Equality therefore compares the witnesses as well as
  the apex functors, even when the object types are not sets.
-}
module Cubical.Categories.Span.Coherence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Limits.Pullback.Path
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Properties

open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Horizontal

private
  variable
    ℓA ℓA' ℓB ℓB' ℓC ℓC' ℓD ℓD' ℓE ℓE' : Level
    ℓS ℓS' ℓT ℓT' ℓU ℓU' ℓV ℓV' : Level
    A : Category ℓA ℓA'
    B : Category ℓB ℓB'
    C : Category ℓC ℓC'
    D : Category ℓD ℓD'
    E : Category ℓE ℓE'

open Span
open Functor

open SpanMap

private
  pad : ∀ {ℓ} {X : Type ℓ} {x y : X} (p : x ≡ y) → p ≡ refl ∙ p ∙ refl
  pad p = rUnit p ∙ lUnit (p ∙ refl)

module Triangle {B : Category ℓB ℓB'} (S : Span A B ℓS ℓS')
                (T : Span B C ℓT ℓT') where
  private
    module P = PathPullback (S .right) (T .left)

  direct = horizontal (isoMap (composeSpan-idR S)) (idSpanMap T)
  via = isoMap (composeSpan-assoc S (idSpan B) T) ⋆S
        horizontal (idSpanMap S) (isoMap (composeSpan-idL T))

  -- Both routes join the matches on either side of the identity span.
  triangle : direct ≡ via
  triangle = spanMapPath direct via (Functor≡
    (λ { ((((x , _) , p) , y) , q) j →
      (x , y) , (cong (p ∙_) (sym (rUnit q)) ∙ lUnit (p ∙ q)) j })
    (λ _ → ΣPathPProp (P.unique _ _) refl))
    (λ _ → compPathRefl) (λ _ → compPathRefl)

module Pentagon (S : Span A B ℓS ℓS') (T : Span B C ℓT ℓT')
                (U : Span C D ℓU ℓU') (V : Span D E ℓV ℓV') where
  private
    UV = composeSpan U V
    TUV = composeSpan T UV
    target = composeSpan S TUV
    module P = PathPullback (S .right) (TUV .left)
    module Q = PathPullback (T .right) (UV .left)
    module R = PathPullback (U .right) (V .left)

  short = isoMap (composeSpan-assoc (composeSpan S T) U V) ⋆S
          isoMap (composeSpan-assoc S T UV)
  long = horizontal (isoMap (composeSpan-assoc S T U)) (idSpanMap V) ⋆S
         isoMap (composeSpan-assoc S (composeSpan T U) V) ⋆S
         horizontal (idSpanMap S) (isoMap (composeSpan-assoc T U V))

  -- Only the outer matches acquire reflexive paths through whiskering.
  pentagon : short ≡ long
  pentagon = spanMapPath short long (Functor≡
    (λ { ((((((s , t) , p) , u) , q) , v) , r) j →
      (s , (t , (u , v) , pad r j) , q) , pad p j })
    (λ _ → ΣPathPProp (P.unique _ _) (ΣPathP (refl ,
      ΣPathPProp (Q.unique _ _) (ΣPathP (refl ,
        ΣPathPProp (R.unique _ _) refl))))))
    (λ _ → rUnit (refl ∙ refl)) (λ _ → rUnit (refl ∙ refl))

open Triangle public using (triangle)
open Pentagon public using (pentagon)

private
  slide : ∀ {ℓ} {X : Type ℓ} {x y : X} (p : x ≡ y) → refl ∙ p ≡ p ∙ refl
  slide p = sym (lUnit p) ∙ rUnit p

module _ {A : Category ℓA ℓA'} {B : Category ℓB ℓB'}
         {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'} (f : SpanMap S T) where
  idL-natural :
    horizontal (idSpanMap (idSpan A)) f ⋆S isoMap (composeSpan-idL T) ≡
    isoMap (composeSpan-idL S) ⋆S f
  idL-natural = spanMapPath _ _ (Functor≡ (λ _ → refl) (λ _ → refl))
    (λ { ((a , x) , m) →
      let p = λ i → f .leg₁ i ⟅ x ⟆
      in sym (rUnit (sym (refl ∙ m ∙ sym p))) ∙
         cong sym (sym (lUnit (m ∙ sym p))) ∙ symDistr m (sym p) })
    (λ x → slide (λ i → f .leg₂ i ⟅ x .fst .snd ⟆))

  idR-natural :
    horizontal f (idSpanMap (idSpan B)) ⋆S isoMap (composeSpan-idR T) ≡
    isoMap (composeSpan-idR S) ⋆S f
  idR-natural = spanMapPath _ _ (Functor≡ (λ _ → refl) (λ _ → refl))
    (λ x → slide (λ i → f .leg₁ i ⟅ x .fst .fst ⟆))
    (λ { ((x , b) , m) →
      let p = λ i → f .leg₂ i ⟅ x ⟆
      in sym (rUnit (p ∙ m ∙ refl)) ∙ cong (p ∙_) (sym (rUnit m)) })

module _ {x x' y y' z z' : Level}
         {S : Span A B ℓS ℓS'} {T : Span B C ℓT ℓT'} {U : Span C D ℓU ℓU'}
         {X : Span A B x x'} {Y : Span B C y y'} {Z : Span C D z z'}
         (f : SpanMap S X) (g : SpanMap T Y) (h : SpanMap U Z) where
  assoc-natural :
    horizontal (horizontal f g) h ⋆S isoMap (composeSpan-assoc X Y Z) ≡
    isoMap (composeSpan-assoc S T U) ⋆S horizontal f (horizontal g h)
  assoc-natural = spanMapPath _ _ (Functor≡ (λ _ → refl) (λ _ → refl))
    (λ w → slide (λ i → f .leg₁ i ⟅ w .fst .fst .fst .fst ⟆))
    (λ w → slide (λ i → h .leg₂ i ⟅ w .fst .snd ⟆))
