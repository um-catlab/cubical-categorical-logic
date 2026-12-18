{-
  Composition of spans acts on maps by pasting the two middle leg paths
  onto the matching path. Interchange is reassociation of this pasting.
-}
module Cubical.Categories.Span.Horizontal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Path
open import Cubical.Categories.Limits.Pullback.Path
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Map
open import Cubical.WildCat.Functor
import Cubical.WildCat.Product as W

private
  variable
    ℓA ℓA' ℓB ℓB' ℓC ℓC' ℓS ℓS' ℓT ℓT' ℓU ℓU' ℓV ℓV' ℓX ℓX' ℓY ℓY' : Level
    A : Category ℓA ℓA'
    B : Category ℓB ℓB'
    C : Category ℓC ℓC'

open Span
open Functor
open SpanMap

horizontal : {S : Span A B ℓS ℓS'} {U : Span A B ℓU ℓU'}
             {T : Span B C ℓT ℓT'} {V : Span B C ℓV ℓV'} →
  SpanMap S U → SpanMap T V → SpanMap (composeSpan S T) (composeSpan U V)
horizontal {S = S} {U} {T} {V} f g = spanMap
  (Q.Universal.pair P.apex (f .map ∘F P.π₁ , g .map ∘F P.π₂ ,
    Functor≡ (λ x i → f .leg₂ i ⟅ x .fst .fst ⟆)
             (λ h i → f .leg₂ i .F-hom (h .fst .fst)) ∙F
    (P.commutes ∙F Functor≡ (λ x i → g .leg₁ (~ i) ⟅ x .fst .snd ⟆)
                            (λ h i → g .leg₁ (~ i) .F-hom (h .fst .snd)))))
  (Functor≡ (λ x i → f .leg₁ i ⟅ x .fst .fst ⟆)
            (λ h i → f .leg₁ i .F-hom (h .fst .fst)))
  (Functor≡ (λ x i → g .leg₂ i ⟅ x .fst .snd ⟆)
            (λ h i → g .leg₂ i .F-hom (h .fst .snd)))
  where
  module P = PathPullback (S .right) (T .left)
  module Q = PathPullback (U .right) (V .left)

private
  paste : ∀ {ℓ} {X : Type ℓ} {a b c d e f : X}
    (p : a ≡ b) (q : b ≡ c) (m : c ≡ d) (r : e ≡ d) (s : f ≡ e) →
    (p ∙ q) ∙ m ∙ sym (s ∙ r) ≡ p ∙ (q ∙ m ∙ sym r) ∙ sym s
  paste p q m r s =
    sym (assoc p q _) ∙ cong (p ∙_)
      (cong (q ∙_) (cong (m ∙_) (symDistr s r) ∙ assoc m _ _) ∙
       assoc q _ (sym s))

horizontal-id : (S : Span A B ℓS ℓS') (T : Span B C ℓT ℓT') →
  horizontal (idSpanMap S) (idSpanMap T) ≡ idSpanMap (composeSpan S T)
horizontal-id S T = spanMapPath _ _
  (Functor≡ (λ { ((x , y) , p) i → (x , y) ,
      (sym (lUnit (p ∙ refl)) ∙ sym (rUnit p)) i })
    (λ _ → ΣPathPProp (P.unique _ _) refl))
  (λ _ → refl) (λ _ → refl)
  where module P = PathPullback (S .right) (T .left)

interchange : {S : Span A B ℓS ℓS'} {U : Span A B ℓU ℓU'}
              {X : Span A B ℓX ℓX'} {T : Span B C ℓT ℓT'}
              {V : Span B C ℓV ℓV'} {Y : Span B C ℓY ℓY'}
              (f : SpanMap S U) (g : SpanMap T V)
              (h : SpanMap U X) (k : SpanMap V Y) →
  horizontal (f ⋆S h) (g ⋆S k) ≡ horizontal f g ⋆S horizontal h k
interchange {X = X} {Y = Y} f g h k = spanMapPath _ _
  (Functor≡ (λ { ((x , y) , m) i →
    (h .map ⟅ f .map ⟅ x ⟆ ⟆ , k .map ⟅ g .map ⟅ y ⟆ ⟆) ,
    paste (λ j → h .leg₂ j ⟅ f .map ⟅ x ⟆ ⟆) (λ j → f .leg₂ j ⟅ x ⟆) m
          (λ j → g .leg₁ j ⟅ y ⟆) (λ j → k .leg₁ j ⟅ g .map ⟅ y ⟆ ⟆) i })
    (λ _ → ΣPathPProp (P.unique _ _) refl))
  (λ _ → refl) (λ _ → refl)
  where module P = PathPullback (X .right) (Y .left)

composeSpanFunctor : (A : Category ℓA ℓA') (B : Category ℓB ℓB')
                     (C : Category ℓC ℓC') (s s' t t' : Level) →
  WildFunctor (SpanCat A B s s' W.× SpanCat B C t t')
              (SpanCat A C (ℓ-max (ℓ-max s t) ℓB) (ℓ-max (ℓ-max s' t') ℓB'))
composeSpanFunctor A B C s s' t t' .WildFunctor.F-ob (S , T) = composeSpan S T
composeSpanFunctor A B C s s' t t' .WildFunctor.F-hom (f , g) = horizontal f g
composeSpanFunctor A B C s s' t t' .WildFunctor.F-id = horizontal-id _ _
composeSpanFunctor A B C s s' t t' .WildFunctor.F-seq (f , g) (h , k) =
  interchange f g h k
