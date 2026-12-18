{-
  A span map retains paths for both leg triangles. At fixed apex levels
  these form a wild category. No sethood assumption on objects is needed.
-}
module Cubical.Categories.Span.Map where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Path
open import Cubical.Categories.Functor.Properties
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Properties
import Cubical.WildCat.Base as W

private
  variable
    ℓA ℓA' ℓB ℓB' : Level
    ℓS ℓS' ℓT ℓT' ℓU ℓU' ℓV ℓV' : Level
    A : Category ℓA ℓA'
    B : Category ℓB ℓB'

open Span
open Functor

record SpanMap {A : Category ℓA ℓA'} {B : Category ℓB ℓB'}
               (S : Span A B ℓS ℓS') (T : Span A B ℓT ℓT') :
  Type (ℓ-max (ℓ-max (ℓ-max ℓA ℓA') (ℓ-max ℓB ℓB'))
              (ℓ-max (ℓ-max ℓS ℓS') (ℓ-max ℓT ℓT'))) where
  constructor spanMap
  field
    map : Functor (S .apex) (T .apex)
    leg₁ : T .left ∘F map ≡ S .left
    leg₂ : T .right ∘F map ≡ S .right

open SpanMap

isoMap : {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'} →
  SpanIso S T → SpanMap S T
isoMap (spanIso F _ _ _ p q) = spanMap F p q

infixr 15 _⋆S_
_⋆S_ : {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'}
       {U : Span A B ℓU ℓU'} → SpanMap S T → SpanMap T U → SpanMap S U
f ⋆S g = spanMap (g .map ∘F f .map)
  (Functor≡ (λ x i → g .leg₁ i .F-ob (f .map ⟅ x ⟆))
            (λ h i → g .leg₁ i .F-hom (f .map .F-hom h)) ∙F f .leg₁)
  (Functor≡ (λ x i → g .leg₂ i .F-ob (f .map ⟅ x ⟆))
            (λ h i → g .leg₂ i .F-hom (f .map .F-hom h)) ∙F f .leg₂)

module _ {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'} where
  -- Once the apex functors agree, only the squares on objects remain.
  spanMapPath : (f g : SpanMap S T) (p : f .map ≡ g .map) →
    (∀ x → Square (λ i → f .leg₁ i ⟅ x ⟆) (λ i → g .leg₁ i ⟅ x ⟆)
                  (λ i → T .left ⟅ p i ⟅ x ⟆ ⟆) refl) →
    (∀ x → Square (λ i → f .leg₂ i ⟅ x ⟆) (λ i → g .leg₂ i ⟅ x ⟆)
                  (λ i → T .right ⟅ p i ⟅ x ⟆ ⟆) refl) →
    f ≡ g
  spanMapPath f g p l r i .map = p i
  spanMapPath f g p l r i .leg₁ = FunctorSquare (f .leg₁) (g .leg₁)
    (λ j → T .left ∘F p j) refl (λ j k x → l x j k) i
  spanMapPath f g p l r i .leg₂ = FunctorSquare (f .leg₂) (g .leg₂)
    (λ j → T .right ∘F p j) refl (λ j k x → r x j k) i

  converseMap : SpanMap S T → SpanMap (converseSpan S) (converseSpan T)
  converseMap f = spanMap (f .map) (f .leg₂) (f .leg₁)

idSpanMap : (S : Span A B ℓS ℓS') → SpanMap S S
idSpanMap S = spanMap 𝟙⟨ S .apex ⟩
  (F-lUnit {F = S .left}) (F-lUnit {F = S .right})

module _ {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'}
         {U : Span A B ℓU ℓU'} {V : Span A B ℓV ℓV'} where
  ⋆S-assoc : (f : SpanMap S T) (g : SpanMap T U) (h : SpanMap U V) →
    (f ⋆S g) ⋆S h ≡ f ⋆S (g ⋆S h)
  ⋆S-assoc f g h = spanMapPath _ _
    (F-assoc {F = f .map} {G = g .map} {H = h .map})
    (λ x → assoc (λ i → h .leg₁ i ⟅ g .map ⟅ f .map ⟅ x ⟆ ⟆ ⟆)
                 (λ i → g .leg₁ i ⟅ f .map ⟅ x ⟆ ⟆) (λ i → f .leg₁ i ⟅ x ⟆))
    (λ x → assoc (λ i → h .leg₂ i ⟅ g .map ⟅ f .map ⟅ x ⟆ ⟆ ⟆)
                 (λ i → g .leg₂ i ⟅ f .map ⟅ x ⟆ ⟆) (λ i → f .leg₂ i ⟅ x ⟆))

module _ {S : Span A B ℓS ℓS'} {T : Span A B ℓT ℓT'} (f : SpanMap S T) where
  ⋆S-idL : idSpanMap S ⋆S f ≡ f
  ⋆S-idL = spanMapPath _ _ (F-lUnit {F = f .map})
    (λ x → sym (rUnit (λ i → f .leg₁ i ⟅ x ⟆)))
    (λ x → sym (rUnit (λ i → f .leg₂ i ⟅ x ⟆)))

  ⋆S-idR : f ⋆S idSpanMap T ≡ f
  ⋆S-idR = spanMapPath _ _ (F-rUnit {F = f .map})
    (λ x → sym (lUnit (λ i → f .leg₁ i ⟅ x ⟆)))
    (λ x → sym (lUnit (λ i → f .leg₂ i ⟅ x ⟆)))

SpanCat : (A : Category ℓA ℓA') (B : Category ℓB ℓB') →
          (ℓ ℓ' : Level) → W.WildCat _ _
SpanCat A B ℓ ℓ' .W.WildCat.ob = Span A B ℓ ℓ'
SpanCat A B ℓ ℓ' .W.WildCat.Hom[_,_] = SpanMap
SpanCat A B ℓ ℓ' .W.WildCat.id = idSpanMap _
SpanCat A B ℓ ℓ' .W.WildCat._⋆_ = _⋆S_
SpanCat A B ℓ ℓ' .W.WildCat.⋆IdL = ⋆S-idL
SpanCat A B ℓ ℓ' .W.WildCat.⋆IdR = ⋆S-idR
SpanCat A B ℓ ℓ' .W.WildCat.⋆Assoc = ⋆S-assoc
