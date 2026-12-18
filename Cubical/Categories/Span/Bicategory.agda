{-
  Categories, spans of functors and maps of spans. All categories here,
  including the apexes, have the same pair of levels so that identities
  and path pullbacks stay in the chosen hom-categories.
-}
module Cubical.Categories.Span.Bicategory where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Properties
open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Inverse
open import Cubical.Categories.Span.Horizontal
import Cubical.Categories.Span.Coherence as Laws
open import Cubical.WildCat.Bicategory
open import Cubical.WildCat.Bicategory.Homotopy
open import Cubical.WildCat.Functor
import Cubical.WildCat.Base as W

open WildBicategory
open WildNatIso
open WildNatTrans
open W.wildIsIso

private
  invertible : ∀ {ℓ ℓ'} {A B : Category ℓ ℓ'} {S T : Span A B ℓ ℓ'}
    (e : SpanIso S T) → W.wildIsIso {C = SpanCat A B ℓ ℓ'} (isoMap e)
  invertible e .inv' = Inverse.inverse e
  invertible e .sect = Inverse.sec e
  invertible e .retr = Inverse.ret e

Spans : (ℓ ℓ' : Level) → WildBicategory _ _ _
Spans ℓ ℓ' .Obj = Category ℓ ℓ'
Spans ℓ ℓ' .hom A B = SpanCat A B ℓ ℓ'
Spans ℓ ℓ' .unit = idSpan
Spans ℓ ℓ' .comp₁ A B C = composeSpanFunctor A B C ℓ ℓ' ℓ ℓ'
Spans ℓ ℓ' .unitorL A B .trans .N-ob S = isoMap (composeSpan-idL S)
Spans ℓ ℓ' .unitorL A B .trans .N-hom = Laws.idL-natural
Spans ℓ ℓ' .unitorL A B .isIs S = invertible (composeSpan-idL S)
Spans ℓ ℓ' .unitorR A B .trans .N-ob S = isoMap (composeSpan-idR S)
Spans ℓ ℓ' .unitorR A B .trans .N-hom = Laws.idR-natural
Spans ℓ ℓ' .unitorR A B .isIs S = invertible (composeSpan-idR S)
Spans ℓ ℓ' .associator A B C D .trans .N-ob (S , T , U) =
  isoMap (composeSpan-assoc S T U)
Spans ℓ ℓ' .associator A B C D .trans .N-hom (f , g , h) =
  Laws.assoc-natural f g h
Spans ℓ ℓ' .associator A B C D .isIs (S , T , U) =
  invertible (composeSpan-assoc S T U)
Spans ℓ ℓ' .triangle A B C = Laws.triangle
Spans ℓ ℓ' .pentagon A B C D E = Laws.pentagon

-- Ordinary morphisms are spans modulo invertible maps of spans.
SpanCategory : (ℓ ℓ' : Level) → Category _ _
SpanCategory ℓ ℓ' = homotopyCategory (Spans ℓ ℓ')
