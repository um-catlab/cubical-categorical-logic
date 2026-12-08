{-# OPTIONS --lossy-unification #-}
module Gluing.Bench.CartesianClosedCategory.BoolNatCanonicityDependentSet where

-- The BoolNatCanonicity benchmark, with canonicity glued along
-- dependent sets with a chosen reindexing instead of Codomain SET.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat hiding (isEven; isOdd; factorial)
open import Cubical.Data.Bool hiding (_⊕_)
open import Cubical.Data.List
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.CartesianClosed.Base
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Base
open import Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Properties
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.UncurriedElim
  as FreeCCC
open import Gluing.Canonicity
open import Gluing.CartesianClosedCategory.BoolNatCanonicity.UncurriedElim
  hiding (S ; can ; canonicity-bool ; canonicity-nat ; evalNat-＂_＂)
open import Gluing.Bench.Reference
open import Gluing.Bench.CartesianClosedCategory.Church

open Section

private
  FREECCC = FreeCartesianClosedCategory ×⇒QUIVER
  module FREECCC = CartesianClosedCategory FREECCC

  constOnTop : ∀ {o} (e : FREECCC.Hom[ ⊤ , ⊤ ]) (g : FREECCC.Hom[ ⊤ , o ])
    → e ⋆ₑ g ≡ g
  constOnTop e g =
    cong₂ _⋆ₑ_ (⊤→⊤IsId FREECCC.term e) refl ∙ FREECCC.⋆IdL _

Can : ∀ o → CRSetᴰ ℓ-zero (FREECCC.Hom[ ⊤ , ↑ o ] , FREECCC.isSetHom)
Can o .fst e .fst = fiber (quoteCanonicalForm {o}) e
Can o .fst e .snd =
  isSetΣ (CanonicalForm o .snd) (λ _ → isProp→isSet (FREECCC.isSetHom _ _))
Can o .snd = mkReindOver
  (λ e (c , p) → c , p ∙ e)
  (λ (c , p) → ΣPathP (refl , sym (rUnit p)))

S : Section (FREECCC.C [ ⊤ ,-])
  (CartesianClosedCategoryⱽ.Cᴰ (CRSETᴰCCCⱽ {ℓ-zero}))
S = FreeCCC.elimLocal ×⇒QUIVER
  (CorepCartesian FREECCC.CC ⊤)
  CRSETᴰCCCⱽ (interpᴰ
  Can
  λ { tr → λ z _ → true , sym (constOnTop z [t])
    ; fl → λ z _ → false , sym (constOnTop z [f])
    ; ze → λ z _ → 0 , sym (constOnTop z [ze])
    ; su → λ z (n , p) → suc n , cong (_⋆ₑ [su]) p
    })

can : ∀ {o} (e : FREECCC.Hom[ ⊤ , ↑ o ]) → fiber quoteCanonicalForm e
can {o} e = reindCR (Can o) (FREECCC.⋆IdL e) (S .F-homᴰ e FREECCC.id tt*)

evalNat-＂_＂ : ∀ n → can ＂ n ＂ .fst ≡ n
evalNat-＂_＂ zero = refl
evalNat-＂_＂ (suc n) = cong suc (evalNat-＂_＂ n)

canonicity-bool : Iso [bool] Bool
canonicity-bool .Iso.fun e = can e .fst
canonicity-bool .Iso.inv = quoteCanonicalForm
canonicity-bool .Iso.sec false = refl
canonicity-bool .Iso.sec true = refl
canonicity-bool .Iso.ret e = can e .snd

canonicity-nat : Iso [nat] ℕ
canonicity-nat .Iso.fun e = can e .fst
canonicity-nat .Iso.inv = quoteCanonicalForm
canonicity-nat .Iso.sec = evalNat-＂_＂
canonicity-nat .Iso.ret e = can e .snd

toℕ : E ⊤ (Nat N) → ℕ
toℕ t = can (app decodeNat t) .fst

toBool : E ⊤ (Bool' 𝔹) → Bool
toBool t = Iso.fun canonicity-bool (app decodeBool t)

runPower : ℕ → ℕ → ℕ
runPower a b = toℕ (app2 power (churchNumeral a) (churchNumeral b))

runPolynomial : ℕ → ℕ
runPolynomial k = toℕ (app2 plus
  (app2 times (churchNumeral k) (churchNumeral k))
  (app2 power 2 (churchNumeral k)))

runPredecessor runFibonacci runFactorial runHalve runSumOfSquares : ℕ → ℕ
runPredecessor k = toℕ (app predecessor (churchNumeral k))
runFibonacci k = toℕ (app fibonacci (churchNumeral k))
runFactorial k = toℕ (app factorial (churchNumeral k))
runHalve k = toℕ (app halve (churchNumeral k))
runSumOfSquares k = toℕ (app sumOfSquares (churchNumeral k))

runIsEven runDivisibleBy6 : ℕ → Bool
runIsEven k = toBool (app isEven (churchNumeral k))
runDivisibleBy6 k =
  toBool (app2 divisibleBy6 (churchNumeral k) (churchNumeral k))

tests : List Test
tests =
  -- arithmetic
    test! (runPower 2 12 ≡ powℕ 2 12)
  ∷ test! (runPolynomial 10 ≡ polyℕ 10)
  -- iteration over pairs
  ∷ test! (runPredecessor 500 ≡ predℕ 500)
  ∷ test! (runFibonacci 15 ≡ fibℕ 15)
  ∷ test! (runFactorial 6 ≡ factℕ 6)
  -- booleans
  ∷ test! (runIsEven 5000 ≡ evenℕ 5000)
  ∷ test! (runDivisibleBy6 3000 ≡ div6ℕ 3000)
  -- mixed state and lists
  ∷ test! (runHalve 100 ≡ halfℕ 100)
  ∷ test! (runSumOfSquares 20 ≡ sumSquaresℕ 20)
  ∷ []
