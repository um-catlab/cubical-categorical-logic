{-# OPTIONS --lossy-unification #-}
module Gluing.Bench.CartesianClosedCategory.NbE where

-- Normalization by evaluation for the free CCC: open programs over
-- Church numerals normalize by refl to the expected β-short η-long
-- normal form. Contexts are product trees and variables are morphisms
-- of the free cartesian category.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat hiding (isEven; isOdd)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Cubical.Categories.Instances.Free.CartesianCategory.ProductQuiver
  using (_×_; ↑_; ⊤)
open import Gluing.CartesianClosedCategory.Renamings
open import Gluing.CartesianClosedCategory.NormalForms hiding (app)
open import Gluing.CartesianClosedCategory.NbE.Normalise
open import Gluing.CartesianClosedCategory.BoolNatCanonicity.UncurriedElim
open import Gluing.Bench.Reference
open import Gluing.Bench.CartesianClosedCategory.Church

Cx = Ctx ×⇒QUIVER
NF = Nf ×⇒QUIVER

private variable
  Γ : Cx
  Δ A B C : Ty

-- the context under the two λs of a Church numeral: f then x
ChurchContext : Cx → Cx
ChurchContext Γ = (Γ × (↑ (N ⇒ N))) × (↑ N)

vz' : Var ×⇒QUIVER (Γ × (↑ A)) A
vz' = vz ×⇒QUIVER

vs' : Var ×⇒QUIVER Γ A → Var ×⇒QUIVER (Γ × (↑ B)) A
vs' = vs ×⇒QUIVER

-- the normal forms x and f (… (f x)) in the body of a numeral
varX : NF (ChurchContext Γ) N
varX = ne (var vz')

applyVarF : ℕ → NF (ChurchContext Γ) N → NF (ChurchContext Γ) N
applyVarF zero t = t
applyVarF (suc m) t = ne (Ne.app (var (vs' vz')) (applyVarF m t))

-- the normal form of the Church numeral n
numeralNf : ℕ → NF Γ (Nat N)
numeralNf m = lam (lam (applyVarF m varX))

-- the η-expanded normal form λ y. f y
etaF : NF (ChurchContext Γ) (N ⇒ N)
etaF = lam (ne (Ne.app (var (vs' (vs' vz'))) (ne (var vz'))))

-- iterateVar x t is the neutral x (λ y. f y) t
iterateVar : Var ×⇒QUIVER Γ (Nat N) →
  NF (ChurchContext Γ) N → NF (ChurchContext Γ) N
iterateVar x t = ne (Ne.app (Ne.app (var (vs' (vs' x))) etaF) t)

-- normal form of v0 + k: λ f x. v0 (λ y. f y) (fᵏ x)
expectedPlus : ℕ → NF (⊤ × (↑ Nat N)) (Nat N)
expectedPlus k = lam (lam (iterateVar vz' (applyVarF k varX)))

-- normal form of k · v0: k nested applications of v0
expectedTimes : ℕ → NF (⊤ × (↑ Nat N)) (Nat N)
expectedTimes k = lam (lam (go k))
  where
  go : ℕ → NF (ChurchContext (⊤ × (↑ Nat N))) N
  go zero = varX
  go (suc m) = iterateVar vz' (go m)

-- normal form of if v0 then 2ᵏ else k²
expectedIf : ℕ → NF (⊤ × (↑ Bool' (Nat N))) (Nat N)
expectedIf k = lam (lam (ne
  (Ne.app (Ne.app (Ne.app (Ne.app (var (vs' (vs' vz')))
    (numeralNf (powℕ 2 k))) (numeralNf (k · k))) etaF) varX)))

-- normal form of the sum of v0 mapped over k, …, 1
expectedMapSum : ℕ → NF (⊤ × (↑ (Nat N ⇒ Nat N))) (Nat N)
expectedMapSum k = lam (lam (go k))
  where
  go : ℕ → NF (ChurchContext (⊤ × (↑ (Nat N ⇒ Nat N)))) N
  go zero = varX
  go (suc m) =
    ne (Ne.app (Ne.app (Ne.app (var (vs' (vs' vz'))) (numeralNf (suc m))) etaF)
      (go m))

-- the S, K, I combinators and B = S (K S) K, T = S (K (S I)) K
combI : E Δ (A ⇒ A)
combI = λ- v0

combK : E Δ (A ⇒ (B ⇒ A))
combK = λ- (λ- v1)

combS : E Δ ((A ⇒ (B ⇒ C)) ⇒ ((A ⇒ B) ⇒ (A ⇒ C)))
combS = λ- (λ- (λ- (app (app v2 v0) (app v1 v0))))

combB : E Δ ((B ⇒ C) ⇒ ((A ⇒ B) ⇒ (A ⇒ C)))
combB = app2 combS (app combK combS) combK

combT : E Δ (A ⇒ ((A ⇒ B) ⇒ B))
combT = app2 combS (app combK (app combS combI)) combK

-- numerals built from combinators only: 0 = K I and suc = S B
skiNumeral : ℕ → E Δ (Nat A)
skiNumeral zero = app combK combI
skiNumeral (suc k) = app (app combS combB) (skiNumeral k)

-- the programs normalized on numerals; B multiplies and T exponentiates
normalPower normalSkiPower normalSkiTimes : ℕ → ℕ → NF ⊤ (Nat N)
normalPower a b =
  normalise ×⇒QUIVER ⊤ (app2 power (churchNumeral a) (churchNumeral b))
normalSkiPower a b =
  normalise ×⇒QUIVER ⊤ (app2 combT (skiNumeral a) (skiNumeral b))
normalSkiTimes a b =
  normalise ×⇒QUIVER ⊤ (app2 combB (skiNumeral a) (skiNumeral b))

normalFibonacci : ℕ → NF ⊤ (Nat N)
normalFibonacci k = normalise ×⇒QUIVER ⊤ (app fibonacci (churchNumeral k))

-- v0 + k and k · v0 for a numeral variable v0
normalPlusVar normalTimesVar : ℕ → NF (⊤ × (↑ Nat N)) (Nat N)
normalPlusVar k =
  normalise ×⇒QUIVER (⊤ × (↑ Nat N)) (app2 plus v0 (churchNumeral k))
normalTimesVar k =
  normalise ×⇒QUIVER (⊤ × (↑ Nat N)) (app2 times (churchNumeral k) v0)

-- if v0 then 2ᵏ else k² for a boolean variable v0
normalIf : ℕ → NF (⊤ × (↑ Bool' (Nat N))) (Nat N)
normalIf k = normalise ×⇒QUIVER (⊤ × (↑ Bool' (Nat N)))
  (app2 (app ifThenElse v0) (app2 power 2 (churchNumeral k))
    (app2 times (churchNumeral k) (churchNumeral k)))

-- the sum of a function variable v0 mapped over k, …, 1
normalMapSum : ℕ → NF (⊤ × (↑ (Nat N ⇒ Nat N))) (Nat N)
normalMapSum k = normalise ×⇒QUIVER (⊤ × (↑ (Nat N ⇒ Nat N)))
  (app sumList (app2 mapList v0 (app upTo (churchNumeral k))))

tests : List Test
tests =
  -- closed programs normalize to numerals
    test! (normalPower 2 5 ≡ numeralNf (powℕ 2 5))
  ∷ test! (normalFibonacci 6 ≡ numeralNf (fibℕ 6))
  -- open programs normalize to stuck applications of v0
  ∷ test! (normalPlusVar 64 ≡ expectedPlus 64)
  ∷ test! (normalTimesVar 32 ≡ expectedTimes 32)
  ∷ test! (normalIf 5 ≡ expectedIf 5)
  ∷ test! (normalMapSum 5 ≡ expectedMapSum 5)
  -- combinator programs normalize to numerals
  ∷ test! (normalSkiPower 2 2 ≡ numeralNf (powℕ 2 2))
  ∷ test! (normalSkiTimes 3 3 ≡ numeralNf (3 · 3))
  ∷ []
