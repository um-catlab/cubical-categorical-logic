module Gluing.Bench.Reference where

-- Reference implementations on ℕ and Bool that the benchmark results
-- are compared against, and the Test record.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat hiding (isEven; isOdd)
open import Cubical.Data.Bool
open import Cubical.Data.List
open import Cubical.Reflection.Base
import Agda.Builtin.Reflection as R
open import Agda.Builtin.Nat using (div-helper ; mod-helper)

fibℕ : ℕ → ℕ
fibℕ zero = 0
fibℕ (suc zero) = 1
fibℕ (suc (suc n)) = fibℕ n + fibℕ (suc n)

factℕ : ℕ → ℕ
factℕ zero = 1
factℕ (suc n) = suc n · factℕ n

powℕ : ℕ → ℕ → ℕ
powℕ b zero = 1
powℕ b (suc e) = b · powℕ b e

polyℕ : ℕ → ℕ
polyℕ n = n · n + powℕ 2 n

evenℕ : ℕ → Bool
evenℕ zero = true
evenℕ (suc n) = not (evenℕ n)

mod3ℕ : ℕ → ℕ
mod3ℕ zero = 0
mod3ℕ (suc n) with mod3ℕ n
... | 2 = 0
... | k = suc k

div6ℕ : ℕ → Bool
div6ℕ n with evenℕ n | mod3ℕ n
... | true | 0 = true
... | _ | _ = false

sumSquaresℕ : ℕ → ℕ
sumSquaresℕ zero = 0
sumSquaresℕ (suc n) = suc n · suc n + sumSquaresℕ n

-- halving and parity via the builtins, fast on large literals
half : ℕ → ℕ
half k = div-helper 0 1 k 1

odd : ℕ → Bool
odd k = mod-helper 0 1 k 1 ≡ᵇ 1

-- a bit as 0 or 1
bitℕ : Bool → ℕ
bitℕ true = 1
bitℕ false = 0

-- parity of a list of bits, starting from s
xorAll : Bool → List Bool → Bool
xorAll s [] = s
xorAll s (b ∷ bs) = xorAll (s ⊕ b) bs

-- the k-th bit of a fixed pseudo-random bit sequence
pseudoRandomBit : ℕ → Bool
pseudoRandomBit k = odd (half (k · 7 + 3))

-- bitsOf n k is the n pseudo-random bits from index k on
bitsOf : ℕ → ℕ → List Bool
bitsOf zero k = []
bitsOf (suc n) k = pseudoRandomBit k ∷ bitsOf n (suc k)

pseudoRandomBits : ℕ → List Bool
pseudoRandomBits n = bitsOf n 0

-- lowBits n k is k modulo 2ⁿ
lowBits : ℕ → ℕ → ℕ
lowBits n k = mod-helper 0 (predℕ (powℕ 2 n)) k (predℕ (powℕ 2 n))

-- a test states lhs ≡ rhs and proves it by refl
record Test : Type₁ where
  constructor test
  field
    {X} : Type
    lhs rhs : X
    lhs≡rhs : lhs ≡ rhs

-- test! (lhs ≡ rhs) proves the equation by refl as its own definition
macro
  test! : R.Term → R.Term → R.TC Unit
  test! eq hole =
    makeAuxiliaryDef "test" eq (R.def (quote refl) [])
    >>= λ p → R.unify hole
      (R.con (quote test) (R.unknown v∷ R.unknown v∷ p v∷ []))
