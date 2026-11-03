module Cubical.Data.List.More where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Bool.Base
open import Cubical.Data.List.Base
open import Cubical.Data.Maybe.Base
open import Cubical.Data.Nat.Base

private
  variable
    ℓ ℓ' : Level
    A : Type ℓ
    B : Type ℓ'

lookupMaybe : ℕ → List A → Maybe A
lookupMaybe zero [] = nothing
lookupMaybe zero (x ∷ xs) = just x
lookupMaybe (suc n) [] = nothing
lookupMaybe (suc n) (x ∷ xs) = lookupMaybe n xs

any : (A → Bool) → List A → Bool
any p = foldr (λ x → p x or_) false

count : (A → Bool) → List A → ℕ
count p = foldr (λ x n → if p x then suc n else n) zero

-- `0 ∷ … ∷ n - 1 ∷ []`.
range : ℕ → List ℕ
range zero = []
range (suc n) = zero ∷ map suc (range n)

-- Membership and union up to an equality test.
memberBy : (A → A → Bool) → A → List A → Bool
memberBy eq x = any (eq x)

-- Keeps the order of the first list, then of the second.
unionBy : (A → A → Bool) → List A → List A → List A
unionBy eq xs [] = xs
unionBy eq xs (y ∷ ys) with memberBy eq y xs
... | true = unionBy eq xs ys
... | false = unionBy eq (xs ∷ʳ y) ys

traverseMaybe : (A → Maybe B) → List A → Maybe (List B)
traverseMaybe f [] = just []
traverseMaybe f (x ∷ xs) with f x | traverseMaybe f xs
... | just y | just ys = just (y ∷ ys)
... | _ | _ = nothing
