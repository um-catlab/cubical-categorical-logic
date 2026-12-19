{-
  Generic helpers for reflection.
-}
module Cubical.Reflection.More where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Unit using (⊤; tt)
import Agda.Builtin.Reflection as R
open R using (TC; returnTC)
open import Cubical.Reflection.Base using (_>>=_; _>>_)

private
  variable
    ℓ ℓ' : Level
    A B : Type ℓ

mapTC : (A → TC B) → List A → TC (List B)
mapTC f [] = returnTC []
mapTC f (a ∷ as) = f a >>= λ b → mapTC f as >>= λ bs → returnTC (b ∷ bs)

forTC : List A → (A → TC ⊤) → TC ⊤
forTC [] f = returnTC tt
forTC (a ∷ as) f = f a >> forTC as f

typeErrorStr : String → TC A
typeErrorStr s = R.typeError (R.strErr s ∷ [])
