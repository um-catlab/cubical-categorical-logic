module Cubical.Reflection.HITDecl where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using
  (List; []; _∷_; _++_; map; length; foldr)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma.Base using (Σ; _,_; _×_)
open import Agda.Builtin.String using (String)
import Agda.Builtin.Reflection as R
open R using (Term; Name; Arg; arg; TC; abs; returnTC; quantity-ω)
open import Cubical.Reflection.Base using (_>>=_; v; varg; harg)
open import Cubical.Reflection.More using (typeErrorStr)

Tele = List (Σ String λ _ → Arg Term)

-- the Π-prefix of a type, and the rest
splitPi : ℕ → Term → Tele × Term
splitPi zero t = [] , t
splitPi (suc n) (R.pi a (abs x b)) =
  let (Δ , t) = splitPi n b in (x , a) ∷ Δ , t
splitPi (suc n) t = [] , t

piTel : Term → Tele
piTel (R.pi a (abs x b)) = (x , a) ∷ piTel b
piTel _ = []

closeTel : Tele → Term → Term
closeTel Δ t = foldr (λ (x , a) t → R.pi a (abs x t)) t Δ

-- the parameters as arguments, under d later binders, with their
-- visibilities
parArgs : Tele → ℕ → List (Arg Term)
parArgs Δ d = go Δ (length Δ)
  where
  go : Tele → ℕ → List (Arg Term)
  go ((_ , arg i _) ∷ Δ) (suc r) = arg i (v (d + r)) ∷ go Δ r
  go _ _ = []

parPats : Tele → List (Arg R.Pattern)
parPats Δ = go Δ (length Δ)
  where
  go : Tele → ℕ → List (Arg R.Pattern)
  go ((_ , arg i _) ∷ Δ) (suc r) = arg i (R.var r) ∷ go Δ r
  go _ _ = []

-- terms, rewritten bottom-up: variables at depth k through onVar, and
-- applications of defined names through onDef
module Rewrite
  (onVar : ℕ → ℕ → List (Arg Term) → Term)
  (onDef : ℕ → Name → List (Arg Term) → Term) where
  go : ℕ → Term → Term
  goArgs : ℕ → List (Arg Term) → List (Arg Term)
  goSort : ℕ → R.Sort → R.Sort

  go k (R.var i as) = onVar k i (goArgs k as)
  go k (R.con c as) = R.con c (goArgs k as)
  go k (R.def f as) = onDef k f (goArgs k as)
  go k (R.lam vis (abs x t)) = R.lam vis (abs x (go (suc k) t))
  go k (R.pat-lam cs as) = R.pat-lam cs (goArgs k as)
  go k (R.pi (arg i a) (abs x b)) =
    R.pi (arg i (go k a)) (abs x (go (suc k) b))
  go k (R.agda-sort s) = R.agda-sort (goSort k s)
  go k (R.lit l) = R.lit l
  go k (R.meta m as) = R.meta m (goArgs k as)
  go k R.unknown = R.unknown

  goArgs k [] = []
  goArgs k (arg i t ∷ as) = arg i (go k t) ∷ goArgs k as

  goSort k (R.set t) = R.set (go k t)
  goSort k (R.lit n) = R.lit n
  goSort k (R.prop t) = R.prop (go k t)
  goSort k (R.propLit n) = R.propLit n
  goSort k (R.inf n) = R.inf n
  goSort k R.unknown = R.unknown

appArgs : Term → List (Arg Term) → Term
appArgs (R.def f as) bs = R.def f (as ++ bs)
appArgs (R.con c as) bs = R.con c (as ++ bs)
appArgs (R.var i as) bs = R.var i (as ++ bs)
appArgs t _ = t

-- the truncation constructor's type for sort X of type idx → Type
truncTy : Name → Tele → Term → Term
truncTy X Δ sortTy = closeTel (map hide idx)
  (R.def (quote isSet) (varg (R.def X (parArgs Δ n ++ idxArgs n)) ∷ []))
  where
  idx = piTel sortTy
  n = length idx
  hide : Σ String (λ _ → Arg Term) → Σ String (λ _ → Arg Term)
  hide (x , arg _ t) = x , harg {q = quantity-ω} t
  idxArgs : ℕ → List (Arg Term)
  idxArgs zero = []
  idxArgs (suc m) = varg (v m) ∷ idxArgs m

zipL : ∀ {A B : Type} → List A → List B → List (A × B)
zipL (a ∷ as) (b ∷ bs) = (a , b) ∷ zipL as bs
zipL _ _ = []

target : Term → Term
target (R.pi _ (abs _ b)) = target b
target t = t

hω : ∀ {ℓ} {A : Type ℓ} → A → Arg A
hω = harg {q = quantity-ω}

ctorsOf : Name → TC (List Name)
ctorsOf X = R.getDefinition X >>= λ where
  (R.data-type _ cs) → returnTC cs
  _ → typeErrorStr "not a data type"
