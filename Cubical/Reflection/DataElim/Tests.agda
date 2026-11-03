{-

Tests for `Cubical.Reflection.DataElim`.

Each derived eliminator and recursor is ascribed its expected type, which
pins down the order of the methods, the binders each method takes and the
placement of the inductive hypotheses; and each is then used, to define a
function or prove a statement, so that the computation rules are checked
too.

-}
module Cubical.Reflection.DataElim.Tests where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Cubical.Data.Empty as Empty
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Reflection.DataElim

private
  variable
    ℓ ℓ' : Level

--------------------------------------------------------------------------------
-- Non-indexed types
--------------------------------------------------------------------------------

private
  -- Ordinary arguments interleaved with direct and function-valued
  -- recursive ones; a hypothesis follows each recursive argument.
  data Tree : Type where
    leaf : Bool → Tree
    fork : (choice : Bool) → Tree → (Bool → Tree) → Tree

  unquoteDecl elimTree = declareDataElim elimTree (quote Tree)
  unquoteDecl recTree = declareDataRec recTree (quote Tree)

  _ : ∀ {ℓ} (P : Tree → Type ℓ)
    → ((b : Bool) → P (leaf b))
    → ((choice : Bool) (t : Tree) → P t
        → (f : Bool → Tree) → ((b : Bool) → P (f b))
        → P (fork choice t f))
    → (t : Tree) → P t
  _ = elimTree

  _ : ∀ {ℓ} (X : Type ℓ)
    → (Bool → X)
    → ((choice : Bool) → Tree → X → (Bool → Tree) → (Bool → X) → X)
    → Tree → X
  _ = recTree

  size : Tree → ℕ
  size = recTree ℕ (λ _ → 1) (λ _ _ n _ g → suc (n + g true + g false))

  _ : size (fork true (leaf false) leaf) ≡ 4
  _ = refl

  -- Two nullary constructors, and no constructors.
  data Bit : Type where
    off on : Bit

  unquoteDecl elimBit = declareDataElim elimBit (quote Bit)

  _ : ∀ {ℓ} (P : Bit → Type ℓ) → P off → P on → (b : Bit) → P b
  _ = elimBit

  _ : elimBit (λ _ → ℕ) 0 1 on ≡ 1
  _ = refl

  data Zero : Type where

  unquoteDecl elimZero = declareDataElim elimZero (quote Zero)

  _ : ∀ {ℓ} (P : Zero → Type ℓ) → (z : Zero) → P z
  _ = elimZero

  -- A parameter at a level, a hidden field, and dependent arguments.
  Fin' : ℕ → Type
  Fin' n = Σ[ m ∈ ℕ ] m < n

  data Rose (A : Type ℓ) : Type ℓ where
    node : {n : ℕ} (a : A) → (Fin' n → Rose A) → Rose A

  unquoteDecl elimRose = declareDataElim elimRose (quote Rose)

  _ : ∀ {ℓ} {A : Type ℓ} {ℓ'} (P : Rose A → Type ℓ')
    → ({n : ℕ} (a : A) (f : Fin' n → Rose A)
        → ((i : Fin' n) → P (f i)) → P (node a f))
    → (r : Rose A) → P r
  _ = elimRose

--------------------------------------------------------------------------------
-- Indexed families
--------------------------------------------------------------------------------

private
  infixr 5 _∷_

  data Vec (A : Type) : ℕ → Type where
    [] : Vec A zero
    _∷_ : {n : ℕ} → A → Vec A n → Vec A (suc n)

  unquoteDecl elimVec = declareDataElim elimVec (quote Vec)
  unquoteDecl recVec = declareDataRec recVec (quote Vec)

  -- The motive's indices are hidden, as are the index binders before the
  -- element; a constructor's own hidden argument stays hidden in its method.
  _ : ∀ {A : Type} {ℓ} (P : ∀ {n} → Vec A n → Type ℓ)
    → P []
    → ({n : ℕ} (a : A) (xs : Vec A n) → P xs → P (a ∷ xs))
    → ∀ {n} (xs : Vec A n) → P xs
  _ = elimVec

  _ : ∀ {A : Type} {ℓ} (X : ∀ {n} → Type ℓ)
    → X
    → ({n : ℕ} → A → Vec A n → X → X)
    → ∀ {n} → Vec A n → X
  _ = recVec

  length : ∀ {A n} → Vec A n → ℕ
  length = recVec ℕ 0 (λ _ _ l → suc l)

  _ : length (true ∷ false ∷ []) ≡ 2
  _ = refl

  length≡index : ∀ {A n} (xs : Vec A n) → length xs ≡ n
  length≡index =
    elimVec (λ {n} xs → length xs ≡ n) refl (λ _ _ p → cong suc p)

  -- Two indices of the same type and a constructor that transposes them.
  data Grid : ℕ → ℕ → Type where
    origin : Grid zero zero
    right : (m n : ℕ) → Grid m n → Grid (suc m) n
    swap : (m n : ℕ) → Grid m n → Grid n m

  unquoteDecl elimGrid = declareDataElim elimGrid (quote Grid)

  _ : ∀ {ℓ} (P : ∀ {m n} → Grid m n → Type ℓ)
    → P origin
    → ((m n : ℕ) (g : Grid m n) → P g → P (right m n g))
    → ((m n : ℕ) (g : Grid m n) → P g → P (swap m n g))
    → ∀ {m n} (g : Grid m n) → P g
  _ = elimGrid

  steps : ∀ {m n} → Grid m n → ℕ
  steps = elimGrid (λ _ → ℕ) 0 (λ _ _ _ k → suc k) (λ _ _ _ k → k)

  _ : steps (swap 1 0 (right 0 0 origin)) ≡ 1
  _ = refl

  -- Indices drawn from a parameter, implicit fields, and a recursive
  -- argument whose indices mention them: the reflexive-transitive closure.
  data Star (A : Type ℓ) (R : A → A → Type ℓ') : A → A → Type (ℓ-max ℓ ℓ')
    where
    ε : {a : A} → Star A R a a
    _◅_ : {a b c : A} → R a b → Star A R b c → Star A R a c

  unquoteDecl elimStar = declareDataElim elimStar (quote Star)

  _ : ∀ {ℓ ℓ'} {A : Type ℓ} {R : A → A → Type ℓ'} {ℓ''}
    (P : ∀ {a c} → Star A R a c → Type ℓ'')
    → ({a : A} → P (ε {a = a}))
    → ({a b c : A} (r : R a b) (s : Star A R b c) → P s → P (r ◅ s))
    → ∀ {a c} (s : Star A R a c) → P s
  _ = elimStar

  Le : ℕ → ℕ → Type
  Le = Star ℕ (λ m n → n ≡ suc m)

  Le-length : ∀ {m n} → Le m n → ℕ
  Le-length = elimStar (λ _ → ℕ) 0 (λ _ _ k → suc k)

  _ : Le-length {1} {3} (refl ◅ (refl ◅ ε)) ≡ 2
  _ = refl

  -- A dependent index telescope, with a recursive argument landing at
  -- earlier fields.
  data Member (A : Type) : (n : ℕ) → Vec A n → Type where
    here : {n : ℕ} {a : A} {xs : Vec A n} → Member A (suc n) (a ∷ xs)
    there : {n : ℕ} {a : A} {xs : Vec A n} → Member A n xs
      → Member A (suc n) (a ∷ xs)

  unquoteDecl elimMember = declareDataElim elimMember (quote Member)

  _ : ∀ {A : Type} {ℓ} (P : ∀ {n} {xs : Vec A n} → Member A n xs → Type ℓ)
    → ({n : ℕ} {a : A} {xs : Vec A n} → P (here {n = n} {a} {xs}))
    → ({n : ℕ} {a : A} {xs : Vec A n} (m : Member A n xs) → P m
        → P (there {a = a} m))
    → ∀ {n} {xs : Vec A n} (m : Member A n xs) → P m
  _ = elimMember

  position : ∀ {A n} {xs : Vec A n} → Member A n xs → ℕ
  position = elimMember (λ _ → ℕ) 0 (λ _ k → suc k)

  _ : position {xs = true ∷ false ∷ true ∷ []} (there (there here)) ≡ 2
  _ = refl

--------------------------------------------------------------------------------
-- Dependencies between arguments
--------------------------------------------------------------------------------

private
  -- A later argument may depend on a recursive one, which the IW
  -- representation cannot express but an eliminator has no trouble with;
  -- and a recursive argument's domains may mention earlier fields.
  data Dep : Type where
    nil : Dep
    cons : (d : Dep) → (n : ℕ) → (Vec Bool n → Dep) → Dep

  unquoteDecl elimDep = declareDataElim elimDep (quote Dep)

  _ : ∀ {ℓ} (P : Dep → Type ℓ)
    → P nil
    → ((d : Dep) → P d → (n : ℕ) (f : Vec Bool n → Dep)
        → ((xs : Vec Bool n) → P (f xs)) → P (cons d n f))
    → (d : Dep) → P d
  _ = elimDep

  -- A recursive argument used in the type of a later one.
  data Tagged : Type
  tag : Tagged → ℕ

  data Tagged where
    base : Tagged
    step : (t : Tagged) → Vec Bool (tag t) → Tagged

  tag base = zero
  tag (step t _) = suc (tag t)

  unquoteDecl elimTagged = declareDataElim elimTagged (quote Tagged)

  _ : ∀ {ℓ} (P : Tagged → Type ℓ)
    → P base
    → ((t : Tagged) → P t → (xs : Vec Bool (tag t)) → P (step t xs))
    → (t : Tagged) → P t
  _ = elimTagged

--------------------------------------------------------------------------------
-- Inside a parameterized module
--------------------------------------------------------------------------------

private
  module Ambient (A : Type ℓ) (B : A → Type) where
    data Over (C : Type) : A → Type ℓ where
      leaf : (a : A) → B a → C → Over C a
      branch : (a : A) → ((b : B a) → Over C a) → Over C a

    unquoteDecl elimOver = declareDataElim elimOver (quote Over)

    _ : ∀ {C : Type} {ℓ'} (P : ∀ {a} → Over C a → Type ℓ')
      → ((a : A) (b : B a) (c : C) → P (leaf a b c))
      → ((a : A) (f : (b : B a) → Over C a) → ((b : B a) → P (f b))
          → P (branch a f))
      → ∀ {a} (o : Over C a) → P o
    _ = elimOver

  open Ambient Bool (λ _ → ℕ)

  leaves : ∀ {a} → Over Unit a → ℕ
  leaves = elimOver (λ _ → ℕ) (λ _ _ _ → 1) (λ _ _ g → g 0 + g 1)

  _ : leaves (branch true (λ n → leaf true (suc n) tt)) ≡ 2
  _ = refl

--------------------------------------------------------------------------------
-- Higher inductive types
--------------------------------------------------------------------------------

private
  -- A path constructor between points: its method is a path over the
  -- motive between the point methods.
  data Circle : Type where
    base : Circle
    loop : base ≡ base

  unquoteDecl elimCircle = declareDataElim elimCircle (quote Circle)
  unquoteDecl recCircle = declareDataRec recCircle (quote Circle)
  unquoteDecl elimPropCircle =
    declareDataElimProp' elimPropCircle (quote Circle) (quote elimCircle)

  _ : ∀ {ℓ} (P : Circle → Type ℓ)
    → (mbase : P base)
    → PathP (λ i → P (loop i)) mbase mbase
    → (c : Circle) → P c
  _ = elimCircle

  _ : ∀ {ℓ} (X : Type ℓ) → (x : X) → PathP (λ _ → X) x x → Circle → X
  _ = recCircle

  _ : ∀ {ℓ} (P : Circle → Type ℓ)
    → ((c : Circle) → isProp (P c))
    → P base
    → (c : Circle) → P c
  _ = elimPropCircle

  _ : recCircle ℕ 1 refl base ≡ 1
  _ = refl

  -- Path constructors whose endpoints are built from the point
  -- constructors and the arguments, with hypotheses for the recursive
  -- ones, and a set truncation, whose method asks for the motive to be a
  -- set.
  infixr 20 _<>_

  data FreeMonoid (A : Type) : Type where
    ε : FreeMonoid A
    η : A → FreeMonoid A
    _<>_ : FreeMonoid A → FreeMonoid A → FreeMonoid A
    assoc : (x y z : FreeMonoid A) → (x <> y) <> z ≡ x <> (y <> z)
    unitl : (x : FreeMonoid A) → ε <> x ≡ x
    trunc : isSet (FreeMonoid A)

  unquoteDecl elimFreeMonoid = declareDataElim elimFreeMonoid
    (quote FreeMonoid)
  unquoteDecl recFreeMonoid = declareDataRec recFreeMonoid (quote FreeMonoid)
  unquoteDecl elimPropFreeMonoid = declareDataElimProp' elimPropFreeMonoid
    (quote FreeMonoid) (quote elimFreeMonoid)

  _ : ∀ {A : Type} {ℓ} (P : FreeMonoid A → Type ℓ)
    → (mε : P ε)
    → (mη : (a : A) → P (η a))
    → (m<> : (x : FreeMonoid A) → P x → (y : FreeMonoid A) → P y → P (x <> y))
    → ((x : FreeMonoid A) (ih-x : P x) (y : FreeMonoid A) (ih-y : P y)
        (z : FreeMonoid A) (ih-z : P z)
        → PathP (λ i → P (assoc x y z i))
            (m<> (x <> y) (m<> x ih-x y ih-y) z ih-z)
            (m<> x ih-x (y <> z) (m<> y ih-y z ih-z)))
    → ((x : FreeMonoid A) (ih-x : P x)
        → PathP (λ i → P (unitl x i)) (m<> ε mε x ih-x) ih-x)
    → ((d : FreeMonoid A) → isSet (P d))
    → (d : FreeMonoid A) → P d
  _ = elimFreeMonoid

  _ : ∀ {A : Type} {ℓ} (X : Type ℓ)
    → (mε : X)
    → (mη : A → X)
    → (m<> : FreeMonoid A → X → FreeMonoid A → X → X)
    → ((x : FreeMonoid A) (ih-x : X) (y : FreeMonoid A) (ih-y : X)
        (z : FreeMonoid A) (ih-z : X)
        → PathP (λ _ → X) (m<> (x <> y) (m<> x ih-x y ih-y) z ih-z)
            (m<> x ih-x (y <> z) (m<> y ih-y z ih-z)))
    → ((x : FreeMonoid A) (ih-x : X) → PathP (λ _ → X) (m<> ε mε x ih-x) ih-x)
    → isSet X
    → FreeMonoid A → X
  _ = recFreeMonoid

  _ : ∀ {A : Type} {ℓ} (P : FreeMonoid A → Type ℓ)
    → ((d : FreeMonoid A) → isProp (P d))
    → P ε
    → ((a : A) → P (η a))
    → ((x : FreeMonoid A) → P x → (y : FreeMonoid A) → P y → P (x <> y))
    → (d : FreeMonoid A) → P d
  _ = elimPropFreeMonoid

  generators : ∀ {A} → FreeMonoid A → ℕ
  generators = recFreeMonoid ℕ 0 (λ _ → 1) (λ _ m _ n → m + n)
    (λ _ m _ n _ o → sym (+-assoc m n o)) (λ _ _ → refl) isSetℕ

  _ : generators (η tt <> (η tt <> ε)) ≡ 2
  _ = refl

  unitl² : ∀ {A} (x : FreeMonoid A) → ε <> (ε <> x) ≡ x
  unitl² = elimPropFreeMonoid (λ x → ε <> (ε <> x) ≡ x) (λ _ → trunc _ _)
    (unitl _ ∙ unitl _) (λ _ → unitl _ ∙ unitl _)
    (λ _ _ _ _ → unitl _ ∙ unitl _)

  -- An indexed higher inductive type, whose constructors bind their
  -- indices as hidden arguments and whose truncation is stated under them.
  data Exp (A : Type) : ℕ → Type where
    idₑ : ∀ {n} → Exp A n
    _⋆ₑ_ : ∀ {m n} → Exp A m → Exp A n → Exp A (m + n)
    ⋆ₑIdL : ∀ {n} (e : Exp A n) → (idₑ ⋆ₑ e) ≡ e
    isSetExp : ∀ {n} → isSet (Exp A n)

  unquoteDecl elimExp = declareDataElim elimExp (quote Exp)
  unquoteDecl elimPropExp =
    declareDataElimProp' elimPropExp (quote Exp) (quote elimExp)

  _ : ∀ {A : Type} {ℓ} (P : ∀ {n} → Exp A n → Type ℓ)
    → (midₑ : {n : ℕ} → P (idₑ {n = n}))
    → (m⋆ₑ : {m n : ℕ} (e : Exp A m) → P e → (e' : Exp A n) → P e'
        → P (e ⋆ₑ e'))
    → ({n : ℕ} (e : Exp A n) (ih-e : P e)
        → PathP (λ i → P (⋆ₑIdL e i)) (m⋆ₑ idₑ midₑ e ih-e) ih-e)
    → ({n : ℕ} (d : Exp A n) → isSet (P d))
    → ∀ {n} (d : Exp A n) → P d
  _ = elimExp

  _ : ∀ {A : Type} {ℓ} (P : ∀ {n} → Exp A n → Type ℓ)
    → (∀ {n} (d : Exp A n) → isProp (P d))
    → ({n : ℕ} → P (idₑ {n = n}))
    → ({m n : ℕ} (e : Exp A m) → P e → (e' : Exp A n) → P e' → P (e ⋆ₑ e'))
    → ∀ {n} (d : Exp A n) → P d
  _ = elimPropExp

  idₑ⋆ₑ² : ∀ {A n} (e : Exp A n) → (idₑ {n = 0} ⋆ₑ (idₑ {n = 0} ⋆ₑ e)) ≡ e
  idₑ⋆ₑ² = elimPropExp (λ e → (idₑ {n = 0} ⋆ₑ (idₑ {n = 0} ⋆ₑ e)) ≡ e)
    (λ _ → isSetExp _ _) (⋆ₑIdL _ ∙ ⋆ₑIdL _) (λ _ _ _ _ → ⋆ₑIdL _ ∙ ⋆ₑIdL _)
