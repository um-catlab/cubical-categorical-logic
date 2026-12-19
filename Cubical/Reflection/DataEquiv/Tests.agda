{-

Tests for `Cubical.Reflection.DataEquiv`.

The data types here are chosen to break the de Bruijn arithmetic: several
fields of the *same* type, so that a mis-shifted index still typechecks and
only the `refl` round trips catch it; recursive positions with several
domains, interleaved with fields that depend on one another across them;
output indices that mention fields on both sides of a recursive argument;
h-level obligations whose types depend on parameters, indices and earlier
fields at once; and the macro run inside a parameterized module with data
parameters and indices of its own.

Every generated shape and position is pinned down by a `refl` against the
expected type, so the tests fail if the representation changes as well as if
it stops typechecking.  Each derived h-level is ascribed its expected type,
so that the order of the obligations and the binders each one abstracts over
are pinned down too.

-}
module Cubical.Reflection.DataEquiv.Tests where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool
open import Cubical.Data.Empty as Empty
import Cubical.Data.Equality.Base as Eq
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Data.Unit

open import Cubical.Reflection.DataEquiv

private
  variable
    ℓ ℓ' : Level

  roundTrip : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (e : Iso A B) → A → A
  roundTrip e a = Iso.inv e (Iso.fun e a)

  -- The Fording equation of a non-indexed type, at the `Unit` index.
  Ford₀ : Unit → Type
  Ford₀ x = Eq._≡_ tt x

--------------------------------------------------------------------------------
-- Same-typed fields around recursive arguments
--------------------------------------------------------------------------------

private
  -- Three ℕ fields separated by recursive arguments of every arity.  Any
  -- permutation of the fields typechecks, so only the round trip on a value
  -- with distinct numbers tells them apart.
  data Interleaved : Type where
    stop : Interleaved
    go : (a : ℕ) → Interleaved → (b : ℕ) → (Bool → Interleaved) → (c : ℕ)
      → (Bool → Bool → Interleaved) → (d : ℕ) → Interleaved

  unquoteDecl InterleavedShape InterleavedPosition InterleavedIW
    InterleavedIsoIW =
    declareDataIsoIW' InterleavedShape InterleavedPosition InterleavedIW
      InterleavedIsoIW (quote Interleaved)

  _ : ∀ {x} → InterleavedShape x
    ≡ (Ford₀ x
      ⊎ ((Σ[ _ ∈ ℕ ] Σ[ _ ∈ ℕ ] Σ[ _ ∈ ℕ ] Σ[ _ ∈ ℕ ] Ford₀ x) ⊎ ⊥))
  _ = refl

  _ : ∀ {x} a b c d (p : Ford₀ x)
    → InterleavedPosition x (inr (inl (a , b , c , d , p)))
    ≡ (Lift ℓ-zero Unit
      ⊎ (Lift ℓ-zero (Σ[ _ ∈ Bool ] Unit)
      ⊎ (Lift ℓ-zero (Σ[ _ ∈ Bool ] Σ[ _ ∈ Bool ] Unit)
      ⊎ Lift ℓ-zero ⊥)))
  _ = λ _ _ _ _ _ → refl

  woven : Interleaved
  woven =
    go 1 (go 5 stop 6 (λ _ → stop) 7 (λ _ _ → stop) 8)
      2 (λ _ → go 9 stop 10 (λ _ → stop) 11 (λ _ _ → stop) 12)
      3 (λ _ _ → stop) 4

  _ : roundTrip InterleavedIsoIW woven ≡ woven
  _ = refl

  -- Dependencies across a recursive argument: `b`'s type mentions `a`, the
  -- second recursive argument's domains mention `a` and `b` and each other,
  -- and the final field mentions all three earlier fields.
  data Threaded (A : Type) (B : A → Type) (C : (a : A) → B a → Type) : Type
    where
    tip : Threaded A B C
    knot : (a : A) → Threaded A B C → (b : B a)
      → ((b' : B a) (c : C a b') → Threaded A B C)
      → (c : C a b) → Threaded A B C → Threaded A B C

  unquoteDecl ThreadedShape ThreadedPosition ThreadedIW ThreadedIsoIW =
    declareDataIsoIW' ThreadedShape ThreadedPosition ThreadedIW ThreadedIsoIW
      (quote Threaded)

  _ : ∀ {A B C x} → ThreadedShape A B C x
    ≡ (Ford₀ x ⊎ ((Σ[ a ∈ A ] Σ[ b ∈ B a ] Σ[ _ ∈ C a b ] Ford₀ x) ⊎ ⊥))
  _ = refl

  _ : ∀ {A B C x} a b c (p : Ford₀ x)
    → ThreadedPosition A B C x (inr (inl (a , b , c , p)))
    ≡ (Lift ℓ-zero Unit
      ⊎ (Lift ℓ-zero (Σ[ b' ∈ B a ] Σ[ _ ∈ C a b' ] Unit)
      ⊎ (Lift ℓ-zero Unit ⊎ Lift ℓ-zero ⊥)))
  _ = λ _ _ _ _ → refl

  ThreadedBool : Type
  ThreadedBool = Threaded Bool (λ _ → ℕ) (λ _ n → Unit)

  threaded : ThreadedBool
  threaded = knot true tip 3 (λ n _ → knot false tip n (λ _ _ → tip) tt tip) tt
    (knot true tip 4 (λ _ _ → tip) tt tip)

  _ : roundTrip ThreadedIsoIW threaded ≡ threaded
  _ = refl

  -- Five constructors, so that the tags nest `inr` four deep, with the
  -- recursive constructor last and a field-free one in the middle.
  data Five : Type where
    one : ℕ → Five
    two : Bool → ℕ → Five
    three : Five
    four : Unit → Five
    five : Five → ℕ → Five → Five

  unquoteDecl FiveShape FivePosition FiveIW FiveIsoIW =
    declareDataIsoIW' FiveShape FivePosition FiveIW FiveIsoIW (quote Five)

  _ : ∀ {x} → FiveShape x
    ≡ ((Σ[ _ ∈ ℕ ] Ford₀ x)
      ⊎ ((Σ[ _ ∈ Bool ] Σ[ _ ∈ ℕ ] Ford₀ x)
      ⊎ (Ford₀ x
      ⊎ ((Σ[ _ ∈ Unit ] Ford₀ x)
      ⊎ ((Σ[ _ ∈ ℕ ] Ford₀ x)
      ⊎ ⊥)))))
  _ = refl

  _ : ∀ {x} n (p : Ford₀ x)
    → FivePosition x (inr (inr (inr (inr (inl (n , p))))))
    ≡ (Lift ℓ-zero Unit ⊎ (Lift ℓ-zero Unit ⊎ Lift ℓ-zero ⊥))
  _ = λ _ _ → refl

  fiveValue : Five
  fiveValue = five (five (one 1) 2 (two true 3)) 4 (five three 5 (four tt))

  _ : roundTrip FiveIsoIW fiveValue ≡ fiveValue
  _ = refl

  -- A single constructor with no fields and one recursive argument: the
  -- payload is only the Fording equation.
  data Loop : Type where
    spin : Loop → Loop

  unquoteDecl LoopShape LoopPosition LoopIW LoopIsoIW =
    declareDataIsoIW' LoopShape LoopPosition LoopIW LoopIsoIW (quote Loop)

  _ : ∀ {x} → LoopShape x ≡ (Ford₀ x ⊎ ⊥)
  _ = refl

  _ : ∀ {x} (p : Ford₀ x) → LoopPosition x (inl p)
    ≡ (Lift ℓ-zero Unit ⊎ Lift ℓ-zero ⊥)
  _ = λ _ → refl

  _ : Iso Loop LoopIW
  _ = LoopIsoIW

  -- Two nullary constructors.
  data Bit : Type where
    off on : Bit

  unquoteDecl BitShape BitPosition BitIW BitIsoIW =
    declareDataIsoIW' BitShape BitPosition BitIW BitIsoIW (quote Bit)

  _ : ∀ {x} → BitShape x ≡ (Ford₀ x ⊎ (Ford₀ x ⊎ ⊥))
  _ = refl

  _ : roundTrip BitIsoIW on ≡ on
  _ = refl

--------------------------------------------------------------------------------
-- Universe levels
--------------------------------------------------------------------------------

private
  -- Two level parameters, a result level that is their maximum, and positions
  -- whose domains sit at each of the two levels separately.
  data Levels {ℓ ℓ' : Level} (A : Type ℓ) (B : Type ℓ') : Type (ℓ-max ℓ ℓ')
    where
    base : A → B → Levels A B
    onA : (A → Levels A B) → Levels A B
    onB : (B → Levels A B) → Levels A B

  unquoteDecl LevelsShape LevelsPosition LevelsIW LevelsIsoIW =
    declareDataIsoIW' LevelsShape LevelsPosition LevelsIW LevelsIsoIW
      (quote Levels)

  _ : ∀ {A : Type ℓ} {B : Type ℓ'} {x} → LevelsShape A B x
    ≡ ((Σ[ _ ∈ A ] Σ[ _ ∈ B ] Ford₀ x) ⊎ (Ford₀ x ⊎ (Ford₀ x ⊎ ⊥)))
  _ = refl

  _ : ∀ {A : Type ℓ} {B : Type ℓ'} {x} (p : Ford₀ x)
    → LevelsPosition A B x (inr (inl p))
    ≡ (Lift (ℓ-max ℓ ℓ') (Σ[ _ ∈ A ] Unit) ⊎ Lift (ℓ-max ℓ ℓ') ⊥)
  _ = λ _ → refl

  levels : Levels Bool ℕ
  levels = onA (λ b → onB (λ n → base b (suc n)))

  _ : roundTrip LevelsIsoIW levels ≡ levels
  _ = refl

  -- A generalized level variable is a hidden parameter like any other.
  data Boxed (A : Type ℓ) : Type ℓ where
    box : A → Boxed A → Boxed A
    nobox : Boxed A

  unquoteDecl BoxedShape BoxedPosition BoxedIW BoxedIsoIW =
    declareDataIsoIW' BoxedShape BoxedPosition BoxedIW BoxedIsoIW
      (quote Boxed)

  _ : ∀ {A : Type ℓ} {x} → BoxedShape A x
    ≡ ((Σ[ _ ∈ A ] Ford₀ x) ⊎ (Ford₀ x ⊎ ⊥))
  _ = refl

  -- The result lives one universe above a parameter that indexes the
  -- positions' domains, so the positions are lifted to that level.
  data Sup (ℓ : Level) : Type (ℓ-suc ℓ) where
    sup : (X : Type ℓ) → (X → Sup ℓ) → Sup ℓ

  unquoteDecl SupShape SupPosition SupIW SupIsoIW =
    declareDataIsoIW' SupShape SupPosition SupIW SupIsoIW (quote Sup)

  _ : ∀ {x} → SupShape ℓ x ≡ ((Σ[ _ ∈ Type ℓ ] Ford₀ x) ⊎ ⊥)
  _ = refl

  _ : ∀ {x} (X : Type ℓ) (p : Ford₀ x) → SupPosition ℓ x (inl (X , p))
    ≡ (Lift (ℓ-suc ℓ) (Σ[ _ ∈ X ] Unit) ⊎ Lift (ℓ-suc ℓ) ⊥)
  _ = λ _ _ → refl

  _ : Iso (Sup ℓ-zero) (SupIW ℓ-zero)
  _ = SupIsoIW

  -- The same with a literal sort, `Type₁`, rather than one built from a level.
  data V : Type₁ where
    supV : (A : Type) → (A → V) → V

  unquoteDecl VShape VPosition VIW VIsoIW =
    declareDataIsoIW' VShape VPosition VIW VIsoIW (quote V)

  _ : ∀ {x} (A : Type) (p : Ford₀ x) → VPosition x (inl (A , p))
    ≡ (Lift (ℓ-suc ℓ-zero) (Σ[ _ ∈ A ] Unit) ⊎ Lift (ℓ-suc ℓ-zero) ⊥)
  _ = λ _ _ → refl

  _ : Iso V VIW
  _ = VIsoIW

  -- A later parameter may depend on an earlier one, and a parameter may
  -- appear in the domain of a recursive position, together with a field.
  data Powers (A : Type) (B : A → Type) : Type where
    stopP : Powers A B
    stepP : (a : A) → (B a → Powers A B) → Powers A B

  unquoteDecl PowersShape PowersPosition PowersIW PowersIsoIW =
    declareDataIsoIW' PowersShape PowersPosition PowersIW PowersIsoIW
      (quote Powers)

  _ : ∀ {A B x} a (p : Ford₀ x) → PowersPosition A B x (inr (inl (a , p)))
    ≡ (Lift ℓ-zero (Σ[ _ ∈ B a ] Unit) ⊎ Lift ℓ-zero ⊥)
  _ = λ _ _ → refl

  powers : Powers Bool (λ _ → Unit)
  powers = stepP true (λ _ → stepP false (λ _ → stopP))

  _ : roundTrip PowersIsoIW powers ≡ powers
  _ = refl

--------------------------------------------------------------------------------
-- Indices
--------------------------------------------------------------------------------

private
  -- Two indices of the same type, every field of that type: `swap`
  -- transposes them, so a mix-up of the two components of the bundled
  -- index is caught by the round trip.
  data Grid : ℕ → ℕ → Type where
    origin : Grid zero zero
    right : (m n : ℕ) → Grid m n → Grid (suc m) n
    up : (m n : ℕ) → Grid m n → Grid m (suc n)
    swap : (m n : ℕ) → Grid m n → Grid n m

  unquoteDecl GridShape GridPosition GridIW GridIsoIW =
    declareDataIsoIW' GridShape GridPosition GridIW GridIsoIW (quote Grid)

  _ : ∀ {x : Σ[ _ ∈ ℕ ] Σ[ _ ∈ ℕ ] Unit} → GridShape x
    ≡ (Eq._≡_ (zero , zero , tt) x
      ⊎ ((Σ[ m ∈ ℕ ] Σ[ n ∈ ℕ ] Eq._≡_ (suc m , n , tt) x)
      ⊎ ((Σ[ m ∈ ℕ ] Σ[ n ∈ ℕ ] Eq._≡_ (m , suc n , tt) x)
      ⊎ ((Σ[ m ∈ ℕ ] Σ[ n ∈ ℕ ] Eq._≡_ (n , m , tt) x)
      ⊎ ⊥))))
  _ = refl

  gridValue : Grid 1 2
  gridValue = swap 2 1 (right 1 1 (up 1 0 (swap 0 1 (up 0 0 origin))))

  _ : roundTrip GridIsoIW gridValue ≡ gridValue
  _ = refl

  -- Two indices of different types.
  data Pair : ℕ → Bool → Type where
    here : Pair zero true
    there : (n : ℕ) (b : Bool) → Pair n b → Pair (suc n) b

  unquoteDecl PairShape PairPosition PairIW PairIsoIW =
    declareDataIsoIW' PairShape PairPosition PairIW PairIsoIW (quote Pair)

  _ : ∀ {x : Σ[ _ ∈ ℕ ] Σ[ _ ∈ Bool ] Unit} → PairShape x
    ≡ (Eq._≡_ (zero , true , tt) x
      ⊎ ((Σ[ n ∈ ℕ ] Σ[ b ∈ Bool ] Eq._≡_ (suc n , b , tt) x) ⊎ ⊥))
  _ = refl

  _ : roundTrip PairIsoIW (there 0 true here) ≡ there 0 true here
  _ = refl

  -- The output indices mention fields on both sides of a recursive argument,
  -- and the recursive occurrence lands at an earlier field.
  data Span : ℕ → ℕ → Type where
    dot : (n : ℕ) → Span n n
    jump : (m n : ℕ) → Span m n
    stretch : (lo : ℕ) → Span lo lo → (hi : ℕ) → Span lo hi → Span hi lo

  unquoteDecl SpanShape SpanPosition SpanIW SpanIsoIW =
    declareDataIsoIW' SpanShape SpanPosition SpanIW SpanIsoIW (quote Span)

  _ : ∀ {x : Σ[ _ ∈ ℕ ] Σ[ _ ∈ ℕ ] Unit} → SpanShape x
    ≡ ((Σ[ n ∈ ℕ ] Eq._≡_ (n , n , tt) x)
      ⊎ ((Σ[ m ∈ ℕ ] Σ[ n ∈ ℕ ] Eq._≡_ (m , n , tt) x)
      ⊎ ((Σ[ lo ∈ ℕ ] Σ[ hi ∈ ℕ ] Eq._≡_ (hi , lo , tt) x)
      ⊎ ⊥)))
  _ = refl

  spanValue : Span 2 1
  spanValue = stretch 1 (dot 1) 2 (stretch 2 (dot 2) 1 (jump 2 1))

  _ : roundTrip SpanIsoIW spanValue ≡ spanValue
  _ = refl

  -- A recursive position with two domains, landing at an index that mixes the
  -- second domain, the first domain and an earlier field, followed by two
  -- more fields.  This is where a shift's cut has to be exactly the number of
  -- domains.
  data Branching : ℕ → ℕ → Type where
    tipB : (n : ℕ) → Branching n n
    anyB : (m n : ℕ) → Branching m n
    forkB : (base : ℕ)
      → ((i : ℕ) (j : ℕ) → Branching (i + base) (j + i))
      → (after : ℕ) → (last : ℕ) → Branching after (base + last)

  unquoteDecl BranchingShape BranchingPosition BranchingIW BranchingIsoIW =
    declareDataIsoIW' BranchingShape BranchingPosition BranchingIW
      BranchingIsoIW (quote Branching)

  _ : ∀ {x : Σ[ _ ∈ ℕ ] Σ[ _ ∈ ℕ ] Unit} → BranchingShape x
    ≡ ((Σ[ n ∈ ℕ ] Eq._≡_ (n , n , tt) x)
      ⊎ ((Σ[ m ∈ ℕ ] Σ[ n ∈ ℕ ] Eq._≡_ (m , n , tt) x)
      ⊎ ((Σ[ base ∈ ℕ ] Σ[ after ∈ ℕ ] Σ[ last ∈ ℕ ]
          Eq._≡_ (after , base + last , tt) x)
      ⊎ ⊥)))
  _ = refl

  _ : ∀ {x : Σ[ _ ∈ ℕ ] Σ[ _ ∈ ℕ ] Unit} base after last
    (p : Eq._≡_ (after , base + last , tt) x)
    → BranchingPosition x (inr (inr (inl (base , after , last , p))))
      ≡ (Lift ℓ-zero (Σ[ _ ∈ ℕ ] Σ[ _ ∈ ℕ ] Unit) ⊎ Lift ℓ-zero ⊥)
  _ = λ _ _ _ _ → refl

  branchingValue : Branching 3 5
  branchingValue =
    forkB 4 (λ i j → forkB j (λ _ _ → anyB _ _) (i + 4) i) 3 1

  _ : roundTrip BranchingIsoIW branchingValue ≡ branchingValue
  _ = refl

  -- The index the recursive occurrence lands at is the *first* of two
  -- domains, which a shift has to leave in place; getting that wrong is
  -- invisible with one domain, since the only index below the cut is 0.
  data Deep : ℕ → Type where
    at : (m : ℕ) → Deep m
    under : ((b : ℕ) → (k : Bool) → Deep b) → Deep zero

  unquoteDecl DeepShape DeepPosition DeepIW DeepIsoIW =
    declareDataIsoIW' DeepShape DeepPosition DeepIW DeepIsoIW (quote Deep)

  _ : roundTrip DeepIsoIW (under (λ b _ → at b)) ≡ under (λ b _ → at b)
  _ = refl

  -- And the *second* of two.
  data Second : ℕ → Type where
    atS : (m : ℕ) → Second m
    underS : ((b : ℕ) → (k : ℕ) → Second k) → Second zero

  unquoteDecl SecondShape SecondPosition SecondIW SecondIsoIW =
    declareDataIsoIW' SecondShape SecondPosition SecondIW SecondIsoIW
      (quote Second)

  _ : roundTrip SecondIsoIW (underS (λ b k → atS k)) ≡ underS (λ b k → atS k)
  _ = refl

  -- Indices drawn from a parameter, and an index type that depends on one:
  -- the reflexive-transitive closure of a relation.
  data Star (A : Type ℓ) (R : A → A → Type ℓ') : A → A → Type (ℓ-max ℓ ℓ')
    where
    ε : {a : A} → Star A R a a
    _◅_ : {a b c : A} → R a b → Star A R b c → Star A R a c

  unquoteDecl StarShape StarPosition StarIW StarIsoIW =
    declareDataIsoIW' StarShape StarPosition StarIW StarIsoIW (quote Star)

  _ : ∀ {A : Type ℓ} {R : A → A → Type ℓ'} {x : Σ[ _ ∈ A ] Σ[ _ ∈ A ] Unit}
    → StarShape A R x
    ≡ ((Σ[ a ∈ A ] Eq._≡_ (a , a , tt) x)
      ⊎ ((Σ[ a ∈ A ] Σ[ b ∈ A ] Σ[ c ∈ A ] Σ[ _ ∈ R a b ]
          Eq._≡_ (a , c , tt) x)
      ⊎ ⊥))
  _ = refl

  Le : ℕ → ℕ → Type
  Le m n = Star ℕ (λ m n → n ≡ suc m) m n

  le : Le 1 3
  le = refl ◅ (refl ◅ ε)

  _ : roundTrip StarIsoIW le ≡ le
  _ = refl

  -- A dependent index telescope: the second index's type depends on the
  -- first and on a parameter.
  infixr 5 _∷_

  data Vec (A : Type) : ℕ → Type where
    [] : Vec A zero
    _∷_ : {n : ℕ} → A → Vec A n → Vec A (suc n)

  data Member (A : Type) : (n : ℕ) → Vec A n → Type where
    here : {n : ℕ} {a : A} {xs : Vec A n} → Member A (suc n) (a ∷ xs)
    there : {n : ℕ} {a : A} {xs : Vec A n} → Member A n xs
      → Member A (suc n) (a ∷ xs)

  unquoteDecl MemberShape MemberPosition MemberIW MemberIsoIW =
    declareDataIsoIW' MemberShape MemberPosition MemberIW MemberIsoIW
      (quote Member)

  _ : ∀ {A} {x : Σ[ n ∈ ℕ ] Σ[ _ ∈ Vec A n ] Unit} → MemberShape A x
    ≡ ((Σ[ n ∈ ℕ ] Σ[ a ∈ A ] Σ[ xs ∈ Vec A n ]
        Eq._≡_ (suc n , a ∷ xs , tt) x)
      ⊎ ((Σ[ n ∈ ℕ ] Σ[ a ∈ A ] Σ[ xs ∈ Vec A n ]
          Eq._≡_ (suc n , a ∷ xs , tt) x)
      ⊎ ⊥))
  _ = refl

  member : Member Bool 3 (true ∷ false ∷ true ∷ [])
  member = there (there here)

  _ : roundTrip MemberIsoIW member ≡ member
  _ = refl

  -- Vec itself, with an implicit field forced by the output index.
  unquoteDecl VecIsoIW = declareDataIsoIW VecIsoIW (quote Vec)

  _ : roundTrip VecIsoIW (true ∷ false ∷ []) ≡ (true ∷ false ∷ [])
  _ = refl

  -- Hidden index binder.
  data Hidden : {n : ℕ} → Type where
    hz : Hidden {zero}
    hs : {n : ℕ} → Hidden {n} → Hidden {suc n}

  unquoteDecl HiddenShape HiddenPosition HiddenIW HiddenIsoIW =
    declareDataIsoIW' HiddenShape HiddenPosition HiddenIW HiddenIsoIW
      (quote Hidden)

  _ : Iso (Hidden {2}) (HiddenIW {2})
  _ = HiddenIsoIW

  _ : roundTrip HiddenIsoIW (hs (hs hz)) ≡ hs (hs hz)
  _ = refl

  -- An index of a record type with η and no fields.
  data Counted : Unit → Type where
    none : Counted tt
    more : (u : Unit) → Counted u → Counted tt

  unquoteDecl CountedShape CountedPosition CountedIW CountedIsoIW =
    declareDataIsoIW' CountedShape CountedPosition CountedIW CountedIsoIW
      (quote Counted)

  _ : roundTrip CountedIsoIW (more tt none) ≡ more tt none
  _ = refl

  -- Indexed by a type, so the Fording equations live in `Type₁`.
  data Big : Type → Type₁ where
    bigBool : Big Bool
    bigUnit : Big Bool → Big Unit

  unquoteDecl BigShape BigPosition BigIW BigIsoIW =
    declareDataIsoIW' BigShape BigPosition BigIW BigIsoIW (quote Big)

  _ : ∀ {x : Σ[ _ ∈ Type ] Unit} → BigShape x
    ≡ (Eq._≡_ (Bool , tt) x ⊎ (Eq._≡_ (Unit , tt) x ⊎ ⊥))
  _ = refl

  _ : roundTrip BigIsoIW (bigUnit bigBool) ≡ bigUnit bigBool
  _ = refl

  -- Indexed by a function, with a literal, a lambda and a repeated variable
  -- as output indices.
  data Fun : (ℕ → ℕ) → ℕ → Type where
    idF : Fun (λ n → n) 3
    constF : (k : ℕ) → Fun (λ _ → k) k
    anyF : (f : ℕ → ℕ) (k : ℕ) → Fun f k
    compF : (f : ℕ → ℕ) (k : ℕ) → Fun f k → Fun (λ n → f (f n)) (f k)

  unquoteDecl FunShape FunPosition FunIW FunIsoIW =
    declareDataIsoIW' FunShape FunPosition FunIW FunIsoIW (quote Fun)

  funValue : Fun (λ n → suc (suc n)) 3
  funValue = compF suc 2 (anyF suc 2)

  _ : roundTrip FunIsoIW funValue ≡ funValue
  _ = refl

  _ : roundTrip FunIsoIW (compF (λ n → n) 3 idF) ≡ compF (λ n → n) 3 idF
  _ = refl

  _ : roundTrip FunIsoIW (constF 4) ≡ constF 4
  _ = refl

  -- Empty types, indexed or not: the shape is the bare terminator.
  data Zero : Type where

  unquoteDecl ZeroShape ZeroPosition ZeroIW ZeroIsoIW =
    declareDataIsoIW' ZeroShape ZeroPosition ZeroIW ZeroIsoIW (quote Zero)

  _ : ∀ {x} → ZeroShape x ≡ ⊥
  _ = refl

  _ : Iso Zero ZeroIW
  _ = ZeroIsoIW

  data Never : ℕ → Type where

  unquoteDecl NeverShape NeverPosition NeverIW NeverIsoIW =
    declareDataIsoIW' NeverShape NeverPosition NeverIW NeverIsoIW
      (quote Never)

  _ : ∀ {x} → NeverShape x ≡ ⊥
  _ = refl

  _ : Iso (Never 3) (NeverIW 3)
  _ = NeverIsoIW

  -- A single-constructor indexed type: the payload is only the Fording
  -- equation.
  data Fixed : ℕ → Type where
    fix : Fixed zero → Fixed zero

  unquoteDecl FixedShape FixedPosition FixedIW FixedIsoIW =
    declareDataIsoIW' FixedShape FixedPosition FixedIW FixedIsoIW
      (quote Fixed)

  _ : ∀ {x} → FixedShape x ≡ (Eq._≡_ (zero , tt) x ⊎ ⊥)
  _ = refl

  _ : Iso (Fixed zero) (FixedIW zero)
  _ = FixedIsoIW

  -- A level parameter together with an index.
  data Indexed {ℓ : Level} (A : Type ℓ) : ℕ → Type ℓ where
    inil : Indexed A zero
    icons : {n : ℕ} → (A → Indexed A n) → Indexed A (suc n)

  unquoteDecl IndexedShape IndexedPosition IndexedIW IndexedIsoIW =
    declareDataIsoIW' IndexedShape IndexedPosition IndexedIW IndexedIsoIW
      (quote Indexed)

  _ : ∀ {A : Type ℓ} {x} → IndexedShape A x
    ≡ (Eq._≡_ (zero , tt) x ⊎ ((Σ[ m ∈ ℕ ] Eq._≡_ (suc m , tt) x) ⊎ ⊥))
  _ = refl

  _ : ∀ {A : Type ℓ} {x} m (p : Eq._≡_ (suc m , tt) x)
    → IndexedPosition A x (inr (inl (m , p)))
    ≡ (Lift ℓ (Σ[ _ ∈ A ] Unit) ⊎ Lift ℓ ⊥)
  _ = λ _ _ → refl

  indexed : Indexed Bool 2
  indexed = icons (λ b → icons (λ _ → inil))

  _ : roundTrip IndexedIsoIW indexed ≡ indexed
  _ = refl

--------------------------------------------------------------------------------
-- Assorted shapes
--------------------------------------------------------------------------------

private
  -- No fields, two recursive arguments, and a higher-order domain.
  data Bin : Type where
    lf : Bin
    nd : Bin → Bin → Bin
    ho : ((ℕ → ℕ) → Bin) → Bin

  unquoteDecl BinShape BinPosition BinIW BinIsoIW =
    declareDataIsoIW' BinShape BinPosition BinIW BinIsoIW (quote Bin)

  _ : ∀ {x} → BinShape x ≡ (Ford₀ x ⊎ (Ford₀ x ⊎ (Ford₀ x ⊎ ⊥)))
  _ = refl

  _ : ∀ {x} (p : Ford₀ x) → BinPosition x (inr (inl p))
    ≡ (Lift ℓ-zero Unit ⊎ (Lift ℓ-zero Unit ⊎ Lift ℓ-zero ⊥))
  _ = λ _ → refl

  _ : ∀ {x} (p : Ford₀ x) → BinPosition x (inr (inr (inl p)))
    ≡ (Lift ℓ-zero (Σ[ _ ∈ (ℕ → ℕ) ] Unit) ⊎ Lift ℓ-zero ⊥)
  _ = λ _ → refl

  bin : Bin
  bin = nd (nd lf (ho (λ f → nd lf lf))) lf

  _ : roundTrip BinIsoIW bin ≡ bin
  _ = refl

  -- An implicit field becomes an ordinary payload field.
  data Tagged : Type where
    tagged : {t : Bool} → Tagged → Tagged
    untagged : Tagged

  unquoteDecl TaggedShape TaggedPosition TaggedIW TaggedIsoIW =
    declareDataIsoIW' TaggedShape TaggedPosition TaggedIW TaggedIsoIW
      (quote Tagged)

  _ : ∀ {x} → TaggedShape x ≡ ((Σ[ _ ∈ Bool ] Ford₀ x) ⊎ (Ford₀ x ⊎ ⊥))
  _ = refl

  _ : roundTrip TaggedIsoIW (tagged {true} untagged) ≡ tagged {true} untagged
  _ = refl

  -- A field that comes after a recursive argument, then feeds the output
  -- index and the domain of a later recursive argument.
  data Late : ℕ → Type where
    early : Late zero
    late : Late zero → (n : ℕ) → (Vec Bool n → Late n) → Late (suc n)

  unquoteDecl LateShape LatePosition LateIW LateIsoIW =
    declareDataIsoIW' LateShape LatePosition LateIW LateIsoIW (quote Late)

  _ : ∀ {x} → LateShape x
    ≡ (Eq._≡_ (zero , tt) x ⊎ ((Σ[ n ∈ ℕ ] Eq._≡_ (suc n , tt) x) ⊎ ⊥))
  _ = refl

  _ : ∀ {x} n (p : Eq._≡_ (suc n , tt) x) → LatePosition x (inr (inl (n , p)))
    ≡ (Lift ℓ-zero Unit
      ⊎ (Lift ℓ-zero (Σ[ _ ∈ Vec Bool n ] Unit) ⊎ Lift ℓ-zero ⊥))
  _ = λ _ _ → refl

  lateValue : Late 1
  lateValue = late early zero (λ _ → early)

  _ : roundTrip LateIsoIW lateValue ≡ lateValue
  _ = refl

  -- An index of a record type with η, and output indices that are pairs.
  data Pt : ℕ × ℕ → Type where
    origin : Pt (0 , 0)
    move : (p : ℕ × ℕ) → Pt p → Pt (suc (p .fst) , p .snd)
    flip : (m n : ℕ) → Pt (m , n) → Pt (n , m)

  unquoteDecl PtShape PtPosition PtIW PtIsoIW =
    declareDataIsoIW' PtShape PtPosition PtIW PtIsoIW (quote Pt)

  _ : ∀ {x : Σ[ _ ∈ ℕ × ℕ ] Unit} → PtShape x
    ≡ (Eq._≡_ ((0 , 0) , tt) x
      ⊎ ((Σ[ p ∈ ℕ × ℕ ] Eq._≡_ ((suc (p .fst) , p .snd) , tt) x)
      ⊎ ((Σ[ m ∈ ℕ ] Σ[ n ∈ ℕ ] Eq._≡_ ((n , m) , tt) x)
      ⊎ ⊥)))
  _ = refl

  ptValue : Pt (1 , 2)
  ptValue = flip 2 1 (move (1 , 1) (flip 1 1 (move (0 , 1) (flip 1 0 start))))
    where
    start : Pt (1 , 0)
    start = move (0 , 0) origin

  _ : roundTrip PtIsoIW ptValue ≡ ptValue
  _ = refl

  -- Field names that coincide with the names the macro uses for its own
  -- binders.  Everything is de Bruijn underneath, so nothing should notice.
  data Names : Type where
    mk : (subtree tree x ford i impossible : ℕ) (shape position : Bool)
      → Names → Names
    done : Names

  unquoteDecl NamesShape NamesPosition NamesIW NamesIsoIW =
    declareDataIsoIW' NamesShape NamesPosition NamesIW NamesIsoIW
      (quote Names)

  names : Names
  names = mk 1 2 3 4 5 6 true false (mk 7 8 9 10 11 12 false true done)

  _ : roundTrip NamesIsoIW names ≡ names
  _ = refl

  -- An alias for the data type, and one for a function type into it, are
  -- recursive occurrences: the spine is inspected up to reduction.
  data Aliased : Type
  Alias : Type
  Alias = Aliased
  Fun-Alias : Type
  Fun-Alias = Bool → Aliased

  data Aliased where
    direct : Alias → Aliased
    under : Fun-Alias → Aliased
    base : Aliased

  unquoteDecl AliasedShape AliasedPosition AliasedIW AliasedIsoIW =
    declareDataIsoIW' AliasedShape AliasedPosition AliasedIW AliasedIsoIW
      (quote Aliased)

  _ : ∀ {x} → AliasedShape x ≡ (Ford₀ x ⊎ (Ford₀ x ⊎ (Ford₀ x ⊎ ⊥)))
  _ = refl

  _ : ∀ {x} (p : Ford₀ x) → AliasedPosition x (inr (inl p))
    ≡ (Lift ℓ-zero (Σ[ _ ∈ Bool ] Unit) ⊎ Lift ℓ-zero ⊥)
  _ = λ _ → refl

  aliased : Aliased
  aliased = direct (under (λ _ → base))

  _ : roundTrip AliasedIsoIW aliased ≡ aliased
  _ = refl

  -- A parameter instantiated with an η-expansion of itself in a recursive
  -- occurrence is uniform up to conversion, which is how uniformity is
  -- checked.
  data Eta (f : ℕ → ℕ) : Type where
    etaLeaf : Eta f
    etaNode : Eta (λ n → f n) → Eta f

  unquoteDecl EtaIsoIW = declareDataIsoIW EtaIsoIW (quote Eta)

  _ : roundTrip (EtaIsoIW {suc}) (etaNode etaLeaf) ≡ etaNode etaLeaf
  _ = refl

--------------------------------------------------------------------------------
-- h-levels
--
-- Each derived h-level is ascribed its expected type: one obligation per
-- index, then per field, each abstracted over exactly the earlier binders
-- its type mentions.
--------------------------------------------------------------------------------

private
  -- No fields: nothing to assume.
  unquoteDecl isSetBit = declareDataIsSet' isSetBit (quote Bit) (quote BitIsoIW)

  _ : isSet Bit
  _ = isSetBit

  -- Obligations for dependent fields abstract over the earlier fields they
  -- mention.
  unquoteDecl isSetThreaded = declareDataIsSet isSetThreaded (quote Threaded)

  _ : ∀ {A : Type} {B : A → Type} {C : (a : A) → B a → Type}
    → isSet A
    → ((a : A) → isSet (B a))
    → ((a : A) (b : B a) → isSet (C a b))
    → isSet (Threaded A B C)
  _ = isSetThreaded

  -- The same dependent fields, one level up.
  unquoteDecl isGroupoidThreaded =
    declareDataIsOfHLevel isGroupoidThreaded 1 (quote Threaded)

  _ : ∀ {A : Type} {B : A → Type} {C : (a : A) → B a → Type}
    → isOfHLevel 3 A
    → ((a : A) → isOfHLevel 3 (B a))
    → ((a : A) (b : B a) → isOfHLevel 3 (C a b))
    → isOfHLevel 3 (Threaded A B C)
  _ = isGroupoidThreaded

  -- Field obligations are grouped by constructor, in declaration order; a
  -- field-free constructor contributes none, and a closed field type is not
  -- abstracted over the fields before it.
  unquoteDecl isSetFive = declareDataIsSet isSetFive (quote Five)

  _ : isSet ℕ → isSet Bool → isSet ℕ → isSet Unit → isSet ℕ → isSet Five
  _ = isSetFive

  _ : isSet Five
  _ = isSetFive isSetℕ isSetBool isSetℕ isSetUnit isSetℕ

  -- Reusing an isomorphism that was already generated.
  unquoteDecl isSetInterleaved =
    declareDataIsSet' isSetInterleaved (quote Interleaved)
      (quote InterleavedIsoIW)

  _ : isSet ℕ → isSet ℕ → isSet ℕ → isSet ℕ → isSet Interleaved
  _ = isSetInterleaved

  -- A level-polymorphic parameter.
  unquoteDecl isSetBoxed = declareDataIsSet isSetBoxed (quote Boxed)

  _ : ∀ {A : Type ℓ} → isSet A → isSet (Boxed A)
  _ = isSetBoxed

  _ : isSet (Boxed Bool)
  _ = isSetBoxed isSetBool

  -- Two indices, then the fields of three constructors.
  unquoteDecl isSetGrid = declareDataIsSet isSetGrid (quote Grid)

  _ : ∀ {m n : ℕ}
    → isSet ℕ → isSet ℕ
    → isSet ℕ → isSet ℕ
    → isSet ℕ → isSet ℕ
    → isSet ℕ → isSet ℕ
    → isSet (Grid m n)
  _ = isSetGrid

  _ : isSet (Grid 1 2)
  _ = isSetGrid isSetℕ isSetℕ isSetℕ isSetℕ isSetℕ isSetℕ isSetℕ isSetℕ

  -- Indices of a parameter's type, with an index type depending on a
  -- parameter, and implicit fields.  `R a b` mentions `a` and `b` but not
  -- `c`, so only those two are abstracted.
  unquoteDecl isSetStar = declareDataIsSet isSetStar (quote Star)

  _ : ∀ {A : Type ℓ} {R : A → A → Type ℓ'} {a c : A}
    → isSet A → isSet A
    → isSet A
    → isSet A → isSet A → isSet A
    → ((a b : A) → isSet (R a b))
    → isSet (Star A R a c)
  _ = isSetStar

  _ : ∀ {m n} → isSet (Le m n)
  _ = isSetStar isSetℕ isSetℕ isSetℕ isSetℕ isSetℕ isSetℕ
    (λ _ _ → isProp→isSet (isSetℕ _ _))

  -- A dependent index telescope: the second index obligation abstracts over
  -- the first index, and `xs`'s obligation over `n` but not `a`.
  unquoteDecl isSetVec = declareDataIsSet isSetVec (quote Vec)

  _ : ∀ {A : Type} {n : ℕ} → isSet ℕ → isSet ℕ → isSet A → isSet (Vec A n)
  _ = isSetVec

  unquoteDecl isSetMember = declareDataIsSet isSetMember (quote Member)

  _ : ∀ {A : Type} {n : ℕ} {xs : Vec A n}
    → isSet ℕ → ((n : ℕ) → isSet (Vec A n))
    → isSet ℕ → isSet A → ((n : ℕ) → isSet (Vec A n))
    → isSet ℕ → isSet A → ((n : ℕ) → isSet (Vec A n))
    → isSet (Member A n xs)
  _ = isSetMember

  _ : isSet (Member Bool 3 (true ∷ false ∷ true ∷ []))
  _ = isSetMember isSetℕ (λ _ → isSetVec isSetℕ isSetℕ isSetBool)
    isSetℕ isSetBool (λ _ → isSetVec isSetℕ isSetℕ isSetBool)
    isSetℕ isSetBool (λ _ → isSetVec isSetℕ isSetℕ isSetBool)

  -- A level parameter and an index at once.
  unquoteDecl isSetIndexed = declareDataIsSet isSetIndexed (quote Indexed)

  _ : ∀ {A : Type ℓ} {n : ℕ} → isSet ℕ → isSet ℕ → isSet (Indexed A n)
  _ = isSetIndexed

  -- An index of unit type.
  unquoteDecl isSetCounted =
    declareDataIsSet' isSetCounted (quote Counted) (quote CountedIsoIW)

  _ : ∀ {u} → isSet Unit → isSet Unit → isSet (Counted u)
  _ = isSetCounted

  -- Above level 2, with indices: the Fording equations are then raised from
  -- one level below the index type's.
  unquoteDecl isGroupoidStar =
    declareDataIsOfHLevel isGroupoidStar 1 (quote Star)

  _ : ∀ {A : Type ℓ} {R : A → A → Type ℓ'} {a c : A}
    → isOfHLevel 3 A → isOfHLevel 3 A
    → isOfHLevel 3 A
    → isOfHLevel 3 A → isOfHLevel 3 A → isOfHLevel 3 A
    → ((a b : A) → isOfHLevel 3 (R a b))
    → isOfHLevel 3 (Star A R a c)
  _ = isGroupoidStar

  unquoteDecl is2GroupoidGrid =
    declareDataIsOfHLevel is2GroupoidGrid 2 (quote Grid)

  _ : isOfHLevel 4 (Grid 1 2)
  _ = is2GroupoidGrid h h h h h h h h
    where
    h : isOfHLevel 4 ℕ
    h = isOfHLevelSuc 3 (isOfHLevelSuc 2 isSetℕ)

  -- Empty types, indexed or not, at each level.
  unquoteDecl isSetZero =
    declareDataIsSet' isSetZero (quote Zero) (quote ZeroIsoIW)

  _ : isSet Zero
  _ = isSetZero

  unquoteDecl isGroupoidZero =
    declareDataIsOfHLevel' isGroupoidZero 1 (quote Zero) (quote ZeroIsoIW)

  _ : isOfHLevel 3 Zero
  _ = isGroupoidZero

  unquoteDecl isSetNever = declareDataIsSet isSetNever (quote Never)

  _ : ∀ {n} → isSet ℕ → isSet (Never n)
  _ = isSetNever

  unquoteDecl isGroupoidNever =
    declareDataIsOfHLevel isGroupoidNever 1 (quote Never)

  _ : ∀ {n} → isOfHLevel 3 ℕ → isOfHLevel 3 (Never n)
  _ = isGroupoidNever

  -- A single constructor whose payload is only the Fording equation.
  unquoteDecl isSetFixed = declareDataIsSet isSetFixed (quote Fixed)

  _ : isSet (Fixed zero)
  _ = isSetFixed isSetℕ

  -- A type-valued index: the obligation asks for the h-level of `Type`, which
  -- is what the Fording equations are stated over, so it cannot be discharged
  -- at level 2 -- but the derived definition itself is well-formed.
  unquoteDecl isSetBig = declareDataIsSet isSetBig (quote Big)

  _ : ∀ {X} → isSet Type → isSet (Big X)
  _ = isSetBig

--------------------------------------------------------------------------------
-- Inside a parameterized module
--------------------------------------------------------------------------------

private
  -- Module parameters, a data parameter, an index drawn from a module
  -- parameter, fields and a recursive domain that mention both kinds of
  -- parameter.
  module Ambient (A : Type ℓ) (B : A → Type) where
    data Over (C : Type) : A → Type ℓ where
      leaf : (a : A) → B a → C → Over C a
      branch : (a : A) → ((b : B a) → Over C a) → Over C a

    unquoteDecl OverShape OverPosition OverIW OverIsoIW =
      declareDataIsoIW' OverShape OverPosition OverIW OverIsoIW (quote Over)

    _ : ∀ {C} {x : Σ[ _ ∈ A ] Unit} → OverShape C x
      ≡ ((Σ[ a ∈ A ] Σ[ _ ∈ B a ] Σ[ _ ∈ C ] Eq._≡_ (a , tt) x)
        ⊎ ((Σ[ a ∈ A ] Eq._≡_ (a , tt) x) ⊎ ⊥))
    _ = refl

    _ : ∀ {C} {x : Σ[ _ ∈ A ] Unit} a (p : Eq._≡_ (a , tt) x)
      → OverPosition C x (inr (inl (a , p)))
      ≡ (Lift ℓ (Σ[ _ ∈ B a ] Unit) ⊎ Lift ℓ ⊥)
    _ = λ _ _ → refl

    unquoteDecl isSetOver = declareDataIsSet isSetOver (quote Over)

    _ : ∀ {C : Type} {a : A}
      → isSet A
      → isSet A → ((a : A) → isSet (B a)) → isSet C
      → isSet A
      → isSet (Over C a)
    _ = isSetOver

  open Ambient Bool (λ _ → ℕ)

  overValue : Over Unit true
  overValue = branch true (λ n → leaf true (suc n) tt)

  _ : roundTrip OverIsoIW overValue ≡ overValue
  _ = refl

  _ : isSet (Over Unit true)
  _ = isSetOver isSetBool isSetBool (λ _ → isSetℕ) isSetUnit isSetBool

  -- The result level is a module parameter.
  module Leveled (D : Type ℓ) where
    data Wide : Type ℓ where
      wide : (D → Wide) → Wide
      narrow : D → Wide

    unquoteDecl WideShape WidePosition WideIW WideIsoIW =
      declareDataIsoIW' WideShape WidePosition WideIW WideIsoIW (quote Wide)

    _ : ∀ {x} → WideShape x ≡ (Ford₀ x ⊎ ((Σ[ _ ∈ D ] Ford₀ x) ⊎ ⊥))
    _ = refl

    _ : ∀ {x} (p : Ford₀ x) → WidePosition x (inl p)
      ≡ (Lift ℓ (Σ[ _ ∈ D ] Unit) ⊎ Lift ℓ ⊥)
    _ = λ _ → refl

    unquoteDecl isSetWide = declareDataIsSet isSetWide (quote Wide)

    _ : isSet D → isSet Wide
    _ = isSetWide

  -- A module whose parameter shadows the data type's own parameter name.
  module Shadow (A : Type) where
    Outer : Type
    Outer = A

    data Twice (A : Type) : Type where
      twice : A → Twice A → Twice A
      once : Outer → Twice A

    unquoteDecl TwiceShape TwicePosition TwiceIW TwiceIsoIW =
      declareDataIsoIW' TwiceShape TwicePosition TwiceIW TwiceIsoIW
        (quote Twice)

    _ : ∀ {A' : Type} {x} → TwiceShape A' x
      ≡ ((Σ[ _ ∈ A' ] Ford₀ x) ⊎ ((Σ[ _ ∈ Outer ] Ford₀ x) ⊎ ⊥))
    _ = refl

  open Shadow ℕ

  twiceValue : Twice Bool
  twiceValue = twice true (twice false (once 3))

  _ : roundTrip TwiceIsoIW twiceValue ≡ twiceValue
  _ = refl

--------------------------------------------------------------------------------
-- Unusual binders
--------------------------------------------------------------------------------

private
  -- An index that is a projection out of a parameter.
  data Proj (P : Σ[ X ∈ Type ] X) : P .fst → Type where
    proj : Proj P (P .snd)
    again : Proj P (P .snd) → Proj P (P .snd)

  unquoteDecl ProjShape ProjPosition ProjIW ProjIsoIW =
    declareDataIsoIW' ProjShape ProjPosition ProjIW ProjIsoIW (quote Proj)

  _ : roundTrip ProjIsoIW (again (proj {P = Bool , true}))
    ≡ again (proj {P = Bool , true})
  _ = refl

  -- A field that lives in a higher universe than the indices, with a later
  -- field depending on it.
  data Large : ℕ → Type₁ where
    large : (X : Type) → X → Large 1
    smaller : {n : ℕ} → Large (suc n) → Large n

  unquoteDecl LargeShape LargePosition LargeIW LargeIsoIW =
    declareDataIsoIW' LargeShape LargePosition LargeIW LargeIsoIW
      (quote Large)

  _ : ∀ {x} → LargeShape x
    ≡ ((Σ[ X ∈ Type ] Σ[ _ ∈ X ] Eq._≡_ (1 , tt) x)
      ⊎ ((Σ[ m ∈ ℕ ] Eq._≡_ (m , tt) x) ⊎ ⊥))
  _ = refl

  _ : roundTrip LargeIsoIW (smaller (large Bool true))
    ≡ smaller (large Bool true)
  _ = refl

  -- Instance and irrelevant parameters, indices and fields are all rejected
  -- rather than supported, so none of them can be tested positively here.
  -- A constructor's binder for an instance parameter is an instance binder
  -- where every other parameter's is hidden, an irrelevant parameter can never
  -- be inferred from the type, and an irrelevant field cannot be stored in a
  -- payload Σ.
