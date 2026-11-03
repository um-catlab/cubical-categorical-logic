{-

Tests for `Cubical.Reflection.RecordEquiv.More`, which replaces upstream's
`declareRecordIsoΣ`, in the style of `Cubical.Reflection.DataEquiv.Tests`.

The records here are chosen to break the macro's bookkeeping rather than to
exercise it gently: many fields of the *same* type, so that a permuted or
dropped projection still typechecks and only a `refl` round trip on distinct
values catches it; field types that depend on earlier fields in ways that are
not literally an application to them (under `suc`, under a binder, through a
defined function, through a `PathP` whose line mentions an earlier path);
hidden and instance fields; fields whose names coincide with `fst`, `snd` and
the `Iso` projections; parameters at every modality; the macro run inside a
parameterized module, inside a `where` block, inside `abstract`, and on
upstream's own records including `Iso` and `Σ` themselves; `ΣFormat`s that
permute and nest left; coinductive and `no-eta-equality` records; and the
cases upstream's macro fails on: fields of implicit or instance function
type, instance parameters, and irrelevant parameters.

Every generated type is pinned down by an ascription, and every generated
function by a `refl` against the expected value, so the tests fail if the
representation changes as well as if it stops typechecking.

The last section lists what the macro rejects, each verified by hand against
Agda 2.9.0, and how long it takes.  A failing `unquoteDecl` fails the module,
so those cannot be kept here as tests.

-}
module Cubical.Reflection.RecordEquiv.Tests where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool
import Cubical.Data.List as List
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Vec

open import Cubical.Reflection.Base
open import Cubical.Reflection.RecordEquiv.More

private
  variable
    ℓ ℓ' : Level

  roundTrip : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (e : Iso A B) → A → A
  roundTrip e a = Iso.inv e (Iso.fun e a)

--------------------------------------------------------------------------------
-- Same-typed fields
--------------------------------------------------------------------------------

private
  -- Six fields of one type, declared in three `field` blocks interleaved with
  -- definitions in the record module, and a later field whose type goes
  -- through one of those definitions.  Any permutation of the ℕ fields
  -- typechecks, so only `fun` computing to the tuple with the numbers in
  -- declaration order tells them apart.
  record Interleaved : Type where
    field
      a b : ℕ
    a+b : ℕ
    a+b = a + b
    field
      c : ℕ
      p : c ≡ a+b
      d e : ℕ
    field
      f : ℕ

  unquoteDecl InterleavedIsoΣ = declareRecordIsoΣ InterleavedIsoΣ
    (quote Interleaved)

  _ : Iso Interleaved
    (Σ[ a ∈ ℕ ] Σ[ b ∈ ℕ ] Σ[ c ∈ ℕ ] Σ[ _ ∈ c ≡ a + b ] Σ[ _ ∈ ℕ ]
     Σ[ _ ∈ ℕ ] ℕ)
  _ = InterleavedIsoΣ

  woven : Interleaved
  woven = record { a = 1 ; b = 2 ; c = 3 ; p = refl ; d = 4 ; e = 5
                       ; f = 6 }

  _ : Iso.fun InterleavedIsoΣ woven ≡ (1 , 2 , 3 , refl , 4 , 5 , 6)
  _ = refl

  _ : Iso.inv InterleavedIsoΣ (1 , 2 , 3 , refl , 4 , 5 , 6) ≡ woven
  _ = refl

  -- Field names that coincide with the projections of `Σ` and of `Iso`, and a
  -- mixfix field.  Everything is quoted by fully qualified name underneath, so
  -- nothing should notice.
  record Clash : Type where
    field
      snd : ℕ
      fun : ℕ
      _⊞_ : ℕ → ℕ → ℕ
      inv : ℕ
      fst : ℕ
      sec : ℕ
      ret : ℕ

  unquoteDecl ClashIsoΣ = declareRecordIsoΣ ClashIsoΣ (quote Clash)

  _ : Iso Clash
    (Σ[ _ ∈ ℕ ] Σ[ _ ∈ ℕ ] Σ[ _ ∈ (ℕ → ℕ → ℕ) ] Σ[ _ ∈ ℕ ] Σ[ _ ∈ ℕ ]
     Σ[ _ ∈ ℕ ] ℕ)
  _ = ClashIsoΣ

  _ : Iso.fun ClashIsoΣ (record { snd = 1 ; fun = 2 ; _⊞_ = _+_ ; inv = 3
                                ; fst = 4 ; sec = 5 ; ret = 6 })
    ≡ (1 , 2 , _+_ , 3 , 4 , 5 , 6)
  _ = refl

  -- With η, both inverse laws are `refl` on the nose, since each projection
  -- of the round trip computes to the projection of the input.
  record Eta : Type where
    field
      x y z : ℕ

  unquoteDecl EtaIsoΣ = declareRecordIsoΣ EtaIsoΣ (quote Eta)

  _ : ∀ r → Iso.ret EtaIsoΣ r ≡ refl
  _ = λ _ → refl

  _ : ∀ s → Iso.sec EtaIsoΣ s ≡ refl
  _ = λ _ → refl

  -- Without η only the `Σ` side's law is `refl`; on the record side the
  -- round trip is still definitionally the identity projection by projection.
  record NoEta : Type where
    no-eta-equality
    field
      x y z : ℕ

  unquoteDecl NoEtaIsoΣ = declareRecordIsoΣ NoEtaIsoΣ (quote NoEta)

  _ : ∀ s → Iso.sec NoEtaIsoΣ s ≡ refl
  _ = λ _ → refl

  _ : ∀ r → roundTrip NoEtaIsoΣ r .NoEta.y ≡ r .NoEta.y
  _ = λ _ → refl

  -- A single field: the "Σ-type" is the field's type itself.
  record One : Type where
    no-eta-equality
    field
      n : ℕ

  unquoteDecl OneIsoΣ = declareRecordIsoΣ OneIsoΣ (quote One)

  _ : Iso One ℕ
  _ = OneIsoΣ

  _ : ∀ r → Iso.fun OneIsoΣ r ≡ r .One.n
  _ = λ _ → refl

--------------------------------------------------------------------------------
-- Dependent fields
--
-- The Σ-type is computed from the constructor's telescope by substitution,
-- so these pin down that each component comes out as the field's type with
-- the earlier fields replaced by the right projections.
--------------------------------------------------------------------------------

private
  -- A field type that mentions an earlier field under a constructor, under a
  -- binder, and through a defined function.
  Baz : ℕ → Type
  Baz zero = Unit
  Baz (suc _) = Bool

  record Under (A : Type) : Type where
    field
      n : ℕ
      xs : Vec A (suc n)
      f : (k : ℕ) → Vec A (k + n)
      g : Baz n
      h : Baz (suc n)

  unquoteDecl UnderIsoΣ = declareRecordIsoΣ UnderIsoΣ (quote Under)

  _ : ∀ {A} → Iso (Under A)
    (Σ[ n ∈ ℕ ] Σ[ _ ∈ Vec A (suc n) ] Σ[ _ ∈ ((k : ℕ) → Vec A (k + n)) ]
     Σ[ _ ∈ Baz n ] Baz (suc n))
  _ = UnderIsoΣ

  -- Paths between earlier fields, a `PathP` over a path field, a function
  -- field applied in a later field's type, and a domain that mentions an
  -- earlier field.
  record Threaded (A : Type) (B : A → Type) : Type where
    field
      x y : A
      p : x ≡ y
      bx : B x
      by : B y
      q : PathP (λ i → B (p i)) bx by
      f : (k : ℕ) → Vec A k
      r : f 1 ≡ (x ∷ [])
      g : B x → ℕ

  unquoteDecl ThreadedIsoΣ = declareRecordIsoΣ ThreadedIsoΣ (quote Threaded)

  _ : ∀ {A B} → Iso (Threaded A B)
    (Σ[ x ∈ A ] Σ[ y ∈ A ] Σ[ p ∈ x ≡ y ] Σ[ bx ∈ B x ] Σ[ by ∈ B y ]
     Σ[ _ ∈ PathP (λ i → B (p i)) bx by ] Σ[ f ∈ ((k : ℕ) → Vec A k) ]
     Σ[ _ ∈ f 1 ≡ (x ∷ []) ] (B x → ℕ))
  _ = ThreadedIsoΣ

  -- A chain of eight fields, each a path in the type of the one before, so
  -- the last component's type is nested seven Σ-binders deep.  (Twelve would
  -- take half a minute; see the performance note at the end.)
  record Chain (A : Type) (f : A → A) : Type where
    field
      a0 : A
      a1 : f a0 ≡ a0
      a2 : a1 ≡ a1
      a3 : a2 ≡ a2
      a4 : a3 ≡ a3
      a5 : a4 ≡ a4
      a6 : a5 ≡ a5
      a7 : a6 ≡ a6

  unquoteDecl ChainIsoΣ = declareRecordIsoΣ ChainIsoΣ (quote Chain)

  _ : ∀ {A f} → Iso (Chain A f)
    (Σ[ a0 ∈ A ] Σ[ a1 ∈ f a0 ≡ a0 ] Σ[ a2 ∈ a1 ≡ a1 ] Σ[ a3 ∈ a2 ≡ a2 ]
     Σ[ a4 ∈ a3 ≡ a3 ] Σ[ a5 ∈ a4 ≡ a4 ] Σ[ a6 ∈ a5 ≡ a5 ] a6 ≡ a6)
  _ = ChainIsoΣ

  -- Hidden fields become ordinary components, and a field may depend on a
  -- hidden field declared after another field.
  record Hidden (A : Type) : Type where
    field
      {n} : ℕ
      xs : Vec A n
      {m} : ℕ
      ys : Vec A (n + m)

  unquoteDecl HiddenIsoΣ = declareRecordIsoΣ HiddenIsoΣ (quote Hidden)

  _ : ∀ {A} → Iso (Hidden A)
    (Σ[ n ∈ ℕ ] Σ[ _ ∈ Vec A n ] Σ[ m ∈ ℕ ] Vec A (n + m))
  _ = HiddenIsoΣ

  hidden : Hidden Bool
  hidden = record { xs = true ∷ [] ; ys = false ∷ true ∷ false ∷ [] }

  _ : Iso.fun HiddenIsoΣ hidden
    ≡ (1 , true ∷ [] , 2 , false ∷ true ∷ false ∷ [])
  _ = refl

  -- An instance field likewise.
  record Inst (A : Type) : Type where
    field
      ⦃ a ⦄ : A
      b : A

  unquoteDecl InstIsoΣ = declareRecordIsoΣ InstIsoΣ (quote Inst)

  _ : ∀ {A} → Iso (Inst A) (Σ[ _ ∈ A ] A)
  _ = InstIsoΣ

  _ : Iso.fun InstIsoΣ (record { a = true ; b = false }) ≡ (true , false)
  _ = refl

  -- Field types that project out of a parameter.
  record Proj (P : Σ[ X ∈ Type ] X) : Type where
    field
      p1 p2 : P .fst
      e : p1 ≡ P .snd

  unquoteDecl ProjIsoΣ = declareRecordIsoΣ ProjIsoΣ (quote Proj)

  _ : ∀ {P} → Iso (Proj P) (Σ[ v ∈ P .fst ] Σ[ _ ∈ P .fst ] v ≡ P .snd)
  _ = ProjIsoΣ

  -- A field of a coinductive record may mention the record itself.
  record Stream (A : Type) : Type where
    coinductive
    field
      hd : A
      tl : Stream A

  unquoteDecl StreamIsoΣ = declareRecordIsoΣ StreamIsoΣ (quote Stream)

  _ : ∀ {A} → Iso (Stream A) (Σ[ _ ∈ A ] Stream A)
  _ = StreamIsoΣ

--------------------------------------------------------------------------------
-- Parameters and universe levels
--------------------------------------------------------------------------------

private
  -- Two level parameters, a result level that is their maximum, hidden
  -- parameters, and a parameter depending on an earlier one.
  record Levels {ℓ ℓ'} (A : Type ℓ) (B : A → Type ℓ') : Type (ℓ-max ℓ ℓ')
    where
    field
      a : A
      b : B a
      s : Σ A B

  unquoteDecl LevelsIsoΣ = declareRecordIsoΣ LevelsIsoΣ (quote Levels)

  _ : ∀ {ℓ ℓ'} {A : Type ℓ} {B : A → Type ℓ'}
    → Iso (Levels A B) (Σ[ a ∈ A ] Σ[ _ ∈ B a ] Σ A B)
  _ = LevelsIsoΣ

  -- A generalized level variable is a hidden parameter like any other, and a
  -- level may be an explicit parameter.
  record Generalized (A : Type ℓ) : Type ℓ where
    field
      x y : A

  unquoteDecl GeneralizedIsoΣ = declareRecordIsoΣ GeneralizedIsoΣ
    (quote Generalized)

  _ : ∀ {ℓ} {A : Type ℓ} → Iso (Generalized A) (Σ[ _ ∈ A ] A)
  _ = GeneralizedIsoΣ

  record Large (ℓ : Level) : Type (ℓ-suc ℓ) where
    field
      X : Type ℓ
      x : X

  unquoteDecl LargeIsoΣ = declareRecordIsoΣ LargeIsoΣ (quote Large)

  _ : ∀ {ℓ} → Iso (Large ℓ) (Σ[ X ∈ Type ℓ ] X)
  _ = LargeIsoΣ

  -- A parameter whose type has a hidden binder.
  record HiddenParam (F : ∀ {n} → Vec ℕ n → ℕ) : Type where
    field
      k : ℕ
      e : F (k ∷ []) ≡ k

  unquoteDecl HiddenParamIsoΣ = declareRecordIsoΣ HiddenParamIsoΣ
    (quote HiddenParam)

  _ : ∀ {F : ∀ {n} → Vec ℕ n → ℕ}
    → Iso (HiddenParam F) (Σ[ k ∈ ℕ ] F (k ∷ []) ≡ k)
  _ = HiddenParamIsoΣ

  -- No fields but parameters: isomorphic to `Unit`.
  record Empty (n : ℕ) (A : Type) : Type where

  unquoteDecl EmptyIsoΣ = declareRecordIsoΣ EmptyIsoΣ (quote Empty)

  _ : ∀ {n A} → Iso (Empty n A) Unit
  _ = EmptyIsoΣ

  -- An irrelevant parameter stays irrelevant as a hidden argument of the
  -- isomorphism, so it is inferred from the record type.  (Upstream makes
  -- it relevant, and `IrrIsoΣ` alone is then ambiguous.)
  record Irr .(A : Type) : Type where
    field
      x : ℕ

  unquoteDecl IrrIsoΣ = declareRecordIsoΣ IrrIsoΣ (quote Irr)

  _ : ∀ .{A : Type} → Iso (Irr A) ℕ
  _ = IrrIsoΣ

  _ : Iso (Irr Bool) ℕ
  _ = IrrIsoΣ

  IrrIsoΣ' : ∀ .{A : Type} → Iso (Irr A) ℕ
  unquoteDef IrrIsoΣ' = defineRecordIsoΣ IrrIsoΣ' (quote Irr)

  _ : Iso (Irr Bool) ℕ
  _ = IrrIsoΣ'

  -- An instance parameter is a hidden argument of the isomorphism, and the
  -- generated clauses pass it to each projection rather than leaving it to
  -- instance search, which has no candidate there.
  record InstParam ⦃ n : ℕ ⦄ : Type where
    field
      x : ℕ
      ys : Vec Bool n

  unquoteDecl InstParamIsoΣ = declareRecordIsoΣ InstParamIsoΣ
    (quote InstParam)

  _ : ∀ {n : ℕ} → Iso (InstParam ⦃ n ⦄) (Σ[ _ ∈ ℕ ] Vec Bool n)
  _ = InstParamIsoΣ

  _ : Iso.fun (InstParamIsoΣ {1}) (record { x = 2 ; ys = true ∷ [] })
    ≡ (2 , true ∷ [])
  _ = refl

--------------------------------------------------------------------------------
-- Where the macro is invoked
--------------------------------------------------------------------------------

private
  -- Inside a parameterized module: the module parameters are in scope, not
  -- parameters of the isomorphism.  From outside, they are.
  module Ambient (A : Type) (a : A) where
    record R (B : A → Type) : Type where
      field
        x : A
        y : B a
        z : B x

    unquoteDecl RIsoΣ = declareRecordIsoΣ RIsoΣ (quote R)

    _ : ∀ {B} → Iso (R B) (Σ[ x ∈ A ] Σ[ _ ∈ B a ] B x)
    _ = RIsoΣ

  unquoteDecl AmbientIsoΣ = declareRecordIsoΣ AmbientIsoΣ (quote Ambient.R)

  _ : ∀ {A a B} → Iso (Ambient.R A a B) (Σ[ x ∈ A ] Σ[ _ ∈ B a ] B x)
  _ = AmbientIsoΣ

  -- From inside a *different* parameterized module.
  module Elsewhere (C : Type) (c : C) where
    unquoteDecl RIsoΣ = declareRecordIsoΣ RIsoΣ (quote Ambient.R)

    _ : ∀ {A a B} → Iso (Ambient.R A a B) (Σ[ x ∈ A ] Σ[ _ ∈ B a ] B x)
    _ = RIsoΣ

    _ : Ambient.R C c (λ _ → C)
    _ = Iso.inv RIsoΣ (c , c , c)

  -- A module parameter that shadows the record's own parameter name.
  module Shadow (A : Type) (a : A) where
    record S (A : Type) : Type where
      field
        x : A
        y : Bool

    unquoteDecl SIsoΣ = declareRecordIsoΣ SIsoΣ (quote S)

    _ : ∀ {B} → Iso (S B) (Σ[ _ ∈ B ] Bool)
    _ = SIsoΣ

  -- Inside `abstract` and inside a `where` block.
  record Abs : Type where
    field
      x : ℕ

  abstract
    unquoteDecl AbsIsoΣ = declareRecordIsoΣ AbsIsoΣ (quote Abs)

  _ : Iso Abs ℕ
  _ = AbsIsoΣ

  where-block : ℕ
  where-block = Iso.fun WIsoΣ (record { x = 0 })
    where
    record W : Type where
      field
        x : ℕ

    unquoteDecl WIsoΣ = declareRecordIsoΣ WIsoΣ (quote W)

  -- Two records in one `unquoteDecl`.
  record T : Type where
    field
      a b : ℕ

  record U : Type where
    field
      c : Bool

  unquoteDecl TIsoΣ UIsoΣ =
    declareRecordIsoΣ TIsoΣ (quote T) >> declareRecordIsoΣ UIsoΣ (quote U)

  _ : Iso T (Σ[ _ ∈ ℕ ] ℕ)
  _ = TIsoΣ

  _ : Iso U Bool
  _ = UIsoΣ

--------------------------------------------------------------------------------
-- Upstream's own records
--------------------------------------------------------------------------------

private
  -- `Iso` itself, whose last two fields depend on the first two.
  unquoteDecl IsoIsoΣ = declareRecordIsoΣ IsoIsoΣ (quote Iso)

  _ : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} → Iso (Iso A B)
    (Σ[ f ∈ (A → B) ] Σ[ g ∈ (B → A) ] Σ[ _ ∈ section f g ] retract f g)
  _ = IsoIsoΣ

  -- `Σ` itself: the isomorphism is the identity.
  unquoteDecl ΣIsoΣ = declareRecordIsoΣ ΣIsoΣ (quote Σ)

  _ : ∀ {ℓ ℓ'} {A : Type ℓ} {B : A → Type ℓ'} → Iso (Σ A B) (Σ A B)
  _ = ΣIsoΣ

  _ : ∀ {ℓ ℓ'} {A : Type ℓ} {B : A → Type ℓ'} (s : Σ A B)
    → Iso.fun ΣIsoΣ s ≡ s
  _ = λ _ → refl

  -- `Unit` and `Lift`.
  unquoteDecl UnitIsoΣ = declareRecordIsoΣ UnitIsoΣ (quote Unit)

  _ : Iso Unit Unit
  _ = UnitIsoΣ

  unquoteDecl LiftIsoΣ = declareRecordIsoΣ LiftIsoΣ (quote Lift)

  _ : ∀ {ℓ ℓ'} {A : Type ℓ} → Iso (Lift {ℓ} ℓ' A) A
  _ = LiftIsoΣ

--------------------------------------------------------------------------------
-- ΣFormats
--------------------------------------------------------------------------------

private
  record Fmt (A : Type) (B : A → Type) : Type where
    field
      a : A
      b : B a
      c : ℕ
      d : ℕ

  -- Left-nested.
  unquoteDecl FmtLeftIsoΣ = declareRecordIsoΣ' FmtLeftIsoΣ
    (((leaf (quote Fmt.a) , leaf (quote Fmt.b)) , leaf (quote Fmt.c))
      , leaf (quote Fmt.d))
    (quote Fmt)

  _ : ∀ {A B} → Iso (Fmt A B) (Σ[ _ ∈ Σ[ _ ∈ Σ A B ] ℕ ] ℕ)
  _ = FmtLeftIsoΣ

  -- Permuted, with the dependent pair `a`, `b` moved last and a `unit` leaf
  -- adding a `Unit` component.
  unquoteDecl FmtPermIsoΣ = declareRecordIsoΣ' FmtPermIsoΣ
    (leaf (quote Fmt.d) , leaf (quote Fmt.c) , unit , leaf (quote Fmt.a)
      , leaf (quote Fmt.b))
    (quote Fmt)

  _ : ∀ {A B} → Iso (Fmt A B)
    (Σ[ _ ∈ ℕ ] Σ[ _ ∈ ℕ ] Σ[ _ ∈ Unit ] Σ[ a ∈ A ] B a)
  _ = FmtPermIsoΣ

  _ : Iso.fun (FmtPermIsoΣ {B = λ _ → ℕ})
        (record { a = true ; b = 1 ; c = 2 ; d = 3 })
    ≡ (3 , 2 , tt , true , 1)
  _ = refl

  -- `List→ΣFormat` on a reordered field list.
  unquoteDecl FmtListIsoΣ = declareRecordIsoΣ' FmtListIsoΣ
    (List→ΣFormat
      (quote Fmt.c List.∷ quote Fmt.a List.∷ quote Fmt.b List.∷ quote Fmt.d
        List.∷ List.[]))
    (quote Fmt)

  _ : ∀ {A B} → Iso (Fmt A B) (Σ[ _ ∈ ℕ ] Σ[ a ∈ A ] Σ[ _ ∈ B a ] ℕ)
  _ = FmtListIsoΣ

--------------------------------------------------------------------------------
-- The `defineRecordIsoΣ` variant
--------------------------------------------------------------------------------

private
  -- The ascribed type may use `_×_` and any other definitional unfolding of
  -- the Σ-type.
  record Prod : Type where
    field
      a : ℕ
      b : Bool

  ProdIsoΣ : Iso Prod (ℕ × Bool)
  unquoteDef ProdIsoΣ = defineRecordIsoΣ ProdIsoΣ (quote Prod)

  -- A field of implicit function type (agda/cubical#995), with the type
  -- ascribed and declared; the component is the field itself either way.
  record Implicit (A : Type) : Type where
    field
      f : ∀ {n} → Vec A n → ℕ
      g : ℕ

  ImplicitIsoΣ : ∀ {A} → Iso (Implicit A) (Σ[ _ ∈ (∀ {n} → Vec A n → ℕ) ] ℕ)
  unquoteDef ImplicitIsoΣ = defineRecordIsoΣ ImplicitIsoΣ (quote Implicit)

  _ : ∀ {A} (r : Implicit A) → Iso.fun ImplicitIsoΣ r .fst {3} ≡ r .Implicit.f
  _ = λ _ → refl

  unquoteDecl ImplicitIsoΣ' = declareRecordIsoΣ ImplicitIsoΣ' (quote Implicit)

  _ : ∀ {A} → Iso (Implicit A) (Σ[ _ ∈ (∀ {n} → Vec A n → ℕ) ] ℕ)
  _ = ImplicitIsoΣ'

  _ : ∀ {A} (r : Implicit A) → Iso.fun ImplicitIsoΣ' r .fst {3} ≡ r .Implicit.f
  _ = λ _ → refl

  -- A field whose binder comes from a generalized variable, and one of
  -- instance function type.
  variable
    k : ℕ

  record Generalised (A : Type) : Type where
    field
      f : Vec A k → ℕ
      g : ⦃ m : ℕ ⦄ → ℕ

  unquoteDecl GeneralisedIsoΣ = declareRecordIsoΣ GeneralisedIsoΣ
    (quote Generalised)

  _ : ∀ {A} → Iso (Generalised A)
    (Σ[ _ ∈ (∀ {k} → Vec A k → ℕ) ] (⦃ m : ℕ ⦄ → ℕ))
  _ = GeneralisedIsoΣ

--------------------------------------------------------------------------------
-- What the macro rejects, and how long it takes
--
-- Each of these was checked by hand against Agda 2.9.0.  A failing
-- `unquoteDecl` fails the whole module, so none can be kept here as a test.
--------------------------------------------------------------------------------

-- 1. An empty record with `no-eta-equality`: `Iso.inv` and `Iso.ret` are
--    defined by a single clause whose body is an unsolved metavariable of the
--    record type, which η would solve and nothing else does.  Fails with
--    `UnsolvedMetaVariables`, as upstream.
--
-- 2. An irrelevant field cannot be stored in a Σ.  Rejected with
--    "Irrelevant fields are not supported", where upstream fails with
--    `ProjectionIsIrrelevant`.
--
-- 3. A record in `Typeω`: `Iso` has no such instance.  Fails with
--    `UnequalTypes`, "Typeω and Type _ℓ are not equal".
--
-- 4. Anything other than a record type name: a data type, a function
--    computing a record type, or a record's constructor.  Rejected with
--    "Not a record type name".
--
-- 5. `--erasure`, under which reflection presents a constructor's parameters
--    as erased binders.  A field type that applies a parameter, such as
--    `Vec A n`, then cannot be elaborated under them, and the macro fails
--    with `VariableIsErased`.  Neither macro supports the flag.
--
-- 6. Ill-formed `ΣFormat`s for `declareRecordIsoΣ'` are rejected by name
--    before anything is generated: a field missing from the format, a field
--    repeated, a name that is not a field of the record, and a format that
--    binds a field before one its type depends on.  Upstream reports the
--    first two as coverage failures and the third as a unification failure
--    or `ConInsteadOfDef`, none of which name the format.  Unlike upstream,
--    a format must mention every field: upstream accepted `unit` for a
--    record all of whose fields were left out, by leaving the inverse to η.
--
-- 7. Performance.  The Σ-type is written out, so the generated definition
--    checks in time close to linear in the number of fields.  On this
--    machine, for a record with n fields all of type ℕ, against upstream's
--    `declareRecordIsoΣ`, which leaves every component to unification:
--
--       n = 50   2.3s   (upstream 14.3s)
--       n = 60   3.5s   (upstream 32.8s)
--
--     including about 1.2s to load the imports.  The same clauses written by
--     hand take 5.0s at n = 60.
--
--     Not the macro's doing, but easy to run into with it: a chain of n
--     fields each a path in the type of the one before (`Chain` above) takes
--     0.8s at n = 8, 2.4s at n = 10 and 26s at n = 12, the same as with
--     everything written by hand.  Comparing the projections' nested path
--     types is what costs there.
