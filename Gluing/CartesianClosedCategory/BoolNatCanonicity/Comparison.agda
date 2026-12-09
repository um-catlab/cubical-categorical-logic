{-

  What the logical relation at a function type unfolds to in the two
  Bool/Nat canonicity proofs for the free cartesian closed category:
  glued along the codomain fibration (Forded) and along dependent sets
  with a chosen reindexing (DependentSet). Every test is by refl, so
  this documents the definitional behaviour of the two styles.

  Both store an index and a path to the nominal index at the outside,
  so changing the index never touches the function underneath.
  - Codomain is a pullback at every node of the type: each
    reindexing introduces a fresh index and an equation.
  - Dependent sets have a path only at the quantifier (the co-Yoneda
    presentation) and at the base types, and substitute strictly in
    between.

-}
{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.BoolNatCanonicity.Comparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (typ)

open import Cubical.Data.Nat
import Cubical.Data.Equality as Eq

open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Base
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Forded

import Gluing.CartesianClosedCategory.BoolNatCanonicity.Forded as Cod
import Gluing.CartesianClosedCategory.BoolNatCanonicity.DependentSet as DSet
open Cod using (OB ; ×⇒QUIVER ; nat ; ＂_＂)

open Section

private
  N N⇒N N⇒N×N : CCCExpr OB
  N = ↑ nat
  N⇒N = N ⇒ N
  N⇒N×N = N⇒N × N

  -- closed terms
  Tm : CCCExpr OB → Type
  Tm = Expr ×⇒QUIVER ⊤

  pr₂ ev : Expr ×⇒QUIVER N⇒N×N N
  pr₂ = π₂ Eq.refl Eq.refl
  ev = eval Eq.refl Eq.refl

  module DependentSets where
    -- For performance reasons, we add a CoYoneda around the universal
    -- quantifier, and use a fiber construction for nats
    Fun : Tm N⇒N → Type
    Fun f =
      Σ[ y ∈ Tm N⇒N ] Σ[ _ ∈ y ≡ f ]
        ((a : Tm N)
        → (Σ[ n ∈ ℕ ] ＂ n ＂ ≡ ⟨ y , a ⟩ Eq.refl ⋆ₑ pr₂)
        → (Σ[ n ∈ ℕ ] ＂ n ＂ ≡ ⟨ y , a ⟩ Eq.refl ⋆ₑ ev))

    _ : ∀ f → typ (DSet.S .F-obᴰ N⇒N .fst f) ≡ Fun f
    _ = λ f → refl

    -- the chosen reindexing only extends the stored path
    _ : ∀ {f g} (e : f ≡ g) ((y , p , h) : Fun f)
      → reindCR (DSet.S .F-obᴰ N⇒N) e (y , p , h) ≡ (y , p ∙ e , h)
    _ = λ e v → refl

  module Codomain where
    -- an argument, as a fibre of the first projection
    Arg : Tm N⇒N → Type
    Arg x = Σ[ fa ∈ (Σ[ _ ∈ Tm N⇒N ] Tm N) ] fa .fst ≡ x

    -- the base type pulled back along k, as a fibre over t
    Pred : Expr ×⇒QUIVER N⇒N×N N → Tm N⇒N×N → Type
    Pred k t =
      Σ[ nt ∈ (Σ[ nt' ∈ (Σ[ _ ∈ ℕ ] Tm N⇒N×N) ]
                ＂ nt' .fst ＂ ≡ nt' .snd ⋆ₑ k) ]
        nt .fst .snd ≡ t

    -- the vertical exponential over (N ⇒ N) × N
    VExp : Type
    VExp = Σ[ t ∈ Tm N⇒N×N ] (Pred pr₂ t → Pred ev t)

    -- ... pulled back along pairing, as a fibre over x
    Res : Tm N⇒N → Type
    Res x =
      Σ[ r ∈ (Σ[ ψfa ∈ (Σ[ _ ∈ VExp ] Σ[ _ ∈ Tm N⇒N ] Tm N) ]
               ψfa .fst .fst ≡ ⟨ ψfa .snd .fst , ψfa .snd .snd ⟩ Eq.refl) ]
        r .fst .snd .fst ≡ x

    -- the total space: non-dependent functions w, pulled back along
    -- the name of the identity so that w is a section. The stored
    -- path w u .snd comes out of the slice exponential's universal
    -- property padded with two refls.
    Fun : Type
    Fun =
      Σ[ wg ∈ (Σ[ _ ∈ (Σ[ x ∈ Tm N⇒N ] (Arg x → Res x)) ] Tm N⇒N) ]
        Path (Σ[ x ∈ Tm N⇒N ] (Arg x → Arg x))
          ( wg .fst .fst
          , λ u → wg .fst .snd u .fst .fst .snd
                , refl ∙ refl ∙ wg .fst .snd u .snd)
          (wg .snd , λ u → u)

    _ : typ (Cod.S .F-obᴰ N⇒N .fst) ≡ Fun
    _ = refl

    -- the projection to the base; there is no reindexing of elements
    _ : (v : Fun) → Cod.S .F-obᴰ N⇒N .snd v ≡ v .fst .snd
    _ = λ v → refl
