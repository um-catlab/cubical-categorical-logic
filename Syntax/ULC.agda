module Syntax.ULC where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Fin
open import Cubical.Reflection.DataEquiv

record Sig ℓ : Type (ℓ-suc ℓ) where
  field
    fun-symbol : Type ℓ
    arity : fun-symbol → ℕ
    isSetFunSymbol : isSet fun-symbol
open Sig
Var = Fin

data Tm {ℓ}(Σ : Sig ℓ)(Γ : ℕ) : Type ℓ where
  var : Var Γ → Tm Σ Γ
  app : (f : Σ .fun-symbol)
      → (Var (Σ .arity f) → Tm Σ Γ)
      → Tm Σ Γ

unquoteDecl TmShape TmPosition TmIW TmIsoIW =
  declareDataIsoIW' TmShape TmPosition TmIW TmIsoIW (quote Tm)

unquoteDecl isSetTmIW = declareDataIsSet' isSetTmIW (quote Tm) (quote TmIsoIW)

module isSetTmProof {ℓ} (Σ : Sig ℓ) (Γ : ℕ) where
  isSetTm : isSet (Tm Σ Γ)
  isSetTm = isSetTmIW (isSetFin {k = Γ}) (Σ .isSetFunSymbol)
