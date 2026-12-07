-- Parameterized unary CBPV syntax with finite additives and algebraic effects.
{-# OPTIONS --lossy-unification --prop #-}
module Cubical.Categories.Displayed.CBPV.Unary.Instances.Free.ModelEnriched.Additive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.Dependent
open import Cubical.Foundations.HLevels.More
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.More
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Prop

open import Cubical.Algebra.Theory.Base

open import Cubical.Categories.Category hiding (isIso)
open import Cubical.Categories.Functor
open import Cubical.Categories.Functors.More
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.TotalCategory hiding (elim)
open import Cubical.Categories.Instances.WalkingArrow
  renaming (WalkingArrow to KIND; Vertex to Kind; l to 𝒱; r to 𝒞; ≤Vertex to ≤Kind)
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Presheaf
open import Cubical.Categories.Presheaf.More
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Functor.More
open import Cubical.Categories.Displayed.Section renaming (Section to DisplayedSection)
open import Cubical.Categories.Displayed.Instances.Opposite
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.Cartesian
open import Cubical.Categories.Displayed.Instances.Reindex.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration.Displayed
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Additive
open import Cubical.Categories.Displayed.CBPV.Unary.Enrichment.Model

private
  variable
    ℓ ℓ' ℓᴰ ℓᴰ' ℓD ℓD' ℓCᴰ ℓCᴰ' ℓO ℓA ℓE ℓEA : Level

open Category
open Categoryᴰ
open UniversalElement
open PshHom
open isIsoOver
open DisplayedSection

module CBPV (T : Theory ℓO ℓA ℓE ℓEA) (BaseTy : Kind → Type ℓ) where
  open Theory T
  data Ob : Kind → Type ℓ where
    gen : ∀ {k} → BaseTy k → Ob k
    [F] : Ob 𝒱 → Ob 𝒞
    [U] : Ob 𝒞 → Ob 𝒱
    [1] [0] : Ob 𝒱
    _[×]_ _[+]_ : Ob 𝒱 → Ob 𝒱 → Ob 𝒱
    [⊤] : Ob 𝒞
    _[&]_ : Ob 𝒞 → Ob 𝒞 → Ob 𝒞

  VTy = Ob 𝒱
  CTy = Ob 𝒞

  module Terms (Fun : ∀ {k₁ k₂} → ≤Kind k₁ k₂ → Ob k₁ → Ob k₂ → Type ℓ') where
    private
      variable
        k k₁ k₂ : Kind
        Γ Δ Θ Ξ : Ob k
        A A₁ A₂ : VTy
        B B₁ B₂ : CTy
        k≤ k≤' k≤'' : ≤Kind k₁ k₂

    data Tm : (p : ≤Kind k₁ k₂) → Ob k₁ → Ob k₂
      → Type
          (ℓ-max (ℓ-max (ℓ-max ℓ ℓ') (ℓ-max ℓO ℓA))
            (ℓ-max ℓE ℓEA)) where
      gen : Fun k≤ Γ Δ → Tm k≤ Γ Δ
      idS : Tm (≤V-refl k) Γ Γ
      seqS : Tm k≤ Γ Δ → Tm k≤' Δ Θ → Tm (≤V-trans k≤ k≤') Γ Θ
      IdLS : (f : Tm k≤ Γ Δ) → seqS idS f ≡ f
      IdRS : (f : Tm k≤ Γ Δ) → seqS f idS ≡ f
      AssocS : (f : Tm k≤ Γ Δ) (g : Tm k≤' Δ Θ)
        (h : Tm k≤'' Θ Ξ) → seqS (seqS f g) h ≡ seqS f (seqS g h)
      isSetTm : isSet (Tm k≤ Γ Δ)

      -- Multiplicative sturcture
      [ret] : Tm _ A ([F] A)
      [bind] : Tm _ A B → Tm _ ([F] A) B
      [Fβ] : (M : Tm _ A B) → seqS [ret] ([bind] M) ≡ M
      [Fη] : (K : Tm _ ([F] A) B) → K ≡ [bind] (seqS [ret] K)
      [force] : Tm _ ([U] B) B
      [thunk] : Tm _ Γ B → Tm {k₁ = 𝒱} _ Γ ([U] B)
      [Uβ] : (M : Tm _ A B) → seqS ([thunk] M) [force] ≡ M
      [Uη] : (V : Tm _ Γ ([U] B)) → V ≡ [thunk] (seqS V [force])

      -- Additive sturcture

      -- value products
      [1I] : Tm _ A [1]
      [1η] : (V : Tm _ A [1]) → V ≡ [1I]
      [×I] : Tm _ A A₁ → Tm _ A A₂ → Tm _ A (A₁ [×] A₂)
      [×π1] : Tm _ (A₁ [×] A₂) A₁
      [×π2] : Tm _ (A₁ [×] A₂) A₂
      [×β1] : (V₁ : Tm _ A A₁) (V₂ : Tm _ A A₂) → seqS ([×I] V₁ V₂) [×π1] ≡ V₁
      [×β2] : (V₁ : Tm _ A A₁) (V₂ : Tm _ A A₂) → seqS ([×I] V₁ V₂) [×π2] ≡ V₂
      [×η] : (V : Tm _ A (A₁ [×] A₂)) →
        V ≡ [×I] (seqS V [×π1]) (seqS V [×π2])

      -- value coproducts
      [0E] : Tm {k₁ = 𝒱} k≤ [0] Γ
      [0η] : (V : Tm {k₁ = 𝒱} k≤ [0] Γ) → V ≡ [0E]
      [+I1] : Tm _ A₁ (A₁ [+] A₂)
      [+I2] : Tm _ A₂ (A₁ [+] A₂)
      [+E] : Tm {k₁ = 𝒱} k≤ A₁ Γ → Tm {k₁ = 𝒱} k≤ A₂ Γ →
        Tm {k₁ = 𝒱} k≤ (A₁ [+] A₂) Γ
      [+β1] : (f : Tm {k₁ = 𝒱} k≤ A₁ Γ) (g : Tm {k₁ = 𝒱} k≤ A₂ Γ) →
        seqS [+I1] ([+E] f g) ≡ f
      [+β2] : (f : Tm {k₁ = 𝒱} k≤ A₁ Γ) (g : Tm {k₁ = 𝒱} k≤ A₂ Γ) →
        seqS [+I2] ([+E] f g) ≡ g
      [+η] : (f : Tm {k₁ = 𝒱} k≤ (A₁ [+] A₂) Γ) →
        f ≡ [+E] (seqS [+I1] f) (seqS [+I2] f)

      -- computation products
      [⊤I] : Tm (≤V-r-⊤ k) Γ [⊤]
      [⊤η] : (M : Tm (≤V-r-⊤ k) Γ [⊤]) → M ≡ [⊤I]
      [&I] : Tm (≤V-r-⊤ k) Γ B₁ → Tm (≤V-r-⊤ k) Γ B₂ →
        Tm (≤V-r-⊤ k) Γ (B₁ [&] B₂)
      [&π1] : Tm _ (B₁ [&] B₂) B₁
      [&π2] : Tm _ (B₁ [&] B₂) B₂
      [&β1] : (M₁ : Tm (≤V-r-⊤ k) Γ B₁) (M₂ : Tm (≤V-r-⊤ k) Γ B₂) →
        seqS ([&I] M₁ M₂) [&π1] ≡ M₁
      [&β2] : (M₁ : Tm (≤V-r-⊤ k) Γ B₁) (M₂ : Tm (≤V-r-⊤ k) Γ B₂) →
        seqS ([&I] M₁ M₂) [&π2] ≡ M₂
      [&η] : (M : Tm (≤V-r-⊤ k) Γ (B₁ [&] B₂)) →
        M ≡ [&I] (seqS M [&π1]) (seqS M [&π2])

      -- Algebraic operations
      [op] : (op : Op) → (Arity op → Tm _ A B) → Tm _ A B

      -- Equations of the theory. The auxiliary free-algebra constructor
      -- keeps all recursive occurrences of Tm strictly positive.
      [freeAlg] : ∀ e → |FreeAlgebra| (EqArity e)
        → (EqArity e → Tm _ A B) → Tm _ A B
      [freeAlgEqn] : ∀ e (γ : EqArity e → Tm _ A B)
        → [freeAlg] e (lhs e) γ ≡ [freeAlg] e (rhs e) γ
      [freeAlg-var] : ∀ e v (γ : EqArity e → Tm _ A B)
        → γ v ≡ [freeAlg] e (S.var v) γ
      [freeAlg-op] : ∀ e op γ (γ' : EqArity e → Tm _ A B)
        → [op] op (λ v → [freeAlg] e (γ v) γ')
          ≡ [freeAlg] e (S.app op γ) γ'

      [op-homL] : (V : Tm _ A A₁) (op : Op) (γ : Arity op → Tm _ A₁ B)
        → seqS V ([op] op γ) ≡ [op] op (λ v → seqS V (γ v))
      [op-homR] : (op : Op) (γ : Arity op → Tm _ A B) (S : Tm _ B B₁)
        → seqS ([op] op γ) S ≡ [op] op (λ v → seqS (γ v) S)

    CBPV : CBPVCat ℓ
      (ℓ-max (ℓ-max (ℓ-max ℓ ℓ') (ℓ-max ℓO ℓA))
        (ℓ-max ℓE ℓEA))
    CBPV .ob[_] = Ob
    CBPV .Hom[_][_,_] p = Tm (p .Prop→Type.pf)
    CBPV .idᴰ = idS
    CBPV ._⋆ᴰ_ = seqS
    CBPV .⋆IdLᴰ = IdLS
    CBPV .⋆IdRᴰ = IdRS
    CBPV .⋆Assocᴰ = AssocS
    CBPV .isSetHomᴰ = isSetTm

    module C = Fibers CBPV

    module Cop = Fibers (CBPV ^opᴰ)

    value-terminalⱽ : Terminalⱽ CBPV 𝒱
    value-terminalⱽ = UniversalElementⱽ'.REPRⱽ ue
      where
      ue : UniversalElementⱽ' CBPV 𝒱 UnitPshᴰ
      ue .UniversalElementⱽ'.vertexⱽ = [1]
      ue .UniversalElementⱽ'.elementⱽ = tt
      ue .UniversalElementⱽ'.universalⱽ (𝒱 , A , f) .fst _ = [1I]
      ue .UniversalElementⱽ'.universalⱽ (𝒱 , A , f) .snd .fst _ = refl
      ue .UniversalElementⱽ'.universalⱽ (𝒱 , A , f) .snd .snd V = sym ([1η] V)

    value-productⱽ : ∀ A₁ A₂ → BinProductⱽ CBPV A₁ A₂
    value-productⱽ A₁ A₂ = UniversalElementⱽ'.REPRⱽ ue
      where
      ue : UniversalElementⱽ' CBPV 𝒱 (BinProductⱽSpec CBPV A₁ A₂)
      ue .UniversalElementⱽ'.vertexⱽ = A₁ [×] A₂
      ue .UniversalElementⱽ'.elementⱽ = [×π1] , [×π2]
      ue .UniversalElementⱽ'.universalⱽ (𝒱 , A , f) .fst V =
        [×I] (V .fst) (V .snd)
      ue .UniversalElementⱽ'.universalⱽ (𝒱 , A , f) .snd .fst V =
        ΣPathP
          ( C.rectifyOut {e' = refl}
              (C.reind-filler⁻ _ ∙ C.≡in {pth = refl} ([×β1] (V .fst) (V .snd)))
          , C.rectifyOut {e' = refl}
              (C.reind-filler⁻ _
              ∙ C.≡in {pth = refl} ([×β2] (V .fst) (V .snd))))
      ue .UniversalElementⱽ'.universalⱽ (𝒱 , A , f) .snd .snd V =
        cong₂ [×I]
          (C.rectifyOut {e' = refl} (C.reind-filler⁻ _))
          (C.rectifyOut {e' = refl} (C.reind-filler⁻ _))
        ∙ sym ([×η] V)

    value-initialⱽ : Initialⱽ CBPV 𝒱
    value-initialⱽ = UniversalElementⱽ'.REPRⱽ ue
      where
      ue : UniversalElementⱽ' (CBPV ^opᴰ) 𝒱 UnitPshᴰ
      ue .UniversalElementⱽ'.vertexⱽ = [0]
      ue .UniversalElementⱽ'.elementⱽ = tt
      ue .UniversalElementⱽ'.universalⱽ (k , A , f) .fst _ = [0E]
      ue .UniversalElementⱽ'.universalⱽ (k , A , f) .snd .fst _ = refl
      ue .UniversalElementⱽ'.universalⱽ (k , A , f) .snd .snd V = sym ([0η] V)

    value-coproductⱽ : ∀ A₁ A₂ → BinCoProductⱽ CBPV A₁ A₂
    value-coproductⱽ A₁ A₂ = UniversalElementⱽ'.REPRⱽ ue
      where
      ue : UniversalElementⱽ' (CBPV ^opᴰ) 𝒱
        (BinProductⱽSpec (CBPV ^opᴰ) A₁ A₂)
      ue .UniversalElementⱽ'.vertexⱽ = A₁ [+] A₂
      ue .UniversalElementⱽ'.elementⱽ = [+I1] , [+I2]
      ue .UniversalElementⱽ'.universalⱽ (k , A , f) .fst V =
        [+E] (V .fst) (V .snd)
      ue .UniversalElementⱽ'.universalⱽ (k , A , f) .snd .fst V =
        ΣPathP
          ( Cop.rectifyOut {e' = refl}
              (Cop.reind-filler⁻ _
              ∙ Cop.≡in {pth = refl} ([+β1] (V .fst) (V .snd)))
          , Cop.rectifyOut {e' = refl}
              (Cop.reind-filler⁻ _
              ∙ Cop.≡in {pth = refl} ([+β2] (V .fst) (V .snd))))
      ue .UniversalElementⱽ'.universalⱽ (k , A , f) .snd .snd V =
        cong₂ [+E]
          (Cop.rectifyOut {e' = refl} (Cop.reind-filler⁻ _))
          (Cop.rectifyOut {e' = refl} (Cop.reind-filler⁻ _))
        ∙ sym ([+η] V)

    computation-terminalⱽ : Terminalⱽ CBPV 𝒞
    computation-terminalⱽ = UniversalElementⱽ'.REPRⱽ ue
      where
      ue : UniversalElementⱽ' CBPV 𝒞 UnitPshᴰ
      ue .UniversalElementⱽ'.vertexⱽ = [⊤]
      ue .UniversalElementⱽ'.elementⱽ = tt
      ue .UniversalElementⱽ'.universalⱽ (k , B , f) .fst _ = [⊤I]
      ue .UniversalElementⱽ'.universalⱽ (k , B , f) .snd .fst _ = refl
      ue .UniversalElementⱽ'.universalⱽ (k , B , f) .snd .snd M = sym ([⊤η] M)

    computation-productⱽ : ∀ B₁ B₂ → BinProductⱽ CBPV B₁ B₂
    computation-productⱽ B₁ B₂ = UniversalElementⱽ'.REPRⱽ ue
      where
      ue : UniversalElementⱽ' CBPV 𝒞 (BinProductⱽSpec CBPV B₁ B₂)
      ue .UniversalElementⱽ'.vertexⱽ = B₁ [&] B₂
      ue .UniversalElementⱽ'.elementⱽ = [&π1] , [&π2]
      ue .UniversalElementⱽ'.universalⱽ (k , B , f) .fst M =
        [&I] (M .fst) (M .snd)
      ue .UniversalElementⱽ'.universalⱽ (k , B , f) .snd .fst M =
        ΣPathP
          ( C.rectifyOut {e' = refl}
              (C.reind-filler⁻ _ ∙ C.≡in {pth = refl} ([&β1] (M .fst) (M .snd)))
          , C.rectifyOut {e' = refl}
              (C.reind-filler⁻ _
              ∙ C.≡in {pth = refl} ([&β2] (M .fst) (M .snd))))
      ue .UniversalElementⱽ'.universalⱽ (k , B , f) .snd .snd M =
        cong₂ [&I]
          (C.rectifyOut {e' = refl} (C.reind-filler⁻ _))
          (C.rectifyOut {e' = refl} (C.reind-filler⁻ _))
        ∙ sym ([&η] M)

    [U]-UMPPath : hasU CBPV
    [U]-UMPPath B = UniversalElementⱽ'.REPRⱽ ue
      where
      ue : UniversalElementⱽ' CBPV 𝒱
        (CartesianLiftPshSpec (KIND [-, 𝒞 ]) CBPV (CBPV [-][-, B ]) (ı tt))
      ue .UniversalElementⱽ'.vertexⱽ = [U] B
      ue .UniversalElementⱽ'.elementⱽ = [force]
      ue .UniversalElementⱽ'.universalⱽ (𝒱 , A , f) .fst = [thunk]
      ue .UniversalElementⱽ'.universalⱽ (𝒱 , A , f) .snd .fst M =
        C.rectifyOut {e' = refl}
          (C.reind-filler⁻ _ ∙ C.≡in {pth = refl} ([Uβ] M))
      ue .UniversalElementⱽ'.universalⱽ (𝒱 , A , f) .snd .snd V =
        cong [thunk] (C.rectifyOut {e' = refl} (C.reind-filler⁻ _))
        ∙ sym ([Uη] V)

    [F]-UMPPath : hasF CBPV
    [F]-UMPPath A = UniversalElementⱽ'.REPRⱽ ue
      where
      ue : UniversalElementⱽ' (CBPV ^opᴰ) 𝒞
        (CartesianLiftPshSpec ((KIND ^op) [-, 𝒱 ]) (CBPV ^opᴰ)
          ((CBPV ^opᴰ) [-][-, A ]) (ı tt))
      ue .UniversalElementⱽ'.vertexⱽ = [F] A
      ue .UniversalElementⱽ'.elementⱽ = [ret]
      ue .UniversalElementⱽ'.universalⱽ (𝒞 , B , f) .fst = [bind]
      ue .UniversalElementⱽ'.universalⱽ (𝒞 , B , f) .snd .fst M =
        Cop.rectifyOut {e' = refl}
          (Cop.reind-filler⁻ _ ∙ Cop.≡in {pth = refl} ([Fβ] M))
      ue .UniversalElementⱽ'.universalⱽ (𝒞 , B , f) .snd .snd K =
        cong [bind] (Cop.rectifyOut {e' = refl} (Cop.reind-filler⁻ _))
        ∙ sym ([Fη] K)

    MultCBPV : MultCBPVCat _ _
    MultCBPV = CBPV , [U]-UMPPath , [F]-UMPPath

    retⱽ : ∀ {A} → Tm tt A ([F] A)
    retⱽ {A} = CartesianLiftNotation.πⱽ (CBPV ^opᴰ) (MultCBPV .snd .snd A)

    retⱽ≡[ret] : ∀ {A} → retⱽ {A} ≡ [ret]
    retⱽ≡[ret] = cong snd
      (Cop.reind-filler⁻ _ ∙ Cop.≡in {pth = refl} (IdRS [ret]))

    σ₁ⱽ : ∀ {A₁ A₂} → Tm tt A₁ (A₁ [+] A₂)
    σ₁ⱽ {A₁} {A₂} =
      BinProductⱽNotation.π₁ (CBPV ^opᴰ) (value-coproductⱽ A₁ A₂)

    σ₂ⱽ : ∀ {A₁ A₂} → Tm tt A₂ (A₁ [+] A₂)
    σ₂ⱽ {A₁} {A₂} =
      BinProductⱽNotation.π₂ (CBPV ^opᴰ) (value-coproductⱽ A₁ A₂)

    σ₁ⱽ≡[+I1] : ∀ {A₁ A₂} → σ₁ⱽ {A₁} {A₂} ≡ [+I1]
    σ₁ⱽ≡[+I1] = Cop.rectifyOut {e' = refl}
      (Cop.reind-filler⁻ (Category.⋆IdR (KIND ^op) _)
        ∙ Cop.≡in {pth = refl} (IdRS [+I1]))

    σ₂ⱽ≡[+I2] : ∀ {A₁ A₂} → σ₂ⱽ {A₁} {A₂} ≡ [+I2]
    σ₂ⱽ≡[+I2] = Cop.rectifyOut {e' = refl}
      (Cop.reind-filler⁻ (Category.⋆IdR (KIND ^op) _)
        ∙ Cop.≡in {pth = refl} (IdRS [+I2]))

    AlgebraEff : ∀ (A : Ob 𝒱) (B : Ob 𝒞)
      → AlgebraWithCarrier (CBPV [ _ ][ A , B ])
    AlgebraEff A B = [op]

    freeAlg≡interp : ∀ {A B} e (t : |FreeAlgebra| (EqArity e))
      (γ : EqArity e → Tm _ A B)
      → interp (_ , AlgebraEff A B) γ t ≡ [freeAlg] e t γ
    freeAlg≡interp e (S.var v) γ = [freeAlg-var] e v γ
    freeAlg≡interp e (S.app op γ) γ' =
      (λ i → [op] op (λ v → freeAlg≡interp e (γ v) γ' i))
      ∙ [freeAlg-op] e op γ γ'

    ModelEff : ∀ (A : Ob 𝒱) (B : Ob 𝒞) →
      Σ[ α ∈ AlgebraWithCarrier (CBPV [ _ ][ A , B ]) ]
        IsModel (_ , α)
    ModelEff A B .fst = AlgebraEff A B
    ModelEff A B .snd e γ =
      freeAlg≡interp e (lhs e) γ
      ∙ [freeAlgEqn] e γ
      ∙ sym (freeAlg≡interp e (rhs e) γ)

    Subst-Homo : ∀ {A A'} (V : Tm _ A A') B
      → isHomoSimpl (_ , AlgebraEff A' B) (_ , AlgebraEff A B)
          (seqS {k≤ = tt} V)
    Subst-Homo V B op γ op⟨γ⟩ op∘γ≡op⟨γ⟩ =
      sym ([op-homL] V op γ) ∙ cong (seqS V) op∘γ≡op⟨γ⟩

    Plug-Homo : ∀ {B B'} (S : Tm _ B B') A
      → isHomoSimpl (_ , AlgebraEff A B) (_ , AlgebraEff A B')
          (λ M → seqS {k≤' = tt} M S)
    Plug-Homo S A op γ op⟨γ⟩ op∘γ≡op⟨γ⟩ =
      sym ([op-homR] op γ S) ∙ cong (λ M → seqS M S) op∘γ≡op⟨γ⟩

    CBPVModel : ModelEnrichment CBPV T
    CBPVModel .fst = ModelEff
    CBPVModel .snd .fst = Subst-Homo
    CBPVModel .snd .snd = Plug-Homo

    AddCBPV : AddCBPVCat _ _
    AddCBPV = MultCBPV , value-terminalⱽ , value-productⱽ
      , value-initialⱽ , value-coproductⱽ
      , computation-terminalⱽ , computation-productⱽ

    module Elim
      (D : AddCBPVCatᴰ AddCBPV ℓᴰ ℓᴰ')
      (DModel : ModelEnrichmentᴰ T CBPVModel
        (D .fst .fst .ChosenReindCategoryᴰ.Cᴰ))
      where
      private
        module CR = ChosenReindNotation (D .fst .fst)
        Dᴰ = CR.Cᴰ
        module Dᴰ = Fibers Dᴰ
        module Dᴰop = Fibers (Dᴰ ^opᴰᴰ)

      module _ (ı-Ob : ∀ {k} (X : BaseTy k) → Dᴰ.ob[ k , gen X ]) where
        elim-F-obᴰ : ∀ {k} (X : Ob k) → Dᴰ.ob[ k , X ]
        elim-F-obᴰ (gen X) = ı-Ob X
        elim-F-obᴰ ([F] A) = D .fst .snd .snd (elim-F-obᴰ A) .fst
        elim-F-obᴰ ([U] B) = D .fst .snd .fst (elim-F-obᴰ B) .fst
        elim-F-obᴰ [1] = D .snd .fst .fst
        elim-F-obᴰ (A₁ [×] A₂) =
          D .snd .snd .fst A₁ A₂ (elim-F-obᴰ A₁) (elim-F-obᴰ A₂) .fst
        elim-F-obᴰ [0] = D .snd .snd .snd .fst .fst
        elim-F-obᴰ (A₁ [+] A₂) =
          D .snd .snd .snd .snd .fst A₁ A₂ (elim-F-obᴰ A₁) (elim-F-obᴰ A₂) .fst
        elim-F-obᴰ [⊤] = D .snd .snd .snd .snd .snd .fst .fst
        elim-F-obᴰ (B₁ [&] B₂) =
          D .snd .snd .snd .snd .snd .snd B₁ B₂ (elim-F-obᴰ B₁) (elim-F-obᴰ B₂)
            .fst

        private
          module DA = AddCBPVCatᴰNotation AddCBPV D

          value-π₁≡[×π1] : ∀ {A₁ A₂} →
            BinProductⱽNotation.π₁ CBPV (value-productⱽ A₁ A₂) ≡ [×π1]
          value-π₁≡[×π1] = C.rectifyOut {e' = refl}
            (C.reind-filler⁻ (Category.⋆IdR KIND _)
            ∙ C.≡in {pth = refl} (IdLS [×π1]))

          value-π₂≡[×π2] : ∀ {A₁ A₂} →
            BinProductⱽNotation.π₂ CBPV (value-productⱽ A₁ A₂) ≡ [×π2]
          value-π₂≡[×π2] = C.rectifyOut {e' = refl}
            (C.reind-filler⁻ (Category.⋆IdR KIND _)
            ∙ C.≡in {pth = refl} (IdLS [×π2]))

          computation-π₁≡[&π1] : ∀ {B₁ B₂} →
            BinProductⱽNotation.π₁ CBPV (computation-productⱽ B₁ B₂) ≡ [&π1]
          computation-π₁≡[&π1] = C.rectifyOut {e' = refl}
            (C.reind-filler⁻ (Category.⋆IdR KIND _)
            ∙ C.≡in {pth = refl} (IdLS [&π1]))

          computation-π₂≡[&π2] : ∀ {B₁ B₂} →
            BinProductⱽNotation.π₂ CBPV (computation-productⱽ B₁ B₂) ≡ [&π2]
          computation-π₂≡[&π2] = C.rectifyOut {e' = refl}
            (C.reind-filler⁻ (Category.⋆IdR KIND _)
            ∙ C.≡in {pth = refl} (IdLS [&π2]))

        retᴰ : ∀ {A}
          → Dᴰ.Hom[ ı tt , [ret] ][ elim-F-obᴰ A , elim-F-obᴰ ([F] A) ]
        retᴰ = CR.reind⟨_⟩
          (Cop.reind-filler⁻ _ ∙ Cop.≡in {pth = refl} (IdRS [ret]))
          (D .fst .snd .snd (elim-F-obᴰ _) .snd .fst .PshHom.N-ob _ Dᴰop.idᴰ)

        elim-ret : ∀ {A} → retᴰ {A = A} Dᴰ.∫≡
          Liftsᴰ⁺ⱽ.CartesianLiftᴰNotation.πⱽ (KIND ^op) (CBPV ^opᴰ)
            (Dᴰ ^opᴰᴰ) (ı tt) (MultCBPV .snd .snd)
            (D .fst .snd .snd (elim-F-obᴰ A))
        elim-ret = CR.reind-∫≡ _ _

        bindᴰ : ∀ {A B} (M : Tm _ A B)
          → Dᴰ.Hom[ ı tt , M ][ elim-F-obᴰ A , elim-F-obᴰ B ]
          → Dᴰ.Hom[_][_,_] (Category.id KIND , [bind] M)
              (elim-F-obᴰ ([F] A)) (elim-F-obᴰ B)
        bindᴰ {A = A} M Mᴰ = D .fst .snd .snd (elim-F-obᴰ A)
          .snd .snd _ _ .isIsoOver.inv _ Mᴰ

        private
          module HomReasoning {A : Ob 𝒱} {B : Ob 𝒞} = hSetReasoning
            (CBPV [ _ ][ A , B ] , isSetTm)
            (λ M → Dᴰ.Hom[ ı tt , M ][ elim-F-obᴰ A , elim-F-obᴰ B ])

        freeAlgTmᴰ : ∀ {A : Ob 𝒱} {B : Ob 𝒞}
          e (t : |FreeAlgebra| (EqArity e))
          (ρ : EqArity e → Tm _ A B)
          (ρᴰ : (v : EqArity e) →
            Dᴰ.Hom[ ı tt , ρ v ][ elim-F-obᴰ A , elim-F-obᴰ B ])
          → Dᴰ.Hom[ ı tt , [freeAlg] e t ρ ][
              elim-F-obᴰ A , elim-F-obᴰ B ]
        freeAlgTmᴰ {A} {B} e t ρ ρᴰ =
          HomReasoning.reind (freeAlg≡interp e t ρ)
            (interpᴰ
              (_ , DModel .fst (elim-F-obᴰ A) (elim-F-obᴰ B) .fst)
              ρ ρᴰ t)

        freeAlgTmᴰ-filler : ∀ {A : Ob 𝒱} {B : Ob 𝒞}
          e (t : |FreeAlgebra| (EqArity e))
          (ρ : EqArity e → Tm _ A B)
          (ρᴰ : (v : EqArity e) →
            Dᴰ.Hom[ ı tt , ρ v ][ elim-F-obᴰ A , elim-F-obᴰ B ])
          → Path
              (Σ[ M ∈ Tm tt A B ]
                Dᴰ.Hom[ ı tt , M ][ elim-F-obᴰ A , elim-F-obᴰ B ])
              ( interp (_ , AlgebraEff A B) ρ t
              , interpᴰ
                  (_ , DModel .fst (elim-F-obᴰ A) (elim-F-obᴰ B) .fst)
                  ρ ρᴰ t)
              ([freeAlg] e t ρ , freeAlgTmᴰ e t ρ ρᴰ)
        freeAlgTmᴰ-filler e t ρ ρᴰ =
          HomReasoning.reind-filler (freeAlg≡interp e t ρ)

        module _
          (ı-Fun : ∀ {k₁ k₂ Γ Δ} {k≤ : ≤Kind k₁ k₂} (M : Fun k≤ Γ Δ)
            → Dᴰ.Hom[ ı k≤ , gen M ][ elim-F-obᴰ Γ , elim-F-obᴰ Δ ])
          where
          elim-F-homᴰ : (M : Tm k≤ Γ Δ)
            → Dᴰ.Hom[ ı k≤ , M ][ elim-F-obᴰ Γ , elim-F-obᴰ Δ ]
          elim-F-homᴰ (gen f) = ı-Fun f
          elim-F-homᴰ idS = Dᴰ.idᴰ
          elim-F-homᴰ (seqS M N) = elim-F-homᴰ M Dᴰ.⋆ᴰ elim-F-homᴰ N
          elim-F-homᴰ (IdLS M i) = Dᴰ.⋆IdLᴰ (elim-F-homᴰ M) i
          elim-F-homᴰ (IdRS M i) = Dᴰ.⋆IdRᴰ (elim-F-homᴰ M) i
          elim-F-homᴰ (AssocS L M N i) =
            Dᴰ.⋆Assocᴰ (elim-F-homᴰ L) (elim-F-homᴰ M) (elim-F-homᴰ N) i
          elim-F-homᴰ (isSetTm M N p q i j) = isSet→isSetDep
            (λ _ → Dᴰ.isSetHomᴰ) (elim-F-homᴰ M) (elim-F-homᴰ N)
            (cong elim-F-homᴰ p) (cong elim-F-homᴰ q) (isSetTm M N p q) i j
          elim-F-homᴰ [ret] = retᴰ
          elim-F-homᴰ ([bind] M) = bindᴰ M (elim-F-homᴰ M)
          elim-F-homᴰ ([Fβ] M i) =
            (cong (Dᴰ._⋆ᴰ bindᴰ M (elim-F-homᴰ M)) (CR.reind⟨⟩≡reind _ _)
            ◁ Fβᴰ Dᴰ (MultCBPV .snd .snd) (D .fst .snd .snd)
              (Cop.reind-filler⁻ _ ∙ Cop.≡in {pth = refl} (IdRS [ret]))
              M (λ i → ı tt , [Fβ] M i) (elim-F-homᴰ M)) i
          elim-F-homᴰ ([Fη] K i) =
            (Fηᴰ Dᴰ (MultCBPV .snd .snd) (D .fst .snd .snd)
              (Cop.reind-filler⁻ _ ∙ Cop.≡in {pth = refl} (IdRS [ret]))
              K (λ i → Category.id KIND , [Fη] K i) (elim-F-homᴰ K)
            ▷ cong (λ r → bindᴰ (seqS [ret] K) (r Dᴰ.⋆ᴰ elim-F-homᴰ K))
                (sym (CR.reind⟨⟩≡reind _ _))) i
          elim-F-homᴰ [force] = CR.reind⟨_⟩
            (C.reind-filler⁻ _ ∙ C.≡in {pth = refl} (IdLS [force]))
            (forceᴰ Dᴰ (MultCBPV .snd .fst) (D .fst .snd .fst))
          elim-F-homᴰ ([thunk] M) =
            thunkᴰ Dᴰ (MultCBPV .snd .fst) (D .fst .snd .fst) M (elim-F-homᴰ M)
          elim-F-homᴰ ([Uβ] M i) =
            (cong (thunkᴰ Dᴰ (MultCBPV .snd .fst) (D .fst .snd .fst) M
                (elim-F-homᴰ M) Dᴰ.⋆ᴰ_) (CR.reind⟨⟩≡reind _ _)
            ◁ Uβᴰ Dᴰ (MultCBPV .snd .fst) (D .fst .snd .fst)
              (C.reind-filler⁻ _ ∙ C.≡in {pth = refl} (IdLS [force]))
              M (λ i → ı tt , [Uβ] M i) (elim-F-homᴰ M)) i
          elim-F-homᴰ ([Uη] V i) =
            (Uηᴰ Dᴰ (MultCBPV .snd .fst) (D .fst .snd .fst)
              (C.reind-filler⁻ _ ∙ C.≡in {pth = refl} (IdLS [force]))
              V (λ i → Category.id KIND , [Uη] V i) (elim-F-homᴰ V)
            ▷ cong (λ r → thunkᴰ Dᴰ (MultCBPV .snd .fst) (D .fst .snd .fst)
                (seqS V [force]) (elim-F-homᴰ V Dᴰ.⋆ᴰ r))
                (sym (CR.reind⟨⟩≡reind _ _))) i
          elim-F-homᴰ [1I] = DA.value-terminal-introᴰ
          elim-F-homᴰ ([1η] V i) =
            DA.value-terminal-ηᴰ-on
              (λ i → ı _ , [1η] V i)
              (elim-F-homᴰ V) i
          elim-F-homᴰ ([×I] V₁ V₂) =
            DA.value-pairᴰ (elim-F-obᴰ _) (elim-F-obᴰ _)
              (elim-F-homᴰ V₁) (elim-F-homᴰ V₂)
          elim-F-homᴰ [×π1] = CR.reind⟨_⟩
            (ΣPathP (refl , value-π₁≡[×π1]))
            (DA.value-πᴰ₁ (elim-F-obᴰ _) (elim-F-obᴰ _))
          elim-F-homᴰ [×π2] = CR.reind⟨_⟩
            (ΣPathP (refl , value-π₂≡[×π2]))
            (DA.value-πᴰ₂ (elim-F-obᴰ _) (elim-F-obᴰ _))
          elim-F-homᴰ ([×β1] V₁ V₂ i) =
            (cong₂ Dᴰ._⋆ᴰ_ refl (CR.reind⟨⟩≡reind _ _)
            ◁ DA.value-×βᴰ₁-on (elim-F-obᴰ _) (elim-F-obᴰ _)
              (ΣPathP (refl , value-π₁≡[×π1]))
              (λ i → ı _ , [×β1] V₁ V₂ i)
              (elim-F-homᴰ V₁) (elim-F-homᴰ V₂)) i
          elim-F-homᴰ ([×β2] V₁ V₂ i) =
            (cong₂ Dᴰ._⋆ᴰ_ refl (CR.reind⟨⟩≡reind _ _)
            ◁ DA.value-×βᴰ₂-on (elim-F-obᴰ _) (elim-F-obᴰ _)
              (ΣPathP (refl , value-π₂≡[×π2]))
              (λ i → ı _ , [×β2] V₁ V₂ i)
              (elim-F-homᴰ V₁) (elim-F-homᴰ V₂)) i
          elim-F-homᴰ ([×η] M i) =
            (DA.value-×ηᴰ-on (elim-F-obᴰ _) (elim-F-obᴰ _)
              value-π₁≡[×π1] value-π₂≡[×π2]
              (λ i → ı _ , [×η] M i) (elim-F-homᴰ M)
            ▷ sym (cong₂ (DA.value-pairᴰ (elim-F-obᴰ _) (elim-F-obᴰ _))
                (cong (elim-F-homᴰ M Dᴰ.⋆ᴰ_) (CR.reind⟨⟩≡reind _ _))
                (cong (elim-F-homᴰ M Dᴰ.⋆ᴰ_) (CR.reind⟨⟩≡reind _ _)))) i
          elim-F-homᴰ [0E] = DA.value-initial-elimᴰ
          elim-F-homᴰ ([0η] M i) =
            DA.value-initial-ηᴰ-on
              (λ i → ı _ , [0η] M i) (elim-F-homᴰ M) i
          elim-F-homᴰ [+I1] = CR.reind⟨_⟩
            (ΣPathP (refl , σ₁ⱽ≡[+I1]))
            (DA.value-σᴰ₁ (elim-F-obᴰ _) (elim-F-obᴰ _))
          elim-F-homᴰ [+I2] = CR.reind⟨_⟩
            (ΣPathP (refl , σ₂ⱽ≡[+I2]))
            (DA.value-σᴰ₂ (elim-F-obᴰ _) (elim-F-obᴰ _))
          elim-F-homᴰ ([+E] f g) =
            DA.value-copairᴰ (elim-F-obᴰ _) (elim-F-obᴰ _)
              (elim-F-homᴰ f) (elim-F-homᴰ g)
          elim-F-homᴰ ([+β1] M₁ M₂ i) =
            (cong₂ Dᴰ._⋆ᴰ_ (CR.reind⟨⟩≡reind _ _) refl
            ◁ DA.value-+βᴰ₁-on (elim-F-obᴰ _) (elim-F-obᴰ _)
              (ΣPathP (refl , σ₁ⱽ≡[+I1]))
              (λ i → ı _ , [+β1] M₁ M₂ i)
              (elim-F-homᴰ M₁) (elim-F-homᴰ M₂)) i
          elim-F-homᴰ ([+β2] M₁ M₂ i) =
            (cong₂ Dᴰ._⋆ᴰ_ (CR.reind⟨⟩≡reind _ _) refl
            ◁ DA.value-+βᴰ₂-on (elim-F-obᴰ _) (elim-F-obᴰ _)
              (ΣPathP (refl , σ₂ⱽ≡[+I2]))
              (λ i → ı _ , [+β2] M₁ M₂ i)
              (elim-F-homᴰ M₁) (elim-F-homᴰ M₂)) i
          elim-F-homᴰ ([+η] M i) =
            (DA.value-+ηᴰ-on (elim-F-obᴰ _) (elim-F-obᴰ _)
              σ₁ⱽ≡[+I1] σ₂ⱽ≡[+I2]
              (λ i → ı _ , [+η] M i) (elim-F-homᴰ M)
            ▷ sym (cong₂ (DA.value-copairᴰ (elim-F-obᴰ _) (elim-F-obᴰ _))
                (cong (Dᴰ._⋆ᴰ elim-F-homᴰ M) (CR.reind⟨⟩≡reind _ _))
                (cong (Dᴰ._⋆ᴰ elim-F-homᴰ M) (CR.reind⟨⟩≡reind _ _)))) i
          elim-F-homᴰ [⊤I] = DA.computation-terminal-introᴰ
          elim-F-homᴰ ([⊤η] M i) =
            DA.computation-terminal-ηᴰ-on
              (λ i → ı _ , [⊤η] M i)
              (elim-F-homᴰ M) i
          elim-F-homᴰ ([&I] M₁ M₂) =
            DA.computation-pairᴰ (elim-F-obᴰ _) (elim-F-obᴰ _)
              (elim-F-homᴰ M₁) (elim-F-homᴰ M₂)
          elim-F-homᴰ [&π1] = CR.reind⟨_⟩
            (ΣPathP (refl , computation-π₁≡[&π1]))
            (DA.computation-πᴰ₁ (elim-F-obᴰ _) (elim-F-obᴰ _))
          elim-F-homᴰ [&π2] = CR.reind⟨_⟩
            (ΣPathP (refl , computation-π₂≡[&π2]))
            (DA.computation-πᴰ₂ (elim-F-obᴰ _) (elim-F-obᴰ _))
          elim-F-homᴰ ([&β1] M₁ M₂ i) =
            (cong₂ Dᴰ._⋆ᴰ_ refl (CR.reind⟨⟩≡reind _ _)
            ◁ DA.computation-×βᴰ₁-on (elim-F-obᴰ _) (elim-F-obᴰ _)
              (ΣPathP (refl , computation-π₁≡[&π1]))
              (λ i → ı _ , [&β1] M₁ M₂ i)
              (elim-F-homᴰ M₁) (elim-F-homᴰ M₂)) i
          elim-F-homᴰ ([&β2] M₁ M₂ i) =
            (cong₂ Dᴰ._⋆ᴰ_ refl (CR.reind⟨⟩≡reind _ _)
            ◁ DA.computation-×βᴰ₂-on (elim-F-obᴰ _) (elim-F-obᴰ _)
              (ΣPathP (refl , computation-π₂≡[&π2]))
              (λ i → ı _ , [&β2] M₁ M₂ i)
              (elim-F-homᴰ M₁) (elim-F-homᴰ M₂)) i
          elim-F-homᴰ ([&η] M i) =
            (DA.computation-×ηᴰ-on (elim-F-obᴰ _) (elim-F-obᴰ _)
              computation-π₁≡[&π1] computation-π₂≡[&π2]
              (λ i → ı _ , [&η] M i) (elim-F-homᴰ M)
            ▷ sym (cong₂ (DA.computation-pairᴰ (elim-F-obᴰ _) (elim-F-obᴰ _))
                (cong (elim-F-homᴰ M Dᴰ.⋆ᴰ_) (CR.reind⟨⟩≡reind _ _))
                (cong (elim-F-homᴰ M Dᴰ.⋆ᴰ_) (CR.reind⟨⟩≡reind _ _)))) i
          elim-F-homᴰ ([op] op γ) =
            DModel .fst (elim-F-obᴰ _) (elim-F-obᴰ _) .fst
              op γ (λ v → elim-F-homᴰ (γ v)) ([op] op γ) refl
          elim-F-homᴰ ([freeAlg] e t ρ) =
            freeAlgTmᴰ e t ρ (λ v → elim-F-homᴰ (ρ v))
          elim-F-homᴰ ([freeAlgEqn] e ρ i) =
            HomReasoning.rectifyOut {e' = [freeAlgEqn] e ρ}
              ( sym
                  (freeAlgTmᴰ-filler e (lhs e) ρ
                    (λ v → elim-F-homᴰ (ρ v)))
              ∙ HomReasoning.≡in
                  (DModel .fst (elim-F-obᴰ _) (elim-F-obᴰ _) .snd
                    e ρ (λ v → elim-F-homᴰ (ρ v)))
              ∙ freeAlgTmᴰ-filler e (rhs e) ρ
                  (λ v → elim-F-homᴰ (ρ v))) i
          elim-F-homᴰ ([freeAlg-var] e v ρ i) =
            HomReasoning.rectifyOut {e' = [freeAlg-var] e v ρ}
              (freeAlgTmᴰ-filler e (S.var v) ρ
                (λ x → elim-F-homᴰ (ρ x))) i
          elim-F-homᴰ ([freeAlg-op] e op γ ρ i) =
            HomReasoning.rectifyOut {e' = [freeAlg-op] e op γ ρ}
              ( sym
                  (cong
                    (∫Algebra
                      (_ , DModel .fst (elim-F-obᴰ _) (elim-F-obᴰ _) .fst)
                      .snd op)
                    (funExt λ v →
                      freeAlgTmᴰ-filler e (γ v) ρ
                        (λ x → elim-F-homᴰ (ρ x))))
              ∙ Algebraᴰ-op-filler
                  (_ , DModel .fst (elim-F-obᴰ _) (elim-F-obᴰ _) .fst)
                  op
                  (λ v → interp (_ , AlgebraEff _ _) ρ (γ v))
                  (λ v → interpᴰ
                    (_ , DModel .fst (elim-F-obᴰ _) (elim-F-obᴰ _) .fst)
                    ρ (λ x → elim-F-homᴰ (ρ x)) (γ v))
                  (interp (_ , AlgebraEff _ _) ρ (S.app op γ))
                  (recFA (_ , AlgebraEff _ _) ρ .snd
                    op γ (S.app op γ) refl)
              ∙ freeAlgTmᴰ-filler e (S.app op γ) ρ
                  (λ x → elim-F-homᴰ (ρ x))) i
          elim-F-homᴰ ([op-homL] V op γ i) =
            hSetReasoning.rectifyOut (_ , isSetTm)
              (λ N → Dᴰ.Hom[ ı _ , N ][ elim-F-obᴰ _ , elim-F-obᴰ _ ])
              {e' = [op-homL] V op γ}
              ((λ j → seqS V ([op] op γ) , sym homo-law j)
                ∙ (λ j → [op-homL] V op γ j , op-path j)) i
            where
            base-square : Square
              (Subst-Homo V _ op γ ([op] op γ) refl)
              refl refl ([op-homL] V op γ)
            base-square = isSet→Square isSetTm refl ([op-homL] V op γ)
              (Subst-Homo V _ op γ ([op] op γ) refl) refl

            op-path : PathP
              (λ i → Dᴰ.Hom[ ı _ , [op-homL] V op γ i ][
                elim-F-obᴰ _ , elim-F-obᴰ _ ])
              (DModel .fst (elim-F-obᴰ _) (elim-F-obᴰ _) .fst
                op (λ v → seqS V (γ v))
                (λ v → elim-F-homᴰ V Dᴰ.⋆ᴰ elim-F-homᴰ (γ v))
                (seqS V ([op] op γ)) (base-square i0))
              (DModel .fst (elim-F-obᴰ _) (elim-F-obᴰ _) .fst
                op (λ v → seqS V (γ v))
                (λ v → elim-F-homᴰ V Dᴰ.⋆ᴰ elim-F-homᴰ (γ v))
                ([op] op (λ v → seqS V (γ v))) refl)
            op-path i =
              DModel .fst (elim-F-obᴰ _) (elim-F-obᴰ _) .fst
                op (λ v → seqS V (γ v))
                (λ v → elim-F-homᴰ V Dᴰ.⋆ᴰ elim-F-homᴰ (γ v))
                ([op-homL] V op γ i) (λ j → base-square i j)

            op-sourceᴰ = DModel .fst (elim-F-obᴰ _) (elim-F-obᴰ _) .fst
              op γ (λ v → elim-F-homᴰ (γ v)) ([op] op γ) refl

            homo-law = DModel .snd .fst (elim-F-homᴰ V)
              op γ (λ v → elim-F-homᴰ (γ v))
              ([op] op γ) refl op-sourceᴰ refl
          elim-F-homᴰ ([op-homR] op γ S i) =
            hSetReasoning.rectifyOut (_ , isSetTm)
              (λ N → Dᴰ.Hom[ ı _ , N ][ elim-F-obᴰ _ , elim-F-obᴰ _ ])
              {e' = [op-homR] op γ S}
              ((λ j → seqS ([op] op γ) S , sym homo-law j)
                ∙ (λ j → [op-homR] op γ S j , op-path j)) i
            where
            base-square : Square
              (Plug-Homo S _ op γ ([op] op γ) refl)
              refl refl ([op-homR] op γ S)
            base-square = isSet→Square isSetTm refl ([op-homR] op γ S)
              (Plug-Homo S _ op γ ([op] op γ) refl) refl

            op-path : PathP
              (λ i → Dᴰ.Hom[ ı _ , [op-homR] op γ S i ][
                elim-F-obᴰ _ , elim-F-obᴰ _ ])
              (DModel .fst (elim-F-obᴰ _) (elim-F-obᴰ _) .fst
                op (λ v → seqS (γ v) S)
                (λ v → elim-F-homᴰ (γ v) Dᴰ.⋆ᴰ elim-F-homᴰ S)
                (seqS ([op] op γ) S) (base-square i0))
              (DModel .fst (elim-F-obᴰ _) (elim-F-obᴰ _) .fst
                op (λ v → seqS (γ v) S)
                (λ v → elim-F-homᴰ (γ v) Dᴰ.⋆ᴰ elim-F-homᴰ S)
                ([op] op (λ v → seqS (γ v) S)) refl)
            op-path i =
              DModel .fst (elim-F-obᴰ _) (elim-F-obᴰ _) .fst
                op (λ v → seqS (γ v) S)
                (λ v → elim-F-homᴰ (γ v) Dᴰ.⋆ᴰ elim-F-homᴰ S)
                ([op-homR] op γ S i) (λ j → base-square i j)

            op-sourceᴰ = DModel .fst (elim-F-obᴰ _) (elim-F-obᴰ _) .fst
              op γ (λ v → elim-F-homᴰ (γ v)) ([op] op γ) refl

            homo-law = DModel .snd .snd (elim-F-homᴰ S)
              op γ (λ v → elim-F-homᴰ (γ v))
              ([op] op γ) refl op-sourceᴰ refl

          elim : GlobalSection Dᴰ
          elim .F-obᴰ d = elim-F-obᴰ (d .snd)
          elim .F-homᴰ f = elim-F-homᴰ (f .snd)
          elim .F-idᴰ = refl
          elim .F-seqᴰ _ _ = refl

          -- The eliminator sends injections to the displayed injections.
          opaque
            elim-σ₁ : ∀ {A₁ A₂}
              → elim-F-homᴰ ([+I1] {A₁ = A₁} {A₂ = A₂}) Dᴰ.∫≡
                  DA.value-σᴰ₁ (elim-F-obᴰ A₁) (elim-F-obᴰ A₂)
            elim-σ₁ = CR.reind-∫≡ _ _

            elim-σ₂ : ∀ {A₁ A₂}
              → elim-F-homᴰ ([+I2] {A₂ = A₂} {A₁ = A₁}) Dᴰ.∫≡
                  DA.value-σᴰ₂ (elim-F-obᴰ A₁) (elim-F-obᴰ A₂)
            elim-σ₂ = CR.reind-∫≡ _ _

    module LocalElim
      {C : CBPVCat ℓD ℓD'}
      (F : Functorⱽ (AddCBPV .fst .fst) C)
      (Cⱽ : AddCBPVCatⱽ C ℓCᴰ ℓCᴰ')
      (CModel : ModelEnrichment C T)
      (FModel : PreservesModelEnrichment T F CBPVModel CModel)
      (CᴰModel : ModelEnrichmentᴰ T CModel
        (Cⱽ .fst .fst .ChosenReindCategoryᴰ.Cᴰ))
      where
      private
        module Cᴰ = ChosenReindNotation (Cⱽ .fst .fst)

        reindexed : AddCBPVCatᴰ AddCBPV ℓCᴰ ℓCᴰ'
        reindexed = AddCBPVCatⱽ→ᴰ (AddCBPVCatⱽReindex Cⱽ
          F)

        reindexedModel :
          ModelEnrichmentᴰ T CBPVModel
            (reindexed .fst .fst .ChosenReindCategoryᴰ.Cᴰ)
        reindexedModel = ModelEnrichmentᴰReindex
          T F CBPVModel CModel FModel (Cⱽ .fst .fst) CᴰModel

      module _
        (ı-ob : ∀ {k} (X : BaseTy k)
          → Cᴰ.ob[ k , F .Functorᴰ.F-obᴰ (gen X) ])
        where
        local-obᴰ : ∀ Γ → Cᴰ.ob[ k , F .Functorᴰ.F-obᴰ Γ ]
        local-obᴰ = Elim.elim-F-obᴰ reindexed reindexedModel ı-ob

        localElim :
          (ı-hom : ∀ {k1 k2 Γ Δ} {k≤ : ≤Kind k1 k2} (M : Fun k≤ Γ Δ)
            → Cᴰ.Hom[ _ , F .Functorᴰ.F-homᴰ (gen M) ][
                local-obᴰ Γ , local-obᴰ Δ ])
          → DisplayedSection (∫F F) (Cⱽ .fst .fst .ChosenReindCategoryᴰ.Cᴰ)
        localElim ı-hom =
          GlobalSectionReindex→Section (Cⱽ .fst .fst) (∫F F)
            (Elim.elim reindexed reindexedModel ı-ob ı-hom)

        module _ {A : VTy}
          (ı-hom : ∀ {k1 k2 Γ Δ} {k≤ : ≤Kind k1 k2} (M : Fun k≤ Γ Δ)
            → Cᴰ.Hom[ _ , F .Functorᴰ.F-homᴰ (gen M) ][
                local-obᴰ Γ , local-obᴰ Δ ])
          where
          private
            SynTotal : Type _
            SynTotal =
              Σ[ f ∈ ∫C (AddCBPV .fst .fst ^opᴰ) [ (𝒞 , [F] A) , (𝒱 , A) ] ]
                Categoryᴰ.Hom[_][_,_]
                  (reindexed .fst .fst .ChosenReindCategoryᴰ.Cᴰ ^opᴰᴰ) f
                  (local-obᴰ ([F] A)) (local-obᴰ A)

            TgtTotal : Type _
            TgtTotal =
              Σ[ g ∈ ∫C (C ^opᴰ) [ (𝒞 , F .Functorᴰ.F-obᴰ ([F] A))
                                 , (𝒱 , F .Functorᴰ.F-obᴰ A) ] ]
                Categoryᴰ.Hom[_][_,_] (Cᴰ.Cᴰ ^opᴰᴰ) g
                  (local-obᴰ ([F] A)) (local-obᴰ A)

            pushF : SynTotal → TgtTotal
            pushF q = ∫F (F ^opFⱽ) ⟪ q .fst ⟫ , q .snd

            reindexedFⱽ = AddCBPVCatⱽReindex Cⱽ F .fst .snd .snd

            localElim-ret-syn : Path SynTotal
              (_ , localElim ı-hom .F-homᴰ (ı tt , [ret]))
              (_ , CartesianLiftNotation.πⱽ
                (reindexed .fst .fst .ChosenReindCategoryᴰ.Cᴰ ^opᴰᴰ)
                (reindexedFⱽ retⱽ (local-obᴰ A)))
            localElim-ret-syn =
              Elim.elim-ret reindexed reindexedModel ı-ob
              ∙ sym (Quadrableⱽ→ᴰ-πⱽ (KIND ^op) (CBPV ^opᴰ)
                  (ChosenReind^opᴰᴰ (reindexed .fst .fst)) (ı tt)
                  (MultCBPV .snd .snd) (reindexedFⱽ retⱽ) (local-obᴰ A))

          localElim-ret : Path TgtTotal
            (_ , localElim ı-hom .F-homᴰ (ı tt , [ret]))
            (_ , CartesianLiftNotation.πⱽ (Cᴰ.Cᴰ ^opᴰᴰ)
              (Cⱽ .fst .snd .snd (F .Functorᴰ.F-homᴰ retⱽ) (local-obᴰ A)))
          localElim-ret =
            cong pushF localElim-ret-syn
            ∙ hasFⱽReindex-πⱽ (Cⱽ .fst) F retⱽ (local-obᴰ A)

          localElim-retⱽ : Path TgtTotal
            (_ , localElim ı-hom .F-homᴰ (ı tt , retⱽ))
            (_ , CartesianLiftNotation.πⱽ (Cᴰ.Cᴰ ^opᴰᴰ)
              (Cⱽ .fst .snd .snd (F .Functorᴰ.F-homᴰ retⱽ) (local-obᴰ A)))
          localElim-retⱽ =
            (λ i → ∫F (F ^opFⱽ) ⟪ ı tt , retⱽ≡[ret] i ⟫
                 , localElim ı-hom .F-homᴰ (ı tt , retⱽ≡[ret] i))
            ∙ localElim-ret

        module _ {A₁ A₂ : VTy}
          (ı-hom : ∀ {k1 k2 Γ Δ} {k≤ : ≤Kind k1 k2} (M : Fun k≤ Γ Δ)
            → Cᴰ.Hom[ ı k≤ , F .Functorᴰ.F-homᴰ (gen M) ][
                local-obᴰ Γ , local-obᴰ Δ ])
          where
          private
            Rⱽ : AddCBPVCatⱽ CBPV ℓCᴰ ℓCᴰ'
            Rⱽ = AddCBPVCatⱽReindex Cⱽ F
            Rᴰ : CBPVCatᴰ CBPV ℓCᴰ ℓCᴰ'
            Rᴰ = reindexed .fst .fst .ChosenReindCategoryᴰ.Cᴰ
            Dᴰ : CBPVCatᴰ C ℓCᴰ ℓCᴰ'
            Dᴰ = Cⱽ .fst .fst .ChosenReindCategoryᴰ.Cᴰ
            module RO = Fibers (Rᴰ ^opᴰᴰ)
            module DO = Fibers (Dᴰ ^opᴰᴰ)
            module CR = ChosenReindNotation (Cⱽ .fst .fst)

            σ₁! : CartesianLift (Dᴰ ^opᴰ)
              (ı tt , F .Functorᴰ.F-homᴰ (σ₁ⱽ {A₁} {A₂}))
              (local-obᴰ A₁)
            σ₁! = Cⱽ .snd .snd .snd .snd .snd .snd .fst
              (F .Functorᴰ.F-homᴰ (σ₁ⱽ {A₁} {A₂})) (local-obᴰ A₁)
            σ₂! : CartesianLift (Dᴰ ^opᴰ)
              (ı tt , F .Functorᴰ.F-homᴰ (σ₂ⱽ {A₁} {A₂}))
              (local-obᴰ A₂)
            σ₂! = Cⱽ .snd .snd .snd .snd .snd .snd .fst
              (F .Functorᴰ.F-homᴰ (σ₂ⱽ {A₁} {A₂})) (local-obᴰ A₂)
            σ₁!R : CartesianLift (Rᴰ ^opᴰᴰ)
              (ı tt , σ₁ⱽ {A₁} {A₂}) (local-obᴰ A₁)
            σ₁!R = CartesianLift^opᴰ→^opᴰᴰ Rᴰ
              (Rⱽ .snd .snd .snd .snd .snd .snd .fst
                (σ₁ⱽ {A₁} {A₂}) (local-obᴰ A₁))
            σ₂!R : CartesianLift (Rᴰ ^opᴰᴰ)
              (ı tt , σ₂ⱽ {A₁} {A₂}) (local-obᴰ A₂)
            σ₂!R = CartesianLift^opᴰ→^opᴰᴰ Rᴰ
              (Rⱽ .snd .snd .snd .snd .snd .snd .fst
                (σ₂ⱽ {A₁} {A₂}) (local-obᴰ A₂))
            sumⱽ : BinCoProductⱽ Dᴰ (σ₁! .fst) (σ₂! .fst)
            sumⱽ = Cⱽ .snd .snd .snd .snd .snd .fst
              (σ₁! .fst) (σ₂! .fst)
            sumⱽR : BinProductⱽ (Rᴰ ^opᴰᴰ) (σ₁!R .fst) (σ₂!R .fst)
            sumⱽR = BinProductⱽ^opᴰ→^opᴰᴰ Rᴰ
              (Rⱽ .snd .snd .snd .snd .snd .fst
                (σ₁!R .fst) (σ₂!R .fst))
            sumⱽD : BinProductⱽ (Dᴰ ^opᴰᴰ) (σ₁! .fst) (σ₂! .fst)
            sumⱽD = BinProductⱽ^opᴰ→^opᴰᴰ Dᴰ sumⱽ
            lift₁ : DO.Hom[
              Category._⋆_ (∫C (C ^opᴰ)) (Category.id (∫C (C ^opᴰ)))
                (ı tt , F .Functorᴰ.F-homᴰ (σ₁ⱽ {A₁} {A₂})) ][
              σ₁! .fst , local-obᴰ A₁ ]
            lift₁ = CartesianLiftNotation.πⱽ (Dᴰ ^opᴰᴰ)
              (CartesianLift^opᴰ→^opᴰᴰ Dᴰ σ₁!)
            lift₂ : DO.Hom[
              Category._⋆_ (∫C (C ^opᴰ)) (Category.id (∫C (C ^opᴰ)))
                (ı tt , F .Functorᴰ.F-homᴰ (σ₂ⱽ {A₁} {A₂})) ][
              σ₂! .fst , local-obᴰ A₂ ]
            lift₂ = CartesianLiftNotation.πⱽ (Dᴰ ^opᴰᴰ)
              (CartesianLift^opᴰ→^opᴰᴰ Dᴰ σ₂!)
            inj₁ : DO.Hom[ Category.id (∫C (C ^opᴰ)) ][
              sumⱽD .fst , σ₁! .fst ]
            inj₁ = BinProductⱽNotation.π₁ (Dᴰ ^opᴰᴰ) sumⱽD
            inj₂ : DO.Hom[ Category.id (∫C (C ^opᴰ)) ][
              sumⱽD .fst , σ₂! .fst ]
            inj₂ = BinProductⱽNotation.π₂ (Dᴰ ^opᴰᴰ) sumⱽD

            SynSumTotal : VTy → Type _
            SynSumTotal A =
              Σ[ f ∈ ∫C (CBPV ^opᴰ) [ (𝒱 , A₁ [+] A₂) , (𝒱 , A) ] ]
                Categoryᴰ.Hom[_][_,_] (Rᴰ ^opᴰᴰ) f
                  (local-obᴰ (A₁ [+] A₂)) (local-obᴰ A)

            TgtSumTotal : VTy → Type _
            TgtSumTotal A =
              Σ[ g ∈ ∫C (C ^opᴰ)
                [ (𝒱 , F .Functorᴰ.F-obᴰ (A₁ [+] A₂))
                , (𝒱 , F .Functorᴰ.F-obᴰ A) ] ]
                Categoryᴰ.Hom[_][_,_] (Dᴰ ^opᴰᴰ) g
                  (local-obᴰ (A₁ [+] A₂)) (local-obᴰ A)

            pushSum : ∀ {A} → SynSumTotal A → TgtSumTotal A
            pushSum q = ∫F (F ^opFⱽ) ⟪ q .fst ⟫ , q .snd

            module RA = AddCBPVCatᴰNotation AddCBPV reindexed

            displayedInj₁ : RO.Hom[ ı tt , σ₁ⱽ {A₁} {A₂} ][
              local-obᴰ (A₁ [+] A₂) , local-obᴰ A₁ ]
            displayedInj₁ = RA.value-σᴰ₁
              {A₁ = A₁} {A₂ = A₂} (local-obᴰ A₁) (local-obᴰ A₂)

            elim-injection₁ : Path (SynSumTotal A₁)
              (_ , localElim ı-hom .F-homᴰ
                (ı tt , [+I1] {A₁ = A₁} {A₂ = A₂}))
              (_ , displayedInj₁)
            elim-injection₁ =
              Elim.elim-σ₁ reindexed reindexedModel ı-ob ı-hom

            assemble-injection₁ : Path (SynSumTotal A₁)
              (_ , BinProductⱽNotation.π₁ (Rᴰ ^opᴰᴰ) sumⱽR RO.⋆ᴰ
                CartesianLiftNotation.πⱽ (Rᴰ ^opᴰᴰ) σ₁!R)
              (_ , displayedInj₁)
            assemble-injection₁ = sym
              (AddCBPVCatⱽ→ᴰ-σ₁ {C = AddCBPV} Rⱽ
                {A₁ = A₁} {A₂ = A₂} (local-obᴰ A₁) (local-obᴰ A₂))

            localElim-σ₁-syn : Path (SynSumTotal A₁)
              (_ , localElim ı-hom .F-homᴰ
                (ı tt , [+I1] {A₁ = A₁} {A₂ = A₂}))
              (_ , BinProductⱽNotation.π₁ (Rᴰ ^opᴰᴰ) sumⱽR RO.⋆ᴰ
                CartesianLiftNotation.πⱽ (Rᴰ ^opᴰᴰ) σ₁!R)
            localElim-σ₁-syn =
              elim-injection₁ ∙ sym assemble-injection₁

            unreindex-σ₁ : Path (TgtSumTotal A₁)
              (_ , BinProductⱽNotation.π₁ (Rᴰ ^opᴰᴰ) sumⱽR RO.⋆ᴰ
                CartesianLiftNotation.πⱽ (Rᴰ ^opᴰᴰ) σ₁!R)
              (_ , BinProductⱽNotation.π₁ (Rᴰ ^opᴰᴰ) sumⱽR DO.⋆ᴰ
                CartesianLiftNotation.πⱽ (Rᴰ ^opᴰᴰ) σ₁!R)
            unreindex-σ₁ = CR.reind-∫≡
              (sym (Functor.F-seq (∫F F)
                (ı tt , seqS (σ₁ⱽ {A₁} {A₂}) idS)
                (ı tt , idS))) _

            displayedInj₂ : RO.Hom[ ı tt , σ₂ⱽ {A₁} {A₂} ][
              local-obᴰ (A₁ [+] A₂) , local-obᴰ A₂ ]
            displayedInj₂ = RA.value-σᴰ₂
              {A₁ = A₁} {A₂ = A₂} (local-obᴰ A₁) (local-obᴰ A₂)

            elim-injection₂ : Path (SynSumTotal A₂)
              (_ , localElim ı-hom .F-homᴰ
                (ı tt , [+I2] {A₂ = A₂} {A₁ = A₁}))
              (_ , displayedInj₂)
            elim-injection₂ =
              Elim.elim-σ₂ reindexed reindexedModel ı-ob ı-hom

            assemble-injection₂ : Path (SynSumTotal A₂)
              (_ , BinProductⱽNotation.π₂ (Rᴰ ^opᴰᴰ) sumⱽR RO.⋆ᴰ
                CartesianLiftNotation.πⱽ (Rᴰ ^opᴰᴰ) σ₂!R)
              (_ , displayedInj₂)
            assemble-injection₂ = sym
              (AddCBPVCatⱽ→ᴰ-σ₂ {C = AddCBPV} Rⱽ
                {A₁ = A₁} {A₂ = A₂} (local-obᴰ A₁) (local-obᴰ A₂))

            localElim-σ₂-syn : Path (SynSumTotal A₂)
              (_ , localElim ı-hom .F-homᴰ
                (ı tt , [+I2] {A₂ = A₂} {A₁ = A₁}))
              (_ , BinProductⱽNotation.π₂ (Rᴰ ^opᴰᴰ) sumⱽR RO.⋆ᴰ
                CartesianLiftNotation.πⱽ (Rᴰ ^opᴰᴰ) σ₂!R)
            localElim-σ₂-syn =
              elim-injection₂ ∙ sym assemble-injection₂

            unreindex-σ₂ : Path (TgtSumTotal A₂)
              (_ , BinProductⱽNotation.π₂ (Rᴰ ^opᴰᴰ) sumⱽR RO.⋆ᴰ
                CartesianLiftNotation.πⱽ (Rᴰ ^opᴰᴰ) σ₂!R)
              (_ , BinProductⱽNotation.π₂ (Rᴰ ^opᴰᴰ) sumⱽR DO.⋆ᴰ
                CartesianLiftNotation.πⱽ (Rᴰ ^opᴰᴰ) σ₂!R)
            unreindex-σ₂ = CR.reind-∫≡
              (sym (Functor.F-seq (∫F F)
                (ı tt , seqS (σ₂ⱽ {A₁} {A₂}) idS)
                (ı tt , idS))) _

          opaque
            localElim-σ₁ : Path (TgtSumTotal A₁)
              (_ , localElim ı-hom .F-homᴰ
                (ı tt , [+I1] {A₁ = A₁} {A₂ = A₂}))
              (_ , inj₁ DO.⋆ᴰ lift₁)
            localElim-σ₁ =
              (cong (pushSum {A = A₁}) localElim-σ₁-syn ∙ unreindex-σ₁)
              ∙ DO.⟨ reindexBinCoProductⱽ-σ₁ (Cⱽ .fst .fst) (∫F F)
                      (σ₁! .fst) (σ₂! .fst) sumⱽ ⟩⋆⟨
                  reindexOpcartesianLift-πⱽ (Cⱽ .fst .fst) (∫F F)
                    (_ , σ₁ⱽ {A₁} {A₂}) (local-obᴰ A₁) σ₁! ⟩

            localElim-σ₂ : Path (TgtSumTotal A₂)
              (_ , localElim ı-hom .F-homᴰ
                (ı tt , [+I2] {A₂ = A₂} {A₁ = A₁}))
              (_ , inj₂ DO.⋆ᴰ lift₂)
            localElim-σ₂ =
              (cong (pushSum {A = A₂}) localElim-σ₂-syn ∙ unreindex-σ₂)
              ∙ DO.⟨ reindexBinCoProductⱽ-σ₂ (Cⱽ .fst .fst) (∫F F)
                      (σ₁! .fst) (σ₂! .fst) sumⱽ ⟩⋆⟨
                  reindexOpcartesianLift-πⱽ (Cⱽ .fst .fst) (∫F F)
                    (_ , σ₂ⱽ {A₁} {A₂}) (local-obᴰ A₂) σ₂! ⟩

            localElim-σ₁ⱽ : Path (TgtSumTotal A₁)
              (_ , localElim ı-hom .F-homᴰ (ı tt , σ₁ⱽ {A₁} {A₂}))
              (_ , inj₁ DO.⋆ᴰ lift₁)
            localElim-σ₁ⱽ =
              (λ i → ∫F (F ^opFⱽ) ⟪ ı tt , σ₁ⱽ≡[+I1] {A₁} {A₂} i ⟫
                   , localElim ı-hom .F-homᴰ (ı tt , σ₁ⱽ≡[+I1] {A₁} {A₂} i))
              ∙ localElim-σ₁

            localElim-σ₂ⱽ : Path (TgtSumTotal A₂)
              (_ , localElim ı-hom .F-homᴰ (ı tt , σ₂ⱽ {A₁} {A₂}))
              (_ , inj₂ DO.⋆ᴰ lift₂)
            localElim-σ₂ⱽ =
              (λ i → ∫F (F ^opFⱽ) ⟪ ı tt , σ₂ⱽ≡[+I2] {A₁} {A₂} i ⟫
                   , localElim ı-hom .F-homᴰ (ı tt , σ₂ⱽ≡[+I2] {A₁} {A₂} i))
              ∙ localElim-σ₂
