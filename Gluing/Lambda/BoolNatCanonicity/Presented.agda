{-# OPTIONS --lossy-unification #-}
module Gluing.Lambda.BoolNatCanonicity.Presented where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure hiding (⟨_⟩)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels

import Cubical.Data.Equality as Eq
open import Cubical.Data.Bool as Bool
open import Cubical.Data.Nat as Nat
open import Cubical.Data.Unit
open import Cubical.Relation.Nullary
open import Cubical.Data.Sigma
open import Cubical.HITs.SetQuotients as Quo hiding (elim)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Cartesian.More

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.ChosenReind
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.ExponentialD
  using (module ExponentialᴰNotation)
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Sets

open import Cubical.Categories.Instances.Free.Lambda.ArrowOnly

open import Gluing.Canonicity

open Category
open Functor
open Section

data OB : Type where
  bool nat : OB

module _ where
  open Lambda⇒Ty OB
  data FunSym (A : Ty) : Type ℓ-zero where
    tr fl : A Eq.≡ ↑ bool → FunSym A
    ze : A Eq.≡ ↑ nat → FunSym A
    su : A Eq.≡ (↑ nat [⇒] ↑ nat) → FunSym A
    iszero : A Eq.≡ (↑ nat [⇒] ↑ bool) → FunSym A

open Lambda⇒/≈ OB FunSym

[tr] [fl] : Tm [] (x: (↑ bool))
[tr] = gen (tr Eq.refl)
[fl] = gen (fl Eq.refl)

[ze] : Tm [] (x: (↑ nat))
[ze] = gen (ze Eq.refl)

[su] : Tm [] (x: (↑ nat [⇒] ↑ nat))
[su] = gen (su Eq.refl)

[iszero] : Tm [] (x: (↑ nat [⇒] ↑ bool))
[iszero] = gen (iszero Eq.refl)

＂_＂ℕ : ℕ → Tm [] (x: (↑ nat))
＂ n ＂ℕ = iter n (λ M → [APP] [su] M) [ze]

data Axiom : ∀ {A} → Tm [] (x: A) → Tm [] (x: A) → Type where
  iszero-ze : Axiom ([APP] [iszero] [ze]) [tr]
  iszero-su : ∀ M → Axiom ([APP] [iszero] ([APP] [su] M)) [fl]

LAMBDA/AX = LAMBDA/≈ Axiom

Pts : Functor LAMBDA/AX (SET _)
Pts = LAMBDA/AX [ [] ,-]

private
  F-× : ∀ A → preservesProvidedBinProductsWith Pts (EXTENSION≈ Axiom A)
  F-× A Γ = CorepCartesian-at LAMBDA/AX (EXTENSION≈ Axiom A Γ)

module Glue = Motive Axiom SETCC Pts F-× SETGenEltCCCⱽ
GLUE = Glue.F*Cᴰ .ChosenReindCategoryᴰ.Cᴰ

CanonicalForm : OB → Type
CanonicalForm bool = Bool
CanonicalForm nat = ℕ

isSetCanonicalForm : ∀ A → isSet (CanonicalForm A)
isSetCanonicalForm bool = isSetBool
isSetCanonicalForm nat = isSetℕ

quoteTm : ∀ {A} → CanonicalForm A → Tm [] (x: (↑ A))
quoteTm {bool} b = if b then [tr] else [fl]
quoteTm {nat} n = ＂ n ＂ℕ

quoteCan : ∀ {A} → CanonicalForm A → LAMBDA/AX .Hom[_,_] [] (x: (↑ A))
quoteCan v = [ quoteTm v ]

canLem : ∀ {A} (f : Tm [] A) (γ⊤ : LAMBDA/AX .Hom[_,_] [] [])
  → [ f ] ≡ γ⊤ ⋆⟨ LAMBDA/AX ⟩ [ f ]
canLem f = elimProp (λ _ → squash/ _ _) λ γ⊤ → cong [_]
  (sym (seqIdL _) ∙ cong (λ γ → seqS γ f) ([]η _ ∙ sym ([]η γ⊤)))

ıOb : ∀ A → Categoryᴰ.ob[ GENELT (SET _) ] (Pts ⟅ x: (↑ A) ⟆)
ıOb A = (CanonicalForm A , isSetCanonicalForm A) , quoteCan

seq,x= : ∀ {Θ Δ Γ A} (γ : Tm Θ Δ) (δ : Tm Δ Γ) (M : Tm Δ (x: A))
  → seqS γ (δ ,x= M) ≡ (seqS γ δ ,x= seqS γ M)
seq,x= γ δ M = ,x=η _
  ∙ cong₂ _,x=_ (seqAssoc _ _ _ ∙ cong (seqS γ) wkβ)
    (seqAssoc _ _ _ ∙ cong (seqS γ) varβ)

module _ {A B} (c : Tm [] (x: (A [⇒] B))) where
  applied : Tm ([] ,x: A) (x: B)
  applied = seqS (seqS wk c ,x= var) [app]

  apply≈ : LAMBDA/AX .Hom[_,_] [] (x: A) → LAMBDA/AX .Hom[_,_] [] (x: B)
  apply≈ = Quo.rec squash/ (λ M → [ [APP] c M ])
    (λ M M' r → eq/ _ _ (⋆≈ (,x=≈ (refl≈ c) r) (refl≈ [app])))

  applied≈ : ∀ x → x ⋆⟨ LAMBDA/AX ⟩ [ applied ]
    ≡ apply≈ (x ⋆⟨ LAMBDA/AX ⟩ [ var ])
  applied≈ = elimProp (λ _ → squash/ _ _) λ γ → cong [_]
    (sym (seqAssoc _ _ _)
    ∙ cong (λ δ → seqS δ [app])
      (seq,x= γ (seqS wk c) var
      ∙ cong (_,x= seqS γ var)
        (sym (seqAssoc _ _ _)
          ∙ cong (λ δ → seqS δ c) ([]η _ ∙ sym ([]η idS))
          ∙ seqIdL c)))


module _ {A B : OB} (c : Tm [] (x: (↑ A [⇒] ↑ B)))
  (f : CanonicalForm A → CanonicalForm B)
  (spec : ∀ v → quoteCan (f v) ≡ apply≈ c (quoteCan v))
  where
  gluedBody : Categoryᴰ.Hom[_][_,_] GLUE [ applied c ]
    (Glue.F*BPᴰ (ıOb A) (Glue.F*Termᴰ .fst) .fst) (ıOb B)
  gluedBody .fst z = f (z .fst .snd .fst .fst)
  gluedBody .snd = funExt λ z →
    spec (z .fst .snd .fst .fst)
    ∙ cong (apply≈ c)
      (z .fst .snd .snd
        ∙ cong (λ p → p ⋆⟨ LAMBDA/AX ⟩ [ var ]) (sym (z .snd)))
    ∙ sym (applied≈ c (z .fst .fst .fst .snd))

module _ {A B : OB} (k : FunSym (↑ A [⇒] ↑ B))
  (f : CanonicalForm A → CanonicalForm B)
  (spec : ∀ v → quoteCan (f v) ≡ apply≈ (gen k) (quoteCan v))
  where
  private
    module ⇒ᴰ = ExponentialᴰNotation (EXPONENTIALS≈ Axiom (↑ A) (↑ B))
      (Glue.F*Expᴰ (ıOb A) (ıOb B))
  gluedConstant : ConstantHom Axiom SETCC Pts F-× SETGenEltCCCⱽ ıOb k
  gluedConstant = ChosenReindNotation.reind Glue.F*Cᴰ
    (cong [_] (sym (⇒η (gen k))))
    (⇒ᴰ.λᴰ (gluedBody (gen k) f spec))

ıc : ∀ {A} (f : FunSym A)
  → ConstantHom Axiom SETCC Pts F-× SETGenEltCCCⱽ ıOb f
ıc (tr Eq.refl) = (λ _ → true) , funExt λ _ → canLem [tr] _
ıc (fl Eq.refl) = (λ _ → false) , funExt λ _ → canLem [fl] _
ıc (ze Eq.refl) = (λ _ → zero) , funExt λ _ → canLem [ze] _
ıc (su Eq.refl) = gluedConstant (su Eq.refl) suc λ _ → refl
ıc (iszero Eq.refl) = gluedConstant (iszero Eq.refl) isZero λ where
  zero → sym (eq/ _ _ (ax iszero-ze))
  (suc n) → sym (eq/ _ _ (ax (iszero-su ＂ n ＂ℕ)))

CAN : Section Pts (GENELT (SET _))
CAN = elimLocal≈ Axiom SETCC Pts F-× SETGenEltCCCⱽ ıOb ıc λ where
  iszero-ze → ΣPathPProp (λ _ → isSetΠ (λ _ → squash/) _ _) refl
  (iszero-su M) → ΣPathPProp (λ _ → isSetΠ (λ _ → squash/) _ _) refl

can : ∀ {A} (M : LAMBDA/AX .Hom[_,_] [] (x: (↑ A))) → fiber quoteCan M
can {A} M = canonicalize [] CAN (_ , refl) {x: (↑ A)} M

eval : ∀ {A} → Tm [] (x: (↑ A)) → CanonicalForm A
eval M = can [ M ] .fst

evalNat : ∀ n → eval ＂ n ＂ℕ ≡ n
evalNat zero = refl
evalNat (suc n) = cong suc (evalNat n)

canonicalBool : Iso Bool (LAMBDA/AX .Hom[_,_] [] (x: (↑ bool)))
canonicalBool .Iso.fun = quoteCan
canonicalBool .Iso.inv M = can M .fst
canonicalBool .Iso.sec M = can M .snd
canonicalBool .Iso.ret = Bool.elim refl refl

canonicalNat : Iso ℕ (LAMBDA/AX .Hom[_,_] [] (x: (↑ nat)))
canonicalNat .Iso.fun = quoteCan
canonicalNat .Iso.inv M = can M .fst
canonicalNat .Iso.sec M = can M .snd
canonicalNat .Iso.ret = evalNat

consistent : ¬ (quoteCan {bool} true ≡ quoteCan false)
consistent p = true≢false (isoFunInjective canonicalBool true false p)

private
  module Examples where
    _ : eval ([APP] [iszero] ＂ 3 ＂ℕ) ≡ false
    _ = refl

    _ : eval ([APP] [iszero] ([APP] ([λ] var) [ze])) ≡ true
    _ = refl

    _ : eval ([APP] [su] ([APP] ([λ] ([APP] (seqS wk [su]) var)) ＂ 2 ＂ℕ))
      ≡ 4
    _ = refl
