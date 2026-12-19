-- A canonicity proof for CBPV enriched in an algebraic theory.
--
-- The global sections/Points functor preserves value coproducts and
-- F.
--
-- As a corollary we get canonicity for any finite coproduct of 1:
-- Free n → Comp (F ⌈ n ⌉) is an isomorphism of algebras

{-# OPTIONS --prop --lossy-unification #-}
module Gluing.CBPV.Model.MultiplicativeAdditive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
  using (Iso; compIso; invIso; LiftIso; _Iso⟨_⟩_; _∎Iso)
open import Cubical.Foundations.Structure

open import Cubical.Prop

open import Cubical.Data.Bool as Bool hiding (elim)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit

open import Cubical.Algebra.Theory.Base

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Isomorphism.More
import Cubical.Categories.Isomorphism as CatIso
open import Cubical.Categories.Instances.TotalCategory hiding (elim)
open import Cubical.Categories.Instances.WalkingArrow
  renaming (WalkingArrow to KIND; Vertex to Kind; l to 𝒱; r to 𝒞;
    ≤Vertex to ≤Kind)
open import Cubical.Categories.Presheaf.Representable.More

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Section.Base
  renaming (Section to DisplayedSection)
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Enrichment.Model
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Model.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.GenElt.Model
open import
  Cubical.Categories.Displayed.CBPV.Unary.Instances.Free.ModelEnriched.MultiplicativeAdditive
open import Cubical.Categories.Displayed.Instances.Algebra.Model

open Category
open Functor
open Functorᴰ
open DisplayedSection

private
  variable
    ℓO ℓA ℓE ℓEA : Level

module BoolModelSyntax
  (T : Theory ℓO ℓA ℓE ℓEA)
  where
  open Theory T

  private
    L = ModelLevel T

  LiftBool : hSet L
  LiftBool = Lift L Bool , isOfHLevelLift 2 isSetBool

  data BaseTy (k : Kind) : Type L where

  open CBPV T BaseTy

  data FUN : ∀ {k₁ k₂} → ≤Kind k₁ k₂
    → Ob k₁ → Ob k₂ → Type L where

  open Terms FUN public

  UnitTy BoolTy : VTy
  UnitTy = [1]
  BoolTy = UnitTy [+] UnitTy

  FBoolTy : Ob 𝒞
  FBoolTy = [F] BoolTy

  tru fls : Tm tt UnitTy BoolTy
  tru = [+I1]
  fls = [+I2]

  quoteBool : Bool → Tm tt UnitTy BoolTy
  quoteBool false = fls
  quoteBool true = tru

  pts : Functorⱽ (MultAddCBPV .fst .fst) (ModelCBPV T .fst)
  pts = points T (MultAddCBPV .fst .fst) CBPVModel UnitTy

  module Fundamental = LocalElim pts (ModelGenEltAddⱽ T) (ModelCBPVModel T)
    (pointsPreservesModel T (MultAddCBPV .fst .fst) CBPVModel UnitTy)
    (ModelGenEltModel T)

  baseObject : ∀ {k} (X : BaseTy k)
    → Categoryᴰ.ob[_] (ChosenReindCategoryᴰ.Cᴰ (ModelGenElt T))
        (k , pts .F-obᴰ (gen X))
  baseObject ()

  fundamentalLemma :
    DisplayedSection (∫F pts) (ChosenReindCategoryᴰ.Cᴰ (ModelGenElt T))
  fundamentalLemma = Fundamental.localElim baseObject λ ()

  LRCarrier : ∀ {k} (Γ : Ob k) → Type L
  LRCarrier {k = 𝒱} Γ = ⟨ Fundamental.local-obᴰ baseObject Γ .fst ⟩
  LRCarrier {k = 𝒞} Γ = ⟨ Fundamental.local-obᴰ baseObject Γ .fst .fst ⟩

  LRTerm : ∀ {k} {Γ : Ob k} → LRCarrier Γ → Tm tt UnitTy Γ
  LRTerm {k = 𝒱} {Γ} = Fundamental.local-obᴰ baseObject Γ .snd
  LRTerm {k = 𝒞} {Γ} = Fundamental.local-obᴰ baseObject Γ .snd .fst

  LogicalRelation : ∀ {k} (Γ : Ob k) → Tm tt UnitTy Γ → Type L
  LogicalRelation Γ = fiber (LRTerm {Γ = Γ})

  canonical : ∀ {k} {Γ : Ob k} (M : Tm tt UnitTy Γ) → LogicalRelation Γ M
  canonical {k = 𝒱} M =
    run .fst .snd idS , (λ i → run .snd i .snd idS) ∙ IdLS M
    where run = fundamentalLemma .F-homᴰ (_ , M)
  canonical {k = 𝒞} M =
    run .fst .snd idS , (λ i → run .snd i .snd idS) ∙ IdLS M
    where run = fundamentalLemma .F-homᴰ (_ , M)

  Val : VTy → hSet L
  Val A = pts .F-obᴰ A

  Val1≅Unit : Iso ⟨ Val UnitTy ⟩ (Unit* {L})
  Val1≅Unit =
    pointsPreserveTerminal T (MultAddCBPV .fst .fst) CBPVModel UnitTy
      value-terminalⱽ

  module PointsPreserve+ (A B : VTy) where
    join : ⟨ Val A ⟩ ⊎ ⟨ Val B ⟩ → ⟨ Val (A [+] B) ⟩
    join = Sum.rec (λ V → seqS V [+I1]) (λ V → seqS V [+I2])

    splitRelated : ∀ {V} → LogicalRelation (A [+] B) V
      → ⟨ Val A ⟩ ⊎ ⟨ Val B ⟩
    splitRelated (inl a , _) = inl (LRTerm {Γ = A} a)
    splitRelated (inr b , _) = inr (LRTerm {Γ = B} b)

    join-splitRelated : ∀ {V} (Vᴰ : LogicalRelation (A [+] B) V)
      → join (splitRelated Vᴰ) ≡ V
    join-splitRelated (inl a , p) =
      sym (cong (seqS (LRTerm {Γ = A} a)) σ₁ⱽ≡[+I1]) ∙ p
    join-splitRelated (inr b , p) =
      sym (cong (seqS (LRTerm {Γ = B} b)) σ₂ⱽ≡[+I2]) ∙ p

    split : ⟨ Val (A [+] B) ⟩ → ⟨ Val A ⟩ ⊎ ⟨ Val B ⟩
    split V = splitRelated (canonical V)

    join-split : ∀ V → join (split V) ≡ V
    join-split V = join-splitRelated (canonical V)

    split-join : ∀ V → split (join V) ≡ V
    split-join (inl V) = cong inl (canonical V .snd)
    split-join (inr V) = cong inr (canonical V .snd)

    pointsPreserve+ : Iso (⟨ Val A ⟩ ⊎ ⟨ Val B ⟩) ⟨ Val (A [+] B) ⟩
    pointsPreserve+ .Iso.fun = join
    pointsPreserve+ .Iso.inv = split
    pointsPreserve+ .Iso.sec = join-split
    pointsPreserve+ .Iso.ret = split-join

  module PointsPreserveF (A : VTy) where
    CompFA : Category.ob (MODEL T L)
    CompFA = ModelEnrichmentModel CBPV T CBPVModel UnitTy ([F] A)

    FreeValA : Category.ob (MODEL T L)
    FreeValA = FreeModel ⟨ Val A ⟩

    LRA = Fundamental.local-obᴰ baseObject A

    module FreeA = UniversalElementNotation (MODELFree T (Val A))
    module Free∫ = UniversalElementNotation (MODELFree T (LRA .fst))

    h : MODEL T L [ Free∫.vertex , CompFA ]
    h = Free∫.intro (λ x → seqS (LRA .snd x) retⱽ)

    recA : MODEL T L [ FreeValA , CompFA ]
    recA = FreeA.intro (λ V → seqS {k≤' = tt} V [ret])

    recAβ : ∀ V → recA .fst (var V) ≡ seqS V [ret]
    recAβ = funExt⁻ (FreeA.β {c = CompFA} {p = λ V → seqS V [ret]})

    section∫ : ⟨ CompFA .fst ⟩ → ⟨ Free∫.vertex .fst ⟩
    section∫ M = canonical M .fst

    h-section∫ : ∀ M → h .fst (section∫ M) ≡ M
    h-section∫ M = canonical M .snd

    section∫Homo : MODEL T L [ CompFA , Free∫.vertex ]
    section∫Homo .fst = section∫
    section∫Homo .snd op γ op⟨γ⟩ op∘γ≡op⟨γ⟩ = cong section∫ op∘γ≡op⟨γ⟩

    Freeπ₁ : MODEL T L [ Free∫.vertex , FreeValA ]
    Freeπ₁ = Free∫.intro (λ x → var (LRA .snd x))

    Freeπ₁β : ∀ x → Freeπ₁ .fst (var x) ≡ var (LRA .snd x)
    Freeπ₁β = funExt⁻ (Free∫.β {c = FreeValA} {p = λ x → var (LRA .snd x)})

    Freeπ₁-recA : (Freeπ₁ ⋆⟨ MODEL T L ⟩ recA) ≡ h
    Freeπ₁-recA = Free∫.extensionality (funExt λ x →
      cong (recA .fst) (Freeπ₁β x) ∙ recAβ (LRA .snd x)
      ∙ cong (seqS (LRA .snd x)) (sym retⱽ≡[ret]))

    sectionA : ⟨ CompFA .fst ⟩ → ⟨ FreeValA .fst ⟩
    sectionA M = Freeπ₁ .fst (section∫ M)

    sectionAHomo : MODEL T L [ CompFA , FreeValA ]
    sectionAHomo = section∫Homo ⋆⟨ MODEL T L ⟩ Freeπ₁

    recA-sectionA : ∀ M → recA .fst (sectionA M) ≡ M
    recA-sectionA M =
      funExt⁻ (cong fst Freeπ₁-recA) (section∫ M) ∙ h-section∫ M

    sectionA-ret : ∀ V → sectionA (seqS V [ret]) ≡ var V
    sectionA-ret V = Freeπ₁β (canonical V .fst)
      ∙ cong {B = λ _ → ⟨ FreeValA .fst ⟩} var (canonical V .snd)

    sectionA-recA :
      (recA ⋆⟨ MODEL T L ⟩ sectionAHomo) ≡ Category.id (MODEL T L)
    sectionA-recA = FreeA.extensionality (funExt λ V →
      cong sectionA (recAβ V) ∙ sectionA-ret V)

    pointsPreserveF : CatIso (MODEL T L) FreeValA CompFA
    pointsPreserveF .fst = recA
    pointsPreserveF .snd .isIso.inv = sectionAHomo
    pointsPreserveF .snd .isIso.sec =
      isFaithfulMODELForget T _ _ _ _ (funExt recA-sectionA)
    pointsPreserveF .snd .isIso.ret = sectionA-recA

  private
    module PF = PointsPreserveF BoolTy

    Bool≅Unit⊎Unit : Iso (Lift L Bool) (Unit* {L} ⊎ Unit* {L})
    Bool≅Unit⊎Unit =
      Lift L Bool
        Iso⟨ invIso LiftIso ⟩
      Bool
        Iso⟨ invIso Iso-⊤⊎⊤-Bool ⟩
      Unit ⊎ Unit
        Iso⟨ ⊎Iso LiftIso LiftIso ⟩
      Unit* ⊎ Unit*
        ∎Iso

  Bool≅ValBool : Iso (Lift L Bool) ⟨ Val BoolTy ⟩
  Bool≅ValBool = compIso Bool≅Unit⊎Unit
    (compIso (⊎Iso (invIso Val1≅Unit) (invIso Val1≅Unit))
      (PointsPreserve+.pointsPreserve+ UnitTy UnitTy))

  private
    Bool≅ValBool-quote : ∀ b
      → Bool≅ValBool .Iso.fun b ≡ quoteBool (lower b)
    Bool≅ValBool-quote (lift false) =
      cong (λ V → seqS V fls) (sym ([1η] idS)) ∙ IdLS fls
    Bool≅ValBool-quote (lift true) =
      cong (λ V → seqS V tru) (sym ([1η] idS)) ∙ IdLS tru

  FreeBoolMODEL : Category.ob (MODEL T L)
  FreeBoolMODEL = FreeModel ⟨ LiftBool ⟩

  private
    module P+ = PointsPreserve+ UnitTy UnitTy

    freeBool≅Val : CatIso (MODEL T L) FreeBoolMODEL PF.FreeValA
    freeBool≅Val = FreeMODELIso T {X = LiftBool} {Y = Val BoolTy} Bool≅ValBool

    decodeGen : ⟨ PF.LRA .fst ⟩ → ⟨ FreeBoolMODEL .fst ⟩
    decodeGen x =
      var (Bool≅ValBool .Iso.inv (P+.join (P+.splitRelated (x , refl))))

    decodeBool : MODEL T L [ PF.Free∫.vertex , FreeBoolMODEL ]
    decodeBool = PF.Free∫.intro decodeGen

    decodeBool≡ : decodeBool
      ≡ PF.Freeπ₁ ⋆⟨ MODEL T L ⟩ freeBool≅Val .snd .isIso.inv
    decodeBool≡ = PF.Free∫.extensionality (funExt λ x →
      funExt⁻ (PF.Free∫.β {c = FreeBoolMODEL} {p = decodeGen}) x
      ∙ cong (λ V → var (Bool≅ValBool .Iso.inv V))
          (P+.join-splitRelated (x , refl))
      ∙ sym (cong (freeBool≅Val .snd .isIso.inv .fst) (PF.Freeπ₁β x)))

  freeBool≅Syntax : CatIso (MODEL T L) FreeBoolMODEL PF.CompFA
  freeBool≅Syntax = improveCatIso (CatIso.⋆Iso freeBool≅Val PF.pointsPreserveF)
    (_ , refl)
    (_ , sym (cong (λ g → PF.section∫Homo ⋆⟨ MODEL T L ⟩ g) decodeBool≡
      ∙ sym (MODEL T L .⋆Assoc _ _ _)))

  private
    interpretβ : ∀ b
      → freeBool≅Syntax .fst .fst (var b) ≡ seqS (quoteBool (lower b)) [ret]
    interpretβ b = PF.recAβ (Bool≅ValBool .Iso.fun b)
      ∙ cong (λ V → seqS V [ret]) (Bool≅ValBool-quote b)

  unquote-FBool : Tm tt UnitTy ([F] BoolTy) → ⟨ FreeBoolMODEL .fst ⟩
  unquote-FBool = freeBool≅Syntax .snd .isIso.inv .fst
