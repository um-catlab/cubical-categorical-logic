{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Presheaf.ChosenReind.Cartesian
  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Foundations.More hiding (rectify)
open import Cubical.Foundations.Equiv.Dependent.More
open import Cubical.Foundations.Equiv.Dependent.ReindOver

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Functor.Base
open import Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Base
open import Cubical.Categories.Displayed.Instances.Presheaf.ChosenReind.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Limits.CartesianV'

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

open Functor
open Functorᴰ
open NatTrans
open NatTransᴰ
open Iso

module _ {C : Category ℓC ℓC'} (Cᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ')
  (ℓP ℓPᴰ : Level) where
  private
    module C = Category C
    module Cᴰ = ChosenReindNotation Cᴰ
    𝓟ᴰ = CRPRESHEAFᴰ Cᴰ ℓP ℓPᴰ
    module 𝓟ᴰ = ChosenReindNotation 𝓟ᴰ
    D = CRSETᴰ ℓP ℓPᴰ .ChosenReindCategoryᴰ.Cᴰ
    module Pshᴰ {P : Presheaf C ℓP} (Pᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ P) =
      CRPresheafᴰNotation Cᴰ ℓP ℓPᴰ Pᴰ

  module _ {P Q : Presheaf C ℓP}
    {Pᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ P} {Qᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ Q} where
    private
      module P = Pshᴰ Pᴰ
      module Q = Pshᴰ Qᴰ
    ∫N-ob : {α : P ⇒ Q} → NatTransᴰ α Pᴰ Qᴰ
      → ∀ {x} {xᴰ : Cᴰ.ob[ x ]} → P.∫p[ xᴰ ] → Q.∫p[ xᴰ ]
    ∫N-ob {α} αᴰ {x} {xᴰ} (p , a) = (α ⟦ x ⟧) p , αᴰ .N-obᴰ xᴰ p a

    CRNatTransᴰPathP : {α β : P ⇒ Q} (e : α ≡ β)
      {αᴰ : NatTransᴰ α Pᴰ Qᴰ} {βᴰ : NatTransᴰ β Pᴰ Qᴰ}
      → (∀ {x} (xᴰ : Cᴰ.ob[ x ]) (pa : P.∫p[ xᴰ ])
          → ∫N-ob αᴰ pa ≡ ∫N-ob βᴰ pa)
      → PathP (λ i → NatTransᴰ (e i) Pᴰ Qᴰ) αᴰ βᴰ
    CRNatTransᴰPathP e h = makeNatTransPathᴰ (Cᴰ.Cᴰ ^opᴰ) D e
      λ i {c} cᴰ p a →
        hSetReasoning.rectifyOut (Q ⟅ c ⟆) (λ q → Q.p[ cᴰ ][ q ])
          {e' = λ j → e j .N-ob c p} (h cᴰ (p , a)) i

  ⊤ᴰ : (P : Presheaf C ℓP) → CRPresheafᴰ Cᴰ ℓP ℓPᴰ P
  ⊤ᴰ P .F-obᴰ xᴰ = (λ _ → Unit* , isSetUnit*) , constReindOver
  ⊤ᴰ P .F-homᴰ fᴰ _ _ = tt*
  ⊤ᴰ P .F-idᴰ = refl
  ⊤ᴰ P .F-seqᴰ fᴰ gᴰ = refl

  TerminalsⱽCRPRESHEAFᴰ : Terminalsⱽ 𝓟ᴰ
  TerminalsⱽCRPRESHEAFᴰ P .fst = ⊤ᴰ P
  TerminalsⱽCRPRESHEAFᴰ P .snd = Isos→PshIso isos λ _ _ _ _ → refl
    where
    isos : ∀ c → Iso _ Unit
    isos _ .fun _ = tt
    isos _ .inv _ .N-obᴰ _ _ _ = tt*
    isos _ .inv _ .N-homᴰ _ = refl
    isos _ .sec _ = refl
    isos _ .ret h = makeNatTransPathᴰ (Cᴰ.Cᴰ ^opᴰ) D refl refl

  module _ {P Q : Presheaf C ℓP}
    {Pᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ P} {Qᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ Q} where
    private
      module P = Pshᴰ Pᴰ
      module Q = Pshᴰ Qᴰ
    ∫N-hom : {α : P ⇒ Q} (αᴰ : NatTransᴰ α Pᴰ Qᴰ)
      → ∀ {x y} {f : C [ y , x ]} {xᴰ yᴰ} (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ])
        (pa : P.∫p[ xᴰ ])
      → ∫N-ob αᴰ (P.∫act fᴰ pa) ≡ Q.∫act fᴰ (∫N-ob αᴰ pa)
    ∫N-hom {α} αᴰ {f = f} fᴰ (p , a) i =
      α .N-hom f i p , αᴰ .N-homᴰ fᴰ i p a

  _×ᴰ_ : ∀ {P} → CRPresheafᴰ Cᴰ ℓP ℓPᴰ P → CRPresheafᴰ Cᴰ ℓP ℓPᴰ P
    → CRPresheafᴰ Cᴰ ℓP ℓPᴰ P
  (Pᴰ ×ᴰ Qᴰ) .F-obᴰ xᴰ .fst p =
    (Pshᴰ.p[_][_] Pᴰ xᴰ p × Pshᴰ.p[_][_] Qᴰ xᴰ p)
    , isSet× (Pᴰ .F-obᴰ xᴰ .fst p .snd) (Qᴰ .F-obᴰ xᴰ .fst p .snd)
  (Pᴰ ×ᴰ Qᴰ) .F-obᴰ xᴰ .snd =
    ×ReindOver (Pᴰ .F-obᴰ xᴰ .snd) (Qᴰ .F-obᴰ xᴰ .snd)
  (Pᴰ ×ᴰ Qᴰ) .F-homᴰ fᴰ p (a , b) = Pᴰ .F-homᴰ fᴰ p a , Qᴰ .F-homᴰ fᴰ p b
  (Pᴰ ×ᴰ Qᴰ) .F-idᴰ i p (a , b) = Pᴰ .F-idᴰ i p a , Qᴰ .F-idᴰ i p b
  (Pᴰ ×ᴰ Qᴰ) .F-seqᴰ fᴰ gᴰ i p (a , b) =
    Pᴰ .F-seqᴰ fᴰ gᴰ i p a , Qᴰ .F-seqᴰ fᴰ gᴰ i p b

  BinProductsⱽCRPRESHEAFᴰ : BinProductsⱽ 𝓟ᴰ
  BinProductsⱽCRPRESHEAFᴰ Pᴰ Qᴰ .fst = Pᴰ ×ᴰ Qᴰ
  BinProductsⱽCRPRESHEAFᴰ Pᴰ Qᴰ .snd = Isos→PshIso isos λ _ _ _ h →
    ΣPathP
      ( makeNatTransPathᴰ (Cᴰ.Cᴰ ^opᴰ) D refl refl
      , makeNatTransPathᴰ (Cᴰ.Cᴰ ^opᴰ) D refl refl)
    where
    isos : ∀ c → Iso _ _
    isos _ .fun h .fst .N-obᴰ x p r = h .N-obᴰ x p r .fst
    isos _ .fun h .fst .N-homᴰ fᴰ i p r = h .N-homᴰ fᴰ i p r .fst
    isos _ .fun h .snd .N-obᴰ x p r = h .N-obᴰ x p r .snd
    isos _ .fun h .snd .N-homᴰ fᴰ i p r = h .N-homᴰ fᴰ i p r .snd
    isos _ .inv (h₁ , h₂) .N-obᴰ x p r = h₁ .N-obᴰ x p r , h₂ .N-obᴰ x p r
    isos _ .inv (h₁ , h₂) .N-homᴰ fᴰ i p r =
      h₁ .N-homᴰ fᴰ i p r , h₂ .N-homᴰ fᴰ i p r
    isos _ .sec _ = ΣPathP
      ( makeNatTransPathᴰ (Cᴰ.Cᴰ ^opᴰ) D refl refl
      , makeNatTransPathᴰ (Cᴰ.Cᴰ ^opᴰ) D refl refl)
    isos _ .ret _ = makeNatTransPathᴰ (Cᴰ.Cᴰ ^opᴰ) D refl refl

  module _ {P Q : Presheaf C ℓP} (α : P ⇒ Q) (Qᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ Q)
    where
    private
      module Q = Pshᴰ Qᴰ
      module P = Functor P

      ∫along : ∀ {x} {xᴰ : Cᴰ.ob[ x ]} {p p'} {b b'} (e : p ≡ p')
        → Path Q.∫p[ xᴰ ] ((α ⟦ x ⟧) p , b) ((α ⟦ x ⟧) p' , b')
        → Path (Σ[ p ∈ ⟨ P ⟅ x ⟆ ⟩ ] Q.p[ xᴰ ][ (α ⟦ x ⟧) p ]) (p , b) (p' , b')
      ∫along {x} {xᴰ} e t = ΣPathP (e ,
        hSetReasoning.rectifyOut (Q ⟅ x ⟆) (λ q → Q.p[ xᴰ ][ q ])
          {e' = cong (α ⟦ x ⟧) e} t)

      sq : ∀ {x y} (f : C [ y , x ]) (p : ⟨ P ⟅ x ⟆ ⟩)
        → (Q ⟪ f ⟫) ((α ⟦ x ⟧) p) ≡ (α ⟦ y ⟧) ((P ⟪ f ⟫) p)
      sq f p = sym (funExt⁻ (α .N-hom f) p)

    _*ᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ P
    _*ᴰ = mkCRPresheafᴰ Cᴰ ℓP ℓPᴰ
      (λ xᴰ → (λ p → Q.ob xᴰ .fst ((α ⟦ _ ⟧) p))
        , reindexReindOver (α ⟦ _ ⟧) (Q.ob xᴰ .snd))
      (λ {f = f} fᴰ p b → Q.reind (sq f p) (Q.act fᴰ ((α ⟦ _ ⟧) p) b))
      (λ (p , b) → ∫along (funExt⁻ (P.F-id) p)
        (Q.∫reind _ _ ∙ Q.∫act-id ((α ⟦ _ ⟧) p , b)))
      λ {f = f} {g = g} fᴰ gᴰ (p , b) → ∫along (funExt⁻ (P.F-seq f g) p)
        ( Q.∫reind _ _
        ∙ Q.∫act-seq fᴰ gᴰ ((α ⟦ _ ⟧) p , b)
        ∙ sym (Q.∫act-reind gᴰ (sq f p) _)
        ∙ sym (Q.∫reind _ _))

  isFibrationCRPRESHEAFᴰ : isFibration 𝓟ᴰ
  isFibrationCRPRESHEAFᴰ {x = Q} Qᴰ P α .fst = (α *ᴰ) Qᴰ
  isFibrationCRPRESHEAFᴰ {x = Q} Qᴰ P α .snd =
    Isos→PshIso isos λ _ _ _ h →
      CRNatTransᴰPathP refl (λ _ _ → Q.∫reind _ _ ∙ sym (Q.∫reind _ _))
    where
    module Q = Pshᴰ Qᴰ
    isos : ∀ c → Iso _ _
    isos _ .fun h .N-obᴰ = h .N-obᴰ
    isos (R , Rᴰ , k) .fun h .N-homᴰ {f = f} fᴰ i ρ r =
      hSetReasoning.rectifyOut (Q ⟅ _ ⟆) (λ q → Q.p[ _ ][ q ])
        {e' = λ j → (k ⋆⟨ PresheafCategory C ℓP ⟩ α) .N-hom f j ρ}
        (cong (λ (p , b) → (α ⟦ _ ⟧) p , b) (∫N-hom h fᴰ (ρ , r))
          ∙ Q.∫reind _ _) i
    isos _ .inv h .N-obᴰ = h .N-obᴰ
    isos (R , Rᴰ , k) .inv h .N-homᴰ {f = f} fᴰ i ρ r =
      hSetReasoning.rectifyOut (P ⟅ _ ⟆) (λ p → Q.p[ _ ][ (α ⟦ _ ⟧) p ])
        {e' = λ j → k .N-hom f j ρ}
        (ΣPathP (funExt⁻ (k .N-hom f) ρ ,
          hSetReasoning.rectifyOut (Q ⟅ _ ⟆) (λ q → Q.p[ _ ][ q ])
            {e' = λ j → (α ⟦ _ ⟧) (k .N-hom f j ρ)}
            (∫N-hom h fᴰ (ρ , r)
              ∙ sym (Q.∫reind (sym (funExt⁻ (α .N-hom f) ((k ⟦ _ ⟧) ρ))) _))))
        i
    isos _ .sec _ = makeNatTransPathᴰ (Cᴰ.Cᴰ ^opᴰ) D refl refl
    isos _ .ret _ = makeNatTransPathᴰ (Cᴰ.Cᴰ ^opᴰ) D refl refl

  CartesianCategoryⱽCRPRESHEAFᴰ :
    CartesianCategoryⱽ (PresheafCategory C ℓP) _ _
  CartesianCategoryⱽCRPRESHEAFᴰ .CartesianCategoryⱽ.chosenReindCᴰ =
    CRPRESHEAFᴰ Cᴰ ℓP ℓPᴰ
  CartesianCategoryⱽCRPRESHEAFᴰ .CartesianCategoryⱽ.termⱽ =
    TerminalsⱽCRPRESHEAFᴰ
  CartesianCategoryⱽCRPRESHEAFᴰ .CartesianCategoryⱽ.bpⱽ =
    BinProductsⱽCRPRESHEAFᴰ
  CartesianCategoryⱽCRPRESHEAFᴰ .CartesianCategoryⱽ.cartesianLifts =
    isFibrationCRPRESHEAFᴰ
