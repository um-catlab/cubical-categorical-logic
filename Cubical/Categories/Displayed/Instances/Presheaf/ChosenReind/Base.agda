{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Presheaf.ChosenReind.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.More hiding (rectify)
open import Cubical.Foundations.Equiv.Dependent.More

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Functor.Base
open import Cubical.Categories.Displayed.Instances.Functor.ChosenReind
open import Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Base

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

open Functor
open Functorᴰ
open NatTrans
open NatTransᴰ

module _ {C : Category ℓC ℓC'} (Cᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ')
  (ℓP ℓPᴰ : Level) where
  private
    module C = Category C
    module Cᴰ = ChosenReindNotation Cᴰ

  CRPresheafᴰ : Presheaf C ℓP → Type _
  CRPresheafᴰ P =
    Functorᴰ P (Cᴰ.Cᴰ ^opᴰ) (CRSETᴰ ℓP ℓPᴰ .ChosenReindCategoryᴰ.Cᴰ)

  CRPRESHEAFᴰ : ChosenReindCategoryᴰ (PresheafCategory C ℓP) _ _
  CRPRESHEAFᴰ = FUNCTORᴰReind (Cᴰ.Cᴰ ^opᴰ) (CRSETᴰ ℓP ℓPᴰ)

  module CRPresheafᴰNotation {P : Presheaf C ℓP} (Pᴰ : CRPresheafᴰ P) where
    private
      module P = Functor P

    ob : ∀ {x} → Cᴰ.ob[ x ] → CRSetᴰ ℓPᴰ (P ⟅ x ⟆)
    ob = Pᴰ .F-obᴰ

    p[_][_] : ∀ {x} → Cᴰ.ob[ x ] → ⟨ P ⟅ x ⟆ ⟩ → Type ℓPᴰ
    p[ xᴰ ][ p ] = ⟨ ob xᴰ .fst p ⟩

    ∫p[_] : ∀ {x} → Cᴰ.ob[ x ] → Type _
    ∫p[ xᴰ ] = Σ[ p ∈ _ ] p[ xᴰ ][ p ]

    reind : ∀ {x} {xᴰ : Cᴰ.ob[ x ]} {p p'}
      → p ≡ p' → p[ xᴰ ][ p ] → p[ xᴰ ][ p' ]
    reind {xᴰ = xᴰ} = reindCR (ob xᴰ)

    ∫reind : ∀ {x} {xᴰ : Cᴰ.ob[ x ]} {p p'} (e : p ≡ p') (a : p[ xᴰ ][ p ])
      → Path ∫p[ xᴰ ] (p' , reind e a) (p , a)
    ∫reind {xᴰ = xᴰ} = ∫reindCR (ob xᴰ)

    rectify : ∀ {x} {xᴰ : Cᴰ.ob[ x ]} {p} {a b : p[ xᴰ ][ p ]}
      → Path ∫p[ xᴰ ] (p , a) (p , b) → a ≡ b
    rectify {xᴰ = xᴰ} = ∫rectify (ob xᴰ)

    act : ∀ {x y} {f : C [ y , x ]} {xᴰ yᴰ} → Cᴰ.Hom[ f ][ yᴰ , xᴰ ]
      → ∀ p → p[ xᴰ ][ p ] → p[ yᴰ ][ (P ⟪ f ⟫) p ]
    act fᴰ = Pᴰ .F-homᴰ fᴰ

    ∫act : ∀ {x y} {f : C [ y , x ]} {xᴰ yᴰ} → Cᴰ.Hom[ f ][ yᴰ , xᴰ ]
      → ∫p[ xᴰ ] → ∫p[ yᴰ ]
    ∫act {f = f} fᴰ (p , a) = (P ⟪ f ⟫) p , act fᴰ p a

    ∫act-id : ∀ {x} {xᴰ : Cᴰ.ob[ x ]} (pa : ∫p[ xᴰ ])
      → ∫act Cᴰ.idᴰ pa ≡ pa
    ∫act-id (p , a) i = P.F-id i p , Pᴰ .F-idᴰ i p a

    ∫act-seq : ∀ {x y z} {f : C [ y , x ]} {g : C [ z , y ]} {xᴰ yᴰ zᴰ}
      (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]) (gᴰ : Cᴰ.Hom[ g ][ zᴰ , yᴰ ])
      (pa : ∫p[ xᴰ ])
      → ∫act (gᴰ Cᴰ.⋆ᴰ fᴰ) pa ≡ ∫act gᴰ (∫act fᴰ pa)
    ∫act-seq fᴰ gᴰ (p , a) i = P.F-seq _ _ i p , Pᴰ .F-seqᴰ fᴰ gᴰ i p a

    ∫act-reind : ∀ {x y} {f : C [ y , x ]} {xᴰ yᴰ}
      (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]) {p p'} (e : p ≡ p') (a : p[ xᴰ ][ p ])
      → Path ∫p[ yᴰ ] (∫act fᴰ (p' , reind e a)) (∫act fᴰ (p , a))
    ∫act-reind fᴰ e a = cong (∫act fᴰ) (∫reind e a)

  module _ {P : Presheaf C ℓP}
    (ob : ∀ {x} → Cᴰ.ob[ x ] → CRSetᴰ ℓPᴰ (P ⟅ x ⟆))
    (act : ∀ {x y} {f : C [ y , x ]} {xᴰ yᴰ} → Cᴰ.Hom[ f ][ yᴰ , xᴰ ]
      → ∀ p → ⟨ ob xᴰ .fst p ⟩ → ⟨ ob yᴰ .fst ((P ⟪ f ⟫) p) ⟩)
    where
    private
      module P = Functor P
      ∫ob : ∀ {x} → Cᴰ.ob[ x ] → Type _
      ∫ob xᴰ = Σ[ p ∈ ⟨ P ⟅ _ ⟆ ⟩ ] ⟨ ob xᴰ .fst p ⟩
      ∫act : ∀ {x y} {f : C [ y , x ]} {xᴰ yᴰ} → Cᴰ.Hom[ f ][ yᴰ , xᴰ ]
        → ∫ob xᴰ → ∫ob yᴰ
      ∫act {f = f} fᴰ (p , a) = (P ⟪ f ⟫) p , act fᴰ p a

    mkCRPresheafᴰ :
      (∀ {x} {xᴰ : Cᴰ.ob[ x ]} (pa : ∫ob xᴰ) → ∫act Cᴰ.idᴰ pa ≡ pa)
      → (∀ {x y z} {f : C [ y , x ]} {g : C [ z , y ]} {xᴰ yᴰ zᴰ}
          (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]) (gᴰ : Cᴰ.Hom[ g ][ zᴰ , yᴰ ])
          (pa : ∫ob xᴰ)
          → ∫act (gᴰ Cᴰ.⋆ᴰ fᴰ) pa ≡ ∫act gᴰ (∫act fᴰ pa))
      → CRPresheafᴰ P
    mkCRPresheafᴰ act-id act-seq .F-obᴰ = ob
    mkCRPresheafᴰ act-id act-seq .F-homᴰ = act
    mkCRPresheafᴰ act-id act-seq .F-idᴰ {x} {xᴰ} i p a =
      hSetReasoning.rectifyOut (P ⟅ x ⟆) (λ p → ⟨ ob xᴰ .fst p ⟩)
        {e' = λ j → P.F-id j p} (act-id (p , a)) i
    mkCRPresheafᴰ act-id act-seq .F-seqᴰ {z = z} {zᴰ = zᴰ} fᴰ gᴰ i p a =
      hSetReasoning.rectifyOut (P ⟅ z ⟆) (λ p → ⟨ ob zᴰ .fst p ⟩)
        {e' = λ j → P.F-seq _ _ j p} (act-seq fᴰ gᴰ (p , a)) i

  module _ {P Q : Presheaf C ℓP} {α : P ⇒ Q}
    {Pᴰ : CRPresheafᴰ P} {Qᴰ : CRPresheafᴰ Q} where
    private
      module P = CRPresheafᴰNotation Pᴰ
      module Q = CRPresheafᴰNotation Qᴰ
    module _ (N-ob : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) p → P.p[ xᴰ ][ p ]
        → Q.p[ xᴰ ][ (α ⟦ x ⟧) p ]) where
      private
        ∫N-ob : ∀ {x} {xᴰ : Cᴰ.ob[ x ]} → P.∫p[ xᴰ ] → Q.∫p[ xᴰ ]
        ∫N-ob {x} {xᴰ} (p , a) = (α ⟦ x ⟧) p , N-ob xᴰ p a

      mkCRNatTransᴰ :
        (∀ {x y} {f : C [ y , x ]} {xᴰ yᴰ} (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ])
          (pa : P.∫p[ xᴰ ]) → ∫N-ob (P.∫act fᴰ pa) ≡ Q.∫act fᴰ (∫N-ob pa))
        → NatTransᴰ α Pᴰ Qᴰ
      mkCRNatTransᴰ nat .N-obᴰ = N-ob
      mkCRNatTransᴰ nat .N-homᴰ {y = y} {f = f} {yᴰ = yᴰ} fᴰ i p a =
        hSetReasoning.rectifyOut (Q ⟅ y ⟆) (λ q → Q.p[ yᴰ ][ q ])
          {e' = λ j → α .N-hom f j p} (nat fᴰ (p , a)) i
