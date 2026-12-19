{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Presheaf.ChosenReind.Curry where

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
open import
  Cubical.Categories.Displayed.Instances.Presheaf.ChosenReind.Cartesian
import Cubical.Categories.Displayed.Presheaf.Uncurried.Base as Uncurried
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

module _ {ℓB ℓQ} {B : Type ℓB} {Q : B → Type ℓQ} (isSetQ : ∀ b → isSet (Q b))
  (r r' : ReindOver Q) where
  private
    module r = ReindOver r
    module r' = ReindOver r'
    reind≡ : ∀ {b b'} (e : b ≡ b') q → r.reind e q ≡ r'.reind e q
    reind≡ e q =
      sym (fromPathP (r.reind-filler e q)) ∙ fromPathP (r'.reind-filler e q)

  ReindOver≡ : r ≡ r'
  ReindOver≡ i .ReindOver.reind e q = reind≡ e q i
  ReindOver≡ i .ReindOver.reind-filler e q =
    isProp→PathP (λ i → isOfHLevelPathP' 1 (isSetQ _) q (reind≡ e q i))
      (r.reind-filler e q) (r'.reind-filler e q) i

module _ {C : Category ℓC ℓC'} (Cᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ')
  (ℓP ℓPᴰ : Level) {P : Presheaf C ℓP} where
  private
    module C = Category C
    module Cᴰ = ChosenReindNotation Cᴰ
    module P = PresheafNotation P
    module Pshᴰ (Pᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ P) =
      CRPresheafᴰNotation Cᴰ ℓP ℓPᴰ Pᴰ

  UncurryCRPshᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ P → Uncurried.Presheafᴰ P Cᴰ.Cᴰ ℓPᴰ
  UncurryCRPshᴰ Pᴰ .F-ob (x , xᴰ , p) = Pᴰ.ob xᴰ .fst p
    where module Pᴰ = Pshᴰ Pᴰ
  UncurryCRPshᴰ Pᴰ .F-hom (f , fᴰ , e) a = Pᴰ.reind e (Pᴰ.act fᴰ _ a)
    where module Pᴰ = Pshᴰ Pᴰ
  UncurryCRPshᴰ Pᴰ .F-id = funExt λ a →
    Pᴰ.rectify (Pᴰ.∫reind _ _ ∙ Pᴰ.∫act-id (_ , a))
    where module Pᴰ = Pshᴰ Pᴰ
  UncurryCRPshᴰ Pᴰ .F-seq (f , fᴰ , e) (g , gᴰ , e') = funExt λ a →
    Pᴰ.rectify
      ( Pᴰ.∫reind _ _
      ∙ Pᴰ.∫act-seq fᴰ gᴰ (_ , a)
      ∙ sym (Pᴰ.∫act-reind gᴰ e _)
      ∙ sym (Pᴰ.∫reind _ _))
    where module Pᴰ = Pshᴰ Pᴰ

  module _ (Pᴰ' : Uncurried.Presheafᴰ P Cᴰ.Cᴰ ℓPᴰ) where
    private
      module Pᴰ' = Uncurried.PresheafᴰNotation Cᴰ.Cᴰ P Pᴰ'

    formalReindOver : ∀ {x} (xᴰ : Cᴰ.ob[ x ])
      → ReindOver (λ p → ⟨ Pᴰ' .F-ob (x , xᴰ , p) ⟩)
    formalReindOver xᴰ .ReindOver.reind = Pᴰ'.formal-reind
    formalReindOver {x} xᴰ .ReindOver.reind-filler e a =
      hSetReasoning.rectifyOut (P .F-ob x)
        (λ p → ⟨ Pᴰ' .F-ob (x , xᴰ , p) ⟩) {e' = e}
        (sym (Pᴰ'.formal-reind-filler _ a))

    CurryCRPshᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ P
    CurryCRPshᴰ = mkCRPresheafᴰ Cᴰ ℓP ℓPᴰ
      (λ {x} xᴰ → (λ p → Pᴰ' .F-ob (x , xᴰ , p)) , formalReindOver xᴰ)
      (λ fᴰ p a → fᴰ Pᴰ'.⋆ᴰ a)
      (λ (p , a) → Pᴰ'.⋆IdLᴰ a)
      (λ fᴰ gᴰ (p , a) → Pᴰ'.⋆Assocᴰ gᴰ fᴰ a)

    curry-act-refl : ∀ {x y} {xᴰ : Cᴰ.ob[ x ]} {yᴰ : Cᴰ.ob[ y ]}
      {f : C [ y , x ]} (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]) p a
      → CurryCRPshᴰ .F-homᴰ fᴰ p a ≡ Pᴰ' .F-hom (f , fᴰ , refl) a
    curry-act-refl fᴰ p a = refl

    curry-reind-refl : ∀ {x} {xᴰ : Cᴰ.ob[ x ]} {p p'} (e : p ≡ p') a
      → reindCR (CurryCRPshᴰ .F-obᴰ xᴰ) e a
        ≡ Pᴰ' .F-hom (C.id , Cᴰ.idᴰ , P.⋆IdL p ∙ e) a
    curry-reind-refl e a = refl

    uncurry-curry-hom : ∀ {x y} {xᴰ : Cᴰ.ob[ x ]} {yᴰ : Cᴰ.ob[ y ]}
      {f : C [ y , x ]} {p q} (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]) (e : f P.⋆ p ≡ q) a
      → UncurryCRPshᴰ CurryCRPshᴰ .F-hom (f , fᴰ , e) a
        ≡ Pᴰ'.formal-reind e (fᴰ Pᴰ'.⋆ᴰ a)
    uncurry-curry-hom fᴰ e a = refl

    uncurry-curry : UncurryCRPshᴰ CurryCRPshᴰ ≡ Pᴰ'
    uncurry-curry = Functor≡ (λ _ → refl) λ (f , fᴰ , e) → funExt λ a →
      Pᴰ'.rectify (Pᴰ'.≡out (
        Pᴰ'.formal-reind-filler _ _ ∙ sym (Pᴰ'.⋆ᴰ-reind fᴰ e a)))

  module _ (Pᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ P) where
    private
      module Pᴰ = Pshᴰ Pᴰ

    uncurry-hom-refl : ∀ {x y} {xᴰ : Cᴰ.ob[ x ]} {yᴰ : Cᴰ.ob[ y ]}
      {f : C [ y , x ]} {p q} (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]) (e : f P.⋆ p ≡ q) a
      → UncurryCRPshᴰ Pᴰ .F-hom (f , fᴰ , e) a ≡ Pᴰ.reind e (Pᴰ.act fᴰ p a)
    uncurry-hom-refl fᴰ e a = refl

    curry-uncurry-act : ∀ {x y} {xᴰ : Cᴰ.ob[ x ]} {yᴰ : Cᴰ.ob[ y ]}
      {f : C [ y , x ]} (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]) p a
      → CurryCRPshᴰ (UncurryCRPshᴰ Pᴰ) .F-homᴰ fᴰ p a
        ≡ Pᴰ.reind refl (Pᴰ.act fᴰ p a)
    curry-uncurry-act fᴰ p a = refl

    curry-uncurry : CurryCRPshᴰ (UncurryCRPshᴰ Pᴰ) ≡ Pᴰ
    curry-uncurry = Functorᴰ≡
      (λ xᴰ i → Pᴰ.ob xᴰ .fst
        , ReindOver≡ (λ p → Pᴰ.ob xᴰ .fst p .snd)
            (formalReindOver (UncurryCRPshᴰ Pᴰ) xᴰ) (Pᴰ.ob xᴰ .snd) i)
      λ {yᴰ = yᴰ} fᴰ → funExt λ p → funExt λ a → reindCR-refl (Pᴰ.ob yᴰ) _

  module _ (Pᴰ Qᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ P) where
    private
      module Pᴰ = Pshᴰ Pᴰ
      module Qᴰ = Pshᴰ Qᴰ

    UncurryCRNatTransⱽ : NatTransᴰ (idTrans P) Pᴰ Qᴰ
      → PshHom (UncurryCRPshᴰ Pᴰ) (UncurryCRPshᴰ Qᴰ)
    UncurryCRNatTransⱽ α .PshHom.N-ob (x , xᴰ , p) = α .N-obᴰ xᴰ p
    UncurryCRNatTransⱽ α .PshHom.N-hom _ _ (f , fᴰ , e) a = Qᴰ.rectify
      ( cong (∫N-ob Cᴰ ℓP ℓPᴰ α) (Pᴰ.∫reind e _)
      ∙ ∫N-hom Cᴰ ℓP ℓPᴰ α fᴰ (_ , a)
      ∙ sym (Qᴰ.∫reind e _))

    CurryCRNatTransⱽ : PshHom (UncurryCRPshᴰ Pᴰ) (UncurryCRPshᴰ Qᴰ)
      → NatTransᴰ (idTrans P) Pᴰ Qᴰ
    CurryCRNatTransⱽ β = mkCRNatTransᴰ Cᴰ ℓP ℓPᴰ
      (λ xᴰ p a → β .PshHom.N-ob (_ , xᴰ , p) a)
      λ {y = y} {f = f} {yᴰ = yᴰ} fᴰ (p , a) →
        cong (λ (q , b) → q , β .PshHom.N-ob (y , yᴰ , q) b)
          (sym (Pᴰ.∫reind refl _))
        ∙ (λ i → (P ⟪ f ⟫) p , β .PshHom.N-hom _ _ (f , fᴰ , refl) a i)
        ∙ Qᴰ.∫reind refl _

    Curry-Uncurry-NatTransⱽ : ∀ α → CurryCRNatTransⱽ (UncurryCRNatTransⱽ α) ≡ α
    Curry-Uncurry-NatTransⱽ α = makeNatTransPathᴰ (Cᴰ.Cᴰ ^opᴰ) _ refl refl

    Uncurry-Curry-NatTransⱽ : ∀ β → UncurryCRNatTransⱽ (CurryCRNatTransⱽ β) ≡ β
    Uncurry-Curry-NatTransⱽ β = makePshHomPath refl
