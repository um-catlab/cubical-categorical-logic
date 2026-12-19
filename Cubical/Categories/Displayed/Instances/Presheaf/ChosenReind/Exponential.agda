{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Presheaf.ChosenReind.Exponential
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
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.Exponential
open import
  Cubical.Categories.Displayed.Instances.Presheaf.ChosenReind.Cartesian

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

open Functor
open Functorᴰ
open NatTrans
open NatTransᴰ
open Iso

module _ {C : Category ℓC ℓC'} (Cᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ')
  (ℓP ℓ : Level) where
  private
    ℓPᴰ = ℓ-max (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓCᴰ ℓCᴰ')) (ℓ-max ℓP ℓ)
    module C = Category C
    module Cᴰ = ChosenReindNotation Cᴰ
    𝓟ᴰ = CRPRESHEAFᴰ Cᴰ ℓP ℓPᴰ
    module 𝓟ᴰ = ChosenReindNotation 𝓟ᴰ
    D = CRSETᴰ ℓP ℓPᴰ .ChosenReindCategoryᴰ.Cᴰ
    module Pshᴰ {P : Presheaf C ℓP} (Pᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ P) =
      CRPresheafᴰNotation Cᴰ ℓP ℓPᴰ Pᴰ

  AllLRⱽCRPRESHEAFᴰ : AllLRⱽ 𝓟ᴰ
  AllLRⱽCRPRESHEAFᴰ {x = P} Pᴰ {x = R} Rᴰ k .fst =
    _×ᴰ_ Cᴰ ℓP ℓPᴰ Rᴰ (_*ᴰ Cᴰ ℓP ℓPᴰ k Pᴰ)
  AllLRⱽCRPRESHEAFᴰ {x = P} Pᴰ {x = R} Rᴰ k .snd =
    Isos→PshIso isos λ _ _ _ h →
      ΣPathP
        ( makeNatTransPathᴰ (Cᴰ.Cᴰ ^opᴰ) D refl refl
        , CRNatTransᴰPathP Cᴰ ℓP ℓPᴰ refl
            (λ _ _ → P.∫reind _ _ ∙ sym (P.∫reind _ _))
         )
    where
    module P = Pshᴰ Pᴰ
    isos : ∀ c → Iso _ _
    isos _ .fun h .fst .N-obᴰ x σ s = h .N-obᴰ x σ s .fst
    isos _ .fun h .fst .N-homᴰ fᴰ i σ s = h .N-homᴰ fᴰ i σ s .fst
    isos _ .fun h .snd .N-obᴰ x σ s = h .N-obᴰ x σ s .snd
    isos (S , Sᴰ , g) .fun h .snd .N-homᴰ {f = f} fᴰ i σ s =
      hSetReasoning.rectifyOut (P ⟅ _ ⟆) (λ p → P.p[ _ ][ p ])
        {e' = λ j → (g ⋆⟨ PresheafCategory C ℓP ⟩ k) .N-hom f j σ}
        (cong (λ (ρ , r , a) → (k ⟦ _ ⟧) ρ , a)
          (∫N-hom Cᴰ ℓP ℓPᴰ h fᴰ (σ , s))
          ∙ P.∫reind _ _) i
    isos _ .inv (h₁ , h₂) .N-obᴰ x σ s = h₁ .N-obᴰ x σ s , h₂ .N-obᴰ x σ s
    isos (S , Sᴰ , g) .inv (h₁ , h₂) .N-homᴰ {f = f} fᴰ i σ s =
      h₁ .N-homᴰ fᴰ i σ s ,
      hSetReasoning.rectifyOut (P ⟅ _ ⟆) (λ p → P.p[ _ ][ p ])
        {e' = λ j → (k ⟦ _ ⟧) (g .N-hom f j σ)}
        (∫N-hom Cᴰ ℓP ℓPᴰ h₂ fᴰ (σ , s)
          ∙ sym (P.∫reind (sym (funExt⁻ (k .N-hom f) ((g ⟦ _ ⟧) σ))) _)) i
    isos _ .sec _ = ΣPathP
      ( makeNatTransPathᴰ (Cᴰ.Cᴰ ^opᴰ) D refl refl
      , makeNatTransPathᴰ (Cᴰ.Cᴰ ^opᴰ) D refl refl)
    isos _ .ret _ = makeNatTransPathᴰ (Cᴰ.Cᴰ ^opᴰ) D refl refl

  module _ {B : Type ℓP} {Q : B → Type ℓPᴰ}
    (r : ∀ {b b'} → b ≡ b' → Q b → Q b')
    (r-refl : ∀ {b} (q : Q b) → r refl q ≡ q) where
    mkReindOverFromRefl : ReindOver Q
    mkReindOverFromRefl .ReindOver.reind = r
    mkReindOverFromRefl .ReindOver.reind-filler {b} e q =
      J (λ b' e → PathP (λ i → Q (e i)) q (r e q)) (sym (r-refl q)) e

  module _ {P : Presheaf C ℓP} (Pᴰ Qᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ P) where
    private
      module P = Functor P
      module Pᴰ = Pshᴰ Pᴰ
      module Qᴰ = Pshᴰ Qᴰ

    seqP : ∀ {x y z} (f : C [ y , x ]) (g : C [ z , y ]) p
      → (P ⟪ g C.⋆ f ⟫) p ≡ (P ⟪ g ⟫) ((P ⟪ f ⟫) p)
    seqP f g p = funExt⁻ (P.F-seq f g) p

    Kripke : ∀ {x} → Cᴰ.ob[ x ] → ⟨ P ⟅ x ⟆ ⟩ → Type ℓPᴰ
    Kripke {x} xᴰ p = ∀ {y} {yᴰ : Cᴰ.ob[ y ]} {f : C [ y , x ]}
      → Cᴰ.Hom[ f ][ yᴰ , xᴰ ]
      → Pᴰ.p[ yᴰ ][ (P ⟪ f ⟫) p ] → Qᴰ.p[ yᴰ ][ (P ⟪ f ⟫) p ]

    isNatKripke : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) p → Kripke xᴰ p → Type ℓPᴰ
    isNatKripke {x} xᴰ p c = ∀ {y z} {f : C [ y , x ]} {g : C [ z , y ]}
      {yᴰ zᴰ} (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]) (gᴰ : Cᴰ.Hom[ g ][ zᴰ , yᴰ ])
      (a : Pᴰ.p[ yᴰ ][ (P ⟪ f ⟫) p ])
      → Qᴰ.∫act gᴰ ((P ⟪ f ⟫) p , c fᴰ a)
        ≡ ((P ⟪ g C.⋆ f ⟫) p
          , c (gᴰ Cᴰ.⋆ᴰ fᴰ) (Pᴰ.reind (sym (seqP f g p)) (Pᴰ.act gᴰ _ a)))

    ExpFib : ∀ {x} → Cᴰ.ob[ x ] → ⟨ P ⟅ x ⟆ ⟩ → Type ℓPᴰ
    ExpFib xᴰ p = Σ (Kripke xᴰ p) (isNatKripke xᴰ p)

    private
      isSetQ : ∀ {y} (yᴰ : Cᴰ.ob[ y ]) q → isSet Qᴰ.p[ yᴰ ][ q ]
      isSetQ yᴰ q = Qᴰ.ob yᴰ .fst q .snd

    isSetKripke : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) p → isSet (Kripke xᴰ p)
    isSetKripke xᴰ p = isSetImplicitΠ λ _ → isSetImplicitΠ λ yᴰ →
      isSetImplicitΠ λ _ → isSetΠ2 λ _ _ → isSetQ yᴰ _

    isPropIsNatKripke : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) p (c : Kripke xᴰ p)
      → isProp (isNatKripke xᴰ p c)
    isPropIsNatKripke xᴰ p c n n' i {z = z} {zᴰ = zᴰ} fᴰ gᴰ a =
      isSetΣ (str (P ⟅ z ⟆)) (isSetQ zᴰ) _ _ (n fᴰ gᴰ a) (n' fᴰ gᴰ a) i

    KripkeReindOver : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) → ReindOver (Kripke xᴰ)
    KripkeReindOver xᴰ = mkReindOverFromRefl
      (λ {p} {p'} e c {f = f} fᴰ a →
        Qᴰ.reind (cong (P ⟪ f ⟫) e)
          (c fᴰ (Pᴰ.reind (cong (P ⟪ f ⟫) (sym e)) a)))
      λ c → implicitFunExt (implicitFunExt (implicitFunExt
        (funExt λ fᴰ → funExt λ a → reindCR-refl (Qᴰ.ob _) _
          ∙ cong (c fᴰ) (reindCR-refl (Pᴰ.ob _) a))))

    kripke∫cong : ∀ {x} {xᴰ : Cᴰ.ob[ x ]} {p} (c : Kripke xᴰ p)
      {y} {yᴰ : Cᴰ.ob[ y ]} {f f' : C [ y , x ]}
      {fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]} {fᴰ' : Cᴰ.Hom[ f' ][ yᴰ , xᴰ ]}
      {a : Pᴰ.p[ yᴰ ][ (P ⟪ f ⟫) p ]} {a' : Pᴰ.p[ yᴰ ][ (P ⟪ f' ⟫) p ]}
      → fᴰ Cᴰ.∫≡ fᴰ'
      → Path Pᴰ.∫p[ yᴰ ] ((P ⟪ f ⟫) p , a) ((P ⟪ f' ⟫) p , a')
      → Path Qᴰ.∫p[ yᴰ ] ((P ⟪ f ⟫) p , c fᴰ a) ((P ⟪ f' ⟫) p , c fᴰ' a')
    kripke∫cong {p = p} c {yᴰ = yᴰ} t s i =
      (P ⟪ t i .fst ⟫) p , c (t i .snd)
        (hSetReasoning.rectifyOut (P ⟅ _ ⟆) (λ q → Pᴰ.p[ yᴰ ][ q ])
          {e' = λ j → (P ⟪ t j .fst ⟫) p} s i)

    ExpFibReindOver : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) → ReindOver (ExpFib xᴰ)
    ExpFibReindOver xᴰ = ΣReindOver (KripkeReindOver xᴰ) substReindOver

    ExpFib∫≡ : ∀ {x} {xᴰ : Cᴰ.ob[ x ]} {p p'} (e : p ≡ p')
      {cn : ExpFib xᴰ p} {cn' : ExpFib xᴰ p'}
      → (∀ {y} {yᴰ : Cᴰ.ob[ y ]} {f : C [ y , x ]}
          (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]) (a : Pᴰ.p[ yᴰ ][ (P ⟪ f ⟫) p ])
          → Path Qᴰ.∫p[ yᴰ ] ((P ⟪ f ⟫) p , cn .fst fᴰ a)
              ((P ⟪ f ⟫) p' , cn' .fst fᴰ (Pᴰ.reind (cong (P ⟪ f ⟫) e) a)))
      → Path (Σ[ p ∈ ⟨ P ⟅ x ⟆ ⟩ ] ExpFib xᴰ p) (p , cn) (p' , cn')
    ExpFib∫≡ {x} {xᴰ} {p} {p'} e {c , n} {c' , n'} h =
      ΣPathP (e , ΣPathPProp (isPropIsNatKripke xᴰ p')
        (hSetReasoning.rectifyOut (P ⟅ x ⟆) (Kripke xᴰ) {e' = e}
          ((λ i → e i , λ {y} {yᴰ} {f} →
              KripkeReindOver xᴰ .ReindOver.reind-filler e c i {y} {yᴰ} {f})
          ∙ cong (λ (k : Kripke xᴰ p') → p' , λ {y} {yᴰ} {f} → k {y} {yᴰ} {f})
              eq)))
      where
      eq : Path (Kripke xᴰ p') (KripkeReindOver xᴰ .ReindOver.reind e c) c'
      eq i {y} {yᴰ} {f} fᴰ a' = Qᴰ.rectify
          ( Qᴰ.∫reind (cong (P ⟪ f ⟫) e) _
          ∙ h fᴰ (Pᴰ.reind (cong (P ⟪ f ⟫) (sym e)) a')
          ∙ kripke∫cong c' refl
              ( Pᴰ.∫reind (cong (P ⟪ f ⟫) e) _
              ∙ Pᴰ.∫reind (cong (P ⟪ f ⟫) (sym e)) a')) i

    restrictKripke : ∀ {x w} {h : C [ w , x ]} {xᴰ wᴰ}
      (hᴰ : Cᴰ.Hom[ h ][ wᴰ , xᴰ ]) p → ExpFib xᴰ p
      → ExpFib wᴰ ((P ⟪ h ⟫) p)
    restrictKripke {h = h} hᴰ p (c , n) .fst {f = f} fᴰ a =
      Qᴰ.reind (seqP h f p)
        (c (fᴰ Cᴰ.⋆ᴰ hᴰ) (Pᴰ.reind (sym (seqP h f p)) a))
    restrictKripke {h = h} hᴰ p (c , n) .snd {f = f} {g = g} fᴰ gᴰ a =
      Qᴰ.∫act-reind gᴰ (seqP h f p) _
      ∙ n (fᴰ Cᴰ.⋆ᴰ hᴰ) gᴰ _
      ∙ kripke∫cong c (sym (Cᴰ.⋆Assoc (_ , gᴰ) (_ , fᴰ) (_ , hᴰ)))
          ( Pᴰ.∫reind _ _
          ∙ Pᴰ.∫act-reind gᴰ (sym (seqP h f p)) a
          ∙ sym (Pᴰ.∫reind _ _)
          ∙ sym (Pᴰ.∫reind _ _))
      ∙ sym (Qᴰ.∫reind (seqP h (g C.⋆ f) p) _)

    _⇒ᴰ_ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ P
    _⇒ᴰ_ = mkCRPresheafᴰ Cᴰ ℓP ℓPᴰ
      (λ xᴰ → (λ p → ExpFib xᴰ p
          , isSetΣSndProp (isSetKripke xᴰ p) (isPropIsNatKripke xᴰ p))
        , ExpFibReindOver xᴰ)
      restrictKripke
      (λ (p , c , n) → ExpFib∫≡ (funExt⁻ P.F-id p) λ fᴰ a →
        Qᴰ.∫reind _ _
        ∙ kripke∫cong c (Cᴰ.⋆IdR (_ , fᴰ))
            (Pᴰ.∫reind _ _ ∙ sym (Pᴰ.∫reind _ _)))
      λ {f = f} {g = g} fᴰ gᴰ (p , c , n) → ExpFib∫≡ (seqP f g p) λ kᴰ a →
        Qᴰ.∫reind _ _
        ∙ kripke∫cong c (sym (Cᴰ.⋆Assoc (_ , kᴰ) (_ , gᴰ) (_ , fᴰ)))
            ( Pᴰ.∫reind _ _
            ∙ sym (Pᴰ.∫reind _ _)
            ∙ sym (Pᴰ.∫reind _ _)
            ∙ sym (Pᴰ.∫reind _ _))
        ∙ sym (Qᴰ.∫reind _ _ ∙ Qᴰ.∫reind _ _)

    ev∫cong : ∀ {x y} {xᴰ : Cᴰ.ob[ x ]} {yᴰ : Cᴰ.ob[ y ]} {f : C [ y , x ]}
      (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]) {p p'} {cn : ExpFib xᴰ p}
      {cn' : ExpFib xᴰ p'}
      {a : Pᴰ.p[ yᴰ ][ (P ⟪ f ⟫) p ]} {a' : Pᴰ.p[ yᴰ ][ (P ⟪ f ⟫) p' ]}
      → Path (Σ[ p ∈ ⟨ P ⟅ x ⟆ ⟩ ] ExpFib xᴰ p) (p , cn) (p' , cn')
      → Path Pᴰ.∫p[ yᴰ ] ((P ⟪ f ⟫) p , a) ((P ⟪ f ⟫) p' , a')
      → Path Qᴰ.∫p[ yᴰ ] ((P ⟪ f ⟫) p , cn .fst fᴰ a)
          ((P ⟪ f ⟫) p' , cn' .fst fᴰ a')
    ev∫cong {yᴰ = yᴰ} {f = f} fᴰ t s i =
      (P ⟪ f ⟫) (t i .fst) , t i .snd .fst fᴰ
        (hSetReasoning.rectifyOut (P ⟅ _ ⟆) (λ q → Pᴰ.p[ yᴰ ][ q ])
          {e' = λ j → (P ⟪ f ⟫) (t j .fst)} s i)

  module _ {P : Presheaf C ℓP} (Pᴰ Qᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ P) where
    private
      module P = Functor P
      module Pᴰ = Pshᴰ Pᴰ
      module Qᴰ = Pshᴰ Qᴰ
      module ⇒ᴰ = Pshᴰ (Pᴰ ⇒ᴰ Qᴰ)
      Fid : ∀ {x} (p : ⟨ P ⟅ x ⟆ ⟩) → (P ⟪ C.id ⟫) p ≡ p
      Fid p = funExt⁻ P.F-id p

    ExponentialⱽCRPRESHEAFᴰ :
      Exponentialⱽ 𝓟ᴰ (Pᴰ , AllLRⱽCRPRESHEAFᴰ Pᴰ) Qᴰ
    ExponentialⱽCRPRESHEAFᴰ .fst = Pᴰ ⇒ᴰ Qᴰ
    ExponentialⱽCRPRESHEAFᴰ .snd = Isos→PshIso isos nat
      where
      module LR = LRⱽPresheafᴰNotation 𝓟ᴰ
        (LRⱽObᴰ→LRⱽ 𝓟ᴰ (Pᴰ , AllLRⱽCRPRESHEAFᴰ Pᴰ))
      module LRP = PresheafᴰNotation 𝓟ᴰ.Cᴰ (PresheafCategory C ℓP [-, P ])
        (𝓟ᴰ [-][-, Pᴰ ])
      isos : ∀ c → Iso _ _
      isos (R , Rᴰ , k) = iso curryᴰ uncurryᴰ curry-uncurry uncurry-curry
        where
        module R = Pshᴰ Rᴰ
        Nk : ∀ {x y} (f : C [ y , x ]) ρ
          → (k ⟦ y ⟧) ((R ⟪ f ⟫) ρ) ≡ (P ⟪ f ⟫) ((k ⟦ x ⟧) ρ)
        Nk f ρ = funExt⁻ (k .N-hom f) ρ
        RkP = _×ᴰ_ Cᴰ ℓP ℓPᴰ Rᴰ (_*ᴰ Cᴰ ℓP ℓPᴰ k Pᴰ)
        module RkP = Pshᴰ RkP

        pair∫ : ∀ {x} {xᴰ : Cᴰ.ob[ x ]} {ρ ρ'} {r r'} {a a'}
          (t : Path R.∫p[ xᴰ ] (ρ , r) (ρ' , r'))
          → Path Pᴰ.∫p[ xᴰ ] ((k ⟦ x ⟧) ρ , a) ((k ⟦ x ⟧) ρ' , a')
          → Path RkP.∫p[ xᴰ ] (ρ , r , a) (ρ' , r' , a')
        pair∫ {x} {xᴰ} t s i = t i .fst , t i .snd ,
          hSetReasoning.rectifyOut (P ⟅ x ⟆) (λ q → Pᴰ.p[ xᴰ ][ q ])
            {e' = λ j → (k ⟦ x ⟧) (t j .fst)} s i

        curryᴰ : NatTransᴰ k Rᴰ (Pᴰ ⇒ᴰ Qᴰ) → NatTransᴰ k RkP Qᴰ
        curryᴰ β = mkCRNatTransᴰ Cᴰ ℓP ℓPᴰ
          (λ xᴰ ρ (r , a) → Qᴰ.reind (Fid ((k ⟦ _ ⟧) ρ))
            (β .N-obᴰ xᴰ ρ r .fst Cᴰ.idᴰ
              (Pᴰ.reind (sym (Fid ((k ⟦ _ ⟧) ρ))) a)))
          λ {f = f} fᴰ (ρ , r , a) →
            let c = β .N-obᴰ _ ρ r .fst
                n = β .N-obᴰ _ ρ r .snd
                A₀ = Pᴰ.reind (sym (Fid ((k ⟦ _ ⟧) ρ))) a
            in Qᴰ.∫reind _ _
            ∙ ev∫cong Pᴰ Qᴰ Cᴰ.idᴰ (∫N-hom Cᴰ ℓP ℓPᴰ β fᴰ (ρ , r))
                (Pᴰ.∫reind _ _ ∙ Pᴰ.∫reind _ _
                ∙ sym (Pᴰ.∫reind (sym (Fid ((P ⟪ f ⟫) ((k ⟦ _ ⟧) ρ)))) _))
            ∙ Qᴰ.∫reind _ _
            ∙ kripke∫cong Pᴰ Qᴰ c (Cᴰ.⋆IdL (_ , fᴰ) ∙ sym (Cᴰ.⋆IdR (_ , fᴰ)))
                ( Pᴰ.∫reind _ _ ∙ Pᴰ.∫reind _ _
                ∙ sym (Pᴰ.∫act-reind fᴰ (sym (Fid ((k ⟦ _ ⟧) ρ))) a)
                ∙ sym (Pᴰ.∫reind (sym (seqP Pᴰ Qᴰ C.id f ((k ⟦ _ ⟧) ρ))) _))
            ∙ sym (n Cᴰ.idᴰ fᴰ A₀)
            ∙ sym (Qᴰ.∫act-reind fᴰ (Fid ((k ⟦ _ ⟧) ρ)) _)

        uncurryᴰ : NatTransᴰ k RkP Qᴰ → NatTransᴰ k Rᴰ (Pᴰ ⇒ᴰ Qᴰ)
        uncurryᴰ γ = mkCRNatTransᴰ Cᴰ ℓP ℓPᴰ
          (λ xᴰ ρ r →
            (λ {f = f} fᴰ a → Qᴰ.reind (Nk f ρ)
              (γ .N-obᴰ _ ((R ⟪ f ⟫) ρ)
                (R.act fᴰ ρ r , Pᴰ.reind (sym (Nk f ρ)) a)))
            , λ {f = f} {g = g} fᴰ gᴰ a →
              Qᴰ.∫act-reind gᴰ (Nk f ρ) _
              ∙ sym (∫N-hom Cᴰ ℓP ℓPᴰ γ gᴰ _)
              ∙ cong (∫N-ob Cᴰ ℓP ℓPᴰ γ)
                  (pair∫ (sym (R.∫act-seq fᴰ gᴰ (ρ , r)))
                    ( Pᴰ.∫reind _ _
                    ∙ Pᴰ.∫act-reind gᴰ (sym (Nk f ρ)) a
                    ∙ sym (Pᴰ.∫reind (sym (seqP Pᴰ Qᴰ f g ((k ⟦ _ ⟧) ρ))) _)
                    ∙ sym (Pᴰ.∫reind (sym (Nk (g C.⋆ f) ρ)) _)))
              ∙ sym (Qᴰ.∫reind (Nk (g C.⋆ f) ρ) _))
          λ {f = h} hᴰ (ρ , r) → ExpFib∫≡ Pᴰ Qᴰ (Nk h ρ) λ {f = f} fᴰ a →
            Qᴰ.∫reind _ _
            ∙ cong (∫N-ob Cᴰ ℓP ℓPᴰ γ)
                (pair∫ (sym (R.∫act-seq hᴰ fᴰ (ρ , r)))
                  ( Pᴰ.∫reind _ _
                  ∙ sym (Pᴰ.∫reind (cong (P ⟪ f ⟫) (Nk h ρ)) a)
                  ∙ sym (Pᴰ.∫reind (sym (seqP Pᴰ Qᴰ h f ((k ⟦ _ ⟧) ρ))) _)
                  ∙ sym (Pᴰ.∫reind (sym (Nk (f C.⋆ h) ρ)) _)))
            ∙ sym (Qᴰ.∫reind (seqP Pᴰ Qᴰ h f ((k ⟦ _ ⟧) ρ)) _
              ∙ Qᴰ.∫reind (Nk (f C.⋆ h) ρ) _)

        curry-uncurry : ∀ γ → curryᴰ (uncurryᴰ γ) ≡ γ
        curry-uncurry γ = CRNatTransᴰPathP Cᴰ ℓP ℓPᴰ refl λ xᴰ (ρ , r , a) →
          Qᴰ.∫reind _ _ ∙ Qᴰ.∫reind _ _
          ∙ cong (∫N-ob Cᴰ ℓP ℓPᴰ γ)
              (pair∫ (R.∫act-id (ρ , r)) (Pᴰ.∫reind _ _ ∙ Pᴰ.∫reind _ _))

        uncurry-curry : ∀ β → uncurryᴰ (curryᴰ β) ≡ β
        uncurry-curry β = CRNatTransᴰPathP Cᴰ ℓP ℓPᴰ refl λ xᴰ (ρ , r) →
          ExpFib∫≡ Pᴰ Qᴰ refl λ {f = f} fᴰ a →
            Qᴰ.∫reind _ _ ∙ Qᴰ.∫reind _ _
            ∙ ev∫cong Pᴰ Qᴰ Cᴰ.idᴰ (∫N-hom Cᴰ ℓP ℓPᴰ β fᴰ (ρ , r))
                (Pᴰ.∫reind _ _ ∙ Pᴰ.∫reind _ _
                ∙ sym (Pᴰ.∫reind (sym (Fid ((P ⟪ f ⟫) ((k ⟦ _ ⟧) ρ)))) a))
            ∙ Qᴰ.∫reind _ _
            ∙ kripke∫cong Pᴰ Qᴰ (β .N-obᴰ xᴰ ρ r .fst) (Cᴰ.⋆IdL (_ , fᴰ))
                (Pᴰ.∫reind _ _ ∙ Pᴰ.∫reind _ _ ∙ sym (Pᴰ.∫reind refl a))

      nat : ∀ c c' m β → _
      nat (S , Sᴰ , kS) (R , Rᴰ , kR) m β =
        CRNatTransᴰPathP Cᴰ ℓP ℓPᴰ refl
            (λ {x} xᴰ (σ , s , a) →
              let b₁ : Path (Pshᴰ.∫p[_] Rᴰ xᴰ)
                    ((γ' ⟦ x ⟧) σ , L .N-obᴰ xᴰ σ (s , a) .fst)
                    ((γ ⟦ x ⟧) σ , γᴰ .N-obᴰ xᴰ σ s)
                  b₁ i = β₁ i .fst .N-ob x σ , β₁ i .snd .N-obᴰ xᴰ σ (s , a)
                  b₂ : Path Pᴰ.∫p[ xᴰ ]
                    ((kR ⟦ x ⟧) ((γ' ⟦ x ⟧) σ) , L .N-obᴰ xᴰ σ (s , a) .snd)
                    ((kS ⟦ x ⟧) σ , a)
                  b₂ i = β₂ i .fst .N-ob x σ , β₂ i .snd .N-obᴰ xᴰ σ (s , a)
              in Qᴰ.∫reind _ _ ∙ Qᴰ.∫reind _ _
              ∙ ev∫cong Pᴰ Qᴰ Cᴰ.idᴰ
                  (cong (∫N-ob Cᴰ ℓP ℓPᴰ β) (sym b₁))
                  ( Pᴰ.∫reind _ _ ∙ Pᴰ.∫reind _ _
                  ∙ sym b₂
                  ∙ sym (Pᴰ.∫reind (sym (Fid ((kR ⟦ x ⟧) ((γ' ⟦ x ⟧) σ)))) _))
              ∙ sym (Qᴰ.∫reind _ _ ∙ Qᴰ.∫reind _ _))
        where
        γ = m .fst
        γᴰ = m .snd .fst
        Lm = ×LRⱽPshᴰ (LRⱽObᴰ→LRⱽ 𝓟ᴰ (Pᴰ , AllLRⱽCRPRESHEAFᴰ Pᴰ)) .F-hom m
        γ' = Lm .fst
        L = Lm .snd .fst
        β₁ : (L LR.⋆π₁ⱽ) 𝓟ᴰ.F.∫≡ (LR.π₁ⱽ 𝓟ᴰ.F.⋆ᴰ γᴰ)
        β₁ = LR.β₁ⱽ' _ _
        β₂ : (L LR.⋆π₂ⱽ) LRP.∫≡ LR.π₂ⱽ
        β₂ = LR.β₂ⱽ' _ _ ∙ 𝓟ᴰ.F.reind-filler⁻ _ ∙ 𝓟ᴰ.F.reind-filler⁻ _

  ExponentialsⱽCRPRESHEAFᴰ : Exponentialsⱽ 𝓟ᴰ AllLRⱽCRPRESHEAFᴰ
  ExponentialsⱽCRPRESHEAFᴰ = ExponentialⱽCRPRESHEAFᴰ
