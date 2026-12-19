{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Presheaf.ChosenReind.Quantifier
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
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.UniversalQuantifier
open import Cubical.Categories.Presheaf.CCC
open import Cubical.Categories.Bifunctor
open import Cubical.Categories.Presheaf.Constructions.BinProduct.Base
open import Cubical.Categories.Limits.BinProduct.More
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

  module _ {Γ A : Presheaf C ℓP}
    (Aᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ (PshProd ⟅ Γ , A ⟆b))
    where
    private
      module Γ = Functor Γ
      module Aᴰ = Pshᴰ Aᴰ
      ΓA = PshProd ⟅ Γ , A ⟆b

    seqΓ : ∀ {x y z} (f : C [ y , x ]) (g : C [ z , y ]) γ
      → (Γ ⟪ g C.⋆ f ⟫) γ ≡ (Γ ⟪ g ⟫) ((Γ ⟪ f ⟫) γ)
    seqΓ f g γ = funExt⁻ (Γ.F-seq f g) γ

    Forall : ∀ {x} → Cᴰ.ob[ x ] → ⟨ Γ ⟅ x ⟆ ⟩ → Type ℓPᴰ
    Forall {x} xᴰ γ = ∀ {y} {yᴰ : Cᴰ.ob[ y ]} {f : C [ y , x ]}
      → Cᴰ.Hom[ f ][ yᴰ , xᴰ ] → (a : ⟨ A ⟅ y ⟆ ⟩)
      → Aᴰ.p[ yᴰ ][ ((Γ ⟪ f ⟫) γ , a) ]

    isNatForall : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) γ → Forall xᴰ γ → Type ℓPᴰ
    isNatForall {x} xᴰ γ c = ∀ {y z} {f : C [ y , x ]} {g : C [ z , y ]}
      {yᴰ zᴰ} (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]) (gᴰ : Cᴰ.Hom[ g ][ zᴰ , yᴰ ])
      (a : ⟨ A ⟅ y ⟆ ⟩)
      → Aᴰ.∫act gᴰ (((Γ ⟪ f ⟫) γ , a) , c fᴰ a)
        ≡ (((Γ ⟪ g C.⋆ f ⟫) γ , (A ⟪ g ⟫) a) , c (gᴰ Cᴰ.⋆ᴰ fᴰ) ((A ⟪ g ⟫) a))

    ForallFib : ∀ {x} → Cᴰ.ob[ x ] → ⟨ Γ ⟅ x ⟆ ⟩ → Type ℓPᴰ
    ForallFib xᴰ γ = Σ (Forall xᴰ γ) (isNatForall xᴰ γ)

    isSetForall : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) γ → isSet (Forall xᴰ γ)
    isSetForall xᴰ γ = isSetImplicitΠ λ _ → isSetImplicitΠ λ yᴰ →
      isSetImplicitΠ λ _ → isSetΠ2 λ _ _ → Aᴰ.ob yᴰ .fst _ .snd

    isPropIsNatForall : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) γ (c : Forall xᴰ γ)
      → isProp (isNatForall xᴰ γ c)
    isPropIsNatForall xᴰ γ c n n' i {z = z} {zᴰ = zᴰ} fᴰ gᴰ a =
      isSetΣ (str (ΓA ⟅ z ⟆)) (λ q → Aᴰ.ob zᴰ .fst q .snd) _ _
        (n fᴰ gᴰ a) (n' fᴰ gᴰ a) i

    ForallReindOver : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) → ReindOver (Forall xᴰ)
    ForallReindOver xᴰ .ReindOver.reind e c {f = f} fᴰ a =
      Aᴰ.reind (λ i → (Γ ⟪ f ⟫) (e i) , a) (c fᴰ a)
    ForallReindOver xᴰ .ReindOver.reind-filler e c i {f = f} fᴰ a =
      reindCR-filler (Aᴰ.ob _) (λ j → (Γ ⟪ f ⟫) (e j) , a) (c fᴰ a) i

    forall∫cong : ∀ {x} {xᴰ : Cᴰ.ob[ x ]} {γ} (c : Forall xᴰ γ)
      {y} {yᴰ : Cᴰ.ob[ y ]} {f f' : C [ y , x ]}
      {fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]} {fᴰ' : Cᴰ.Hom[ f' ][ yᴰ , xᴰ ]}
      (a : ⟨ A ⟅ y ⟆ ⟩)
      → fᴰ Cᴰ.∫≡ fᴰ'
      → Path Aᴰ.∫p[ yᴰ ] (((Γ ⟪ f ⟫) γ , a) , c fᴰ a)
          (((Γ ⟪ f' ⟫) γ , a) , c fᴰ' a)
    forall∫cong {γ = γ} c a t i = ((Γ ⟪ t i .fst ⟫) γ , a) , c (t i .snd) a

    Forall∫≡ : ∀ {x} {xᴰ : Cᴰ.ob[ x ]} {γ γ'} (e : γ ≡ γ')
      {cn : ForallFib xᴰ γ} {cn' : ForallFib xᴰ γ'}
      → (∀ {y} {yᴰ : Cᴰ.ob[ y ]} {f : C [ y , x ]}
          (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]) (a : ⟨ A ⟅ y ⟆ ⟩)
          → Path Aᴰ.∫p[ yᴰ ] (((Γ ⟪ f ⟫) γ , a) , cn .fst fᴰ a)
              (((Γ ⟪ f ⟫) γ' , a) , cn' .fst fᴰ a))
      → Path (Σ[ γ ∈ ⟨ Γ ⟅ x ⟆ ⟩ ] ForallFib xᴰ γ) (γ , cn) (γ' , cn')
    Forall∫≡ {x} {xᴰ} {γ} {γ'} e {c , n} {c' , n'} h =
      ΣPathP (e , ΣPathPProp (isPropIsNatForall xᴰ γ')
        (hSetReasoning.rectifyOut (Γ ⟅ x ⟆) (Forall xᴰ) {e' = e}
          ((λ i → e i , λ {y} {yᴰ} {f} →
              ForallReindOver xᴰ .ReindOver.reind-filler e c i {y} {yᴰ} {f})
          ∙ cong (λ (k : Forall xᴰ γ') → γ' , λ {y} {yᴰ} {f} → k {y} {yᴰ} {f})
              eq)))
      where
      eq : Path (Forall xᴰ γ') (ForallReindOver xᴰ .ReindOver.reind e c) c'
      eq i {y} {yᴰ} {f} fᴰ a =
        Aᴰ.rectify (Aᴰ.∫reind (λ j → (Γ ⟪ f ⟫) (e j) , a) _ ∙ h fᴰ a) i

    restrictForall : ∀ {x w} {h : C [ w , x ]} {xᴰ wᴰ}
      (hᴰ : Cᴰ.Hom[ h ][ wᴰ , xᴰ ]) γ → ForallFib xᴰ γ
      → ForallFib wᴰ ((Γ ⟪ h ⟫) γ)
    restrictForall {h = h} hᴰ γ (c , n) .fst {f = f} fᴰ a =
      Aᴰ.reind (λ i → seqΓ h f γ i , a) (c (fᴰ Cᴰ.⋆ᴰ hᴰ) a)
    restrictForall {h = h} hᴰ γ (c , n) .snd {f = f} {g = g} fᴰ gᴰ a =
      Aᴰ.∫act-reind gᴰ (λ i → seqΓ h f γ i , a) _
      ∙ n (fᴰ Cᴰ.⋆ᴰ hᴰ) gᴰ a
      ∙ forall∫cong c _ (sym (Cᴰ.⋆Assoc (_ , gᴰ) (_ , fᴰ) (_ , hᴰ)))
      ∙ sym (Aᴰ.∫reind (λ i → seqΓ h (g C.⋆ f) γ i , (A ⟪ g ⟫) a) _)

    ∀ᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ Γ
    ∀ᴰ = mkCRPresheafᴰ Cᴰ ℓP ℓPᴰ
      (λ xᴰ → (λ γ → ForallFib xᴰ γ
          , isSetΣSndProp (isSetForall xᴰ γ) (isPropIsNatForall xᴰ γ))
        , ΣReindOver (ForallReindOver xᴰ) substReindOver)
      restrictForall
      (λ (γ , c , n) → Forall∫≡ (funExt⁻ Γ.F-id γ) λ fᴰ a →
        Aᴰ.∫reind _ _ ∙ forall∫cong c a (Cᴰ.⋆IdR (_ , fᴰ)))
      λ {f = f} {g = g} fᴰ gᴰ (γ , c , n) → Forall∫≡ (seqΓ f g γ) λ kᴰ a →
        Aᴰ.∫reind _ _
        ∙ forall∫cong c a (sym (Cᴰ.⋆Assoc (_ , kᴰ) (_ , gᴰ) (_ , fᴰ)))
        ∙ sym (Aᴰ.∫reind _ _ ∙ Aᴰ.∫reind _ _)

    inst∫cong : ∀ {x y} {xᴰ : Cᴰ.ob[ x ]} {yᴰ : Cᴰ.ob[ y ]} {f : C [ y , x ]}
      (fᴰ : Cᴰ.Hom[ f ][ yᴰ , xᴰ ]) (a : ⟨ A ⟅ y ⟆ ⟩) {γ γ'}
      {cn : ForallFib xᴰ γ} {cn' : ForallFib xᴰ γ'}
      → Path (Σ[ γ ∈ ⟨ Γ ⟅ x ⟆ ⟩ ] ForallFib xᴰ γ) (γ , cn) (γ' , cn')
      → Path Aᴰ.∫p[ yᴰ ] (((Γ ⟪ f ⟫) γ , a) , cn .fst fᴰ a)
          (((Γ ⟪ f ⟫) γ' , a) , cn' .fst fᴰ a)
    inst∫cong {f = f} fᴰ a t i =
      ((Γ ⟪ f ⟫) (t i .fst) , a) , t i .snd .fst fᴰ a

    private
      bp = ×𝓟 C ℓP
      π* : ∀ (Δ : Presheaf C ℓP) (Rᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ Δ)
        → CartesianLift 𝓟ᴰ _ Rᴰ
      π* Δ Rᴰ = isFibrationCRPRESHEAFᴰ Cᴰ ℓP ℓPᴰ Rᴰ
        (PshProd ⟅ Δ , A ⟆b) (BinProductsNotation.π₁ bp)
      wk = wkA 𝓟ᴰ A (λ c → bp (c , A)) π*
      ∀Spec = ∀Pshⱽ 𝓟ᴰ A (λ c → bp (c , A)) π* Aᴰ
      Fid : ∀ {x} (γ : ⟨ Γ ⟅ x ⟆ ⟩) → (Γ ⟪ C.id ⟫) γ ≡ γ
      Fid γ = funExt⁻ Γ.F-id γ

    reind∫N-ob : ∀ {P Q : Presheaf C ℓP} {Pᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ P}
      {Qᴰ : CRPresheafᴰ Cᴰ ℓP ℓPᴰ Q} {k k' : P ⇒ Q} (e : k ≡ k')
      (X : NatTransᴰ k Pᴰ Qᴰ) {x} (xᴰ : Cᴰ.ob[ x ]) p a
      → Path (Pshᴰ.∫p[_] Qᴰ xᴰ) ((k ⟦ x ⟧) p , X .N-obᴰ xᴰ p a)
          ((k' ⟦ x ⟧) p , 𝓟ᴰ.reind e X .N-obᴰ xᴰ p a)
    reind∫N-ob e X {x} xᴰ p a i =
      e i .N-ob x p , 𝓟ᴰ.reind-filler e X i .N-obᴰ xᴰ p a

    UniversalQuantifierCRPRESHEAFᴰ :
      UniversalQuantifier 𝓟ᴰ A (λ c → bp (c , A)) π* Aᴰ
    UniversalQuantifierCRPRESHEAFᴰ .fst = ∀ᴰ
    UniversalQuantifierCRPRESHEAFᴰ .snd = Isos→PshIso isos nat
      where
      isos : ∀ c → Iso _ _
      isos (R , Rᴰ , k) = iso instᴰ absᴰ inst-abs abs-inst
        where
        module R = Pshᴰ Rᴰ
        Nk : ∀ {x y} (f : C [ y , x ]) ρ
          → (k ⟦ y ⟧) ((R ⟪ f ⟫) ρ) ≡ (Γ ⟪ f ⟫) ((k ⟦ x ⟧) ρ)
        Nk f ρ = funExt⁻ (k .N-hom f) ρ
        lift∫ : ∀ {x} {xᴰ : Cᴰ.ob[ x ]} {ρ ρ'} {r r'} (a : ⟨ A ⟅ x ⟆ ⟩)
          → Path R.∫p[ xᴰ ] (ρ , r) (ρ' , r')
          → Path (Pshᴰ.∫p[_] (π* R Rᴰ .fst) xᴰ) ((ρ , a) , r) ((ρ' , a) , r')
        lift∫ a t i = (t i .fst , a) , t i .snd

        instᴰ : NatTransᴰ k Rᴰ ∀ᴰ → ∀Spec .F-ob (R , Rᴰ , k) .fst
        instᴰ β = mkCRNatTransᴰ Cᴰ ℓP ℓPᴰ
          (λ xᴰ (ρ , a) r → Aᴰ.reind (λ i → Fid ((k ⟦ _ ⟧) ρ) i , a)
            (β .N-obᴰ xᴰ ρ r .fst Cᴰ.idᴰ a))
          λ {f = f} fᴰ ((ρ , a) , r) →
            let c = β .N-obᴰ _ ρ r .fst
                n = β .N-obᴰ _ ρ r .snd
            in Aᴰ.∫reind _ _
            ∙ inst∫cong Cᴰ.idᴰ ((A ⟪ f ⟫) a)
                (cong (∫N-ob Cᴰ ℓP ℓPᴰ β) (R.∫reind _ _)
                ∙ ∫N-hom Cᴰ ℓP ℓPᴰ β fᴰ (ρ , r))
            ∙ Aᴰ.∫reind _ _
            ∙ forall∫cong c _ (Cᴰ.⋆IdL (_ , fᴰ) ∙ sym (Cᴰ.⋆IdR (_ , fᴰ)))
            ∙ sym (n Cᴰ.idᴰ fᴰ a)
            ∙ sym (Aᴰ.∫act-reind fᴰ _ _)

        absᴰ : ∀Spec .F-ob (R , Rᴰ , k) .fst → NatTransᴰ k Rᴰ ∀ᴰ
        absᴰ g = mkCRNatTransᴰ Cᴰ ℓP ℓPᴰ
          (λ xᴰ ρ r →
            (λ {f = f} fᴰ a → Aᴰ.reind (λ i → Nk f ρ i , a)
              (g .N-obᴰ _ ((R ⟪ f ⟫) ρ , a) (R.act fᴰ ρ r)))
            , λ {f = f} {g = h} fᴰ hᴰ a →
              Aᴰ.∫act-reind hᴰ (λ i → Nk f ρ i , a) _
              ∙ sym (∫N-hom Cᴰ ℓP ℓPᴰ g hᴰ (((R ⟪ f ⟫) ρ , a) , R.act fᴰ ρ r))
              ∙ cong (∫N-ob Cᴰ ℓP ℓPᴰ g)
                  (lift∫ ((A ⟪ h ⟫) a)
                    (R.∫reind _ _ ∙ sym (R.∫act-seq fᴰ hᴰ (ρ , r))))
              ∙ sym (Aᴰ.∫reind (λ i → Nk (h C.⋆ f) ρ i , (A ⟪ h ⟫) a) _))
          λ {f = h} hᴰ (ρ , r) → Forall∫≡ (Nk h ρ) λ {f = f} fᴰ a →
            Aᴰ.∫reind _ _
            ∙ cong (∫N-ob Cᴰ ℓP ℓPᴰ g)
                (lift∫ a (sym (R.∫act-seq hᴰ fᴰ (ρ , r))))
            ∙ sym (Aᴰ.∫reind (λ i → seqΓ h f ((k ⟦ _ ⟧) ρ) i , a) _
              ∙ Aᴰ.∫reind (λ i → Nk (f C.⋆ h) ρ i , a) _)

        inst-abs : ∀ g → instᴰ (absᴰ g) ≡ g
        inst-abs g = CRNatTransᴰPathP Cᴰ ℓP ℓPᴰ refl λ xᴰ ((ρ , a) , r) →
          Aᴰ.∫reind _ _ ∙ Aᴰ.∫reind _ _
          ∙ cong (∫N-ob Cᴰ ℓP ℓPᴰ g) (lift∫ a (R.∫act-id (ρ , r)))

        abs-inst : ∀ β → absᴰ (instᴰ β) ≡ β
        abs-inst β = CRNatTransᴰPathP Cᴰ ℓP ℓPᴰ refl λ xᴰ (ρ , r) →
          Forall∫≡ refl λ {f = f} fᴰ a →
            Aᴰ.∫reind _ _ ∙ Aᴰ.∫reind _ _
            ∙ inst∫cong Cᴰ.idᴰ a (∫N-hom Cᴰ ℓP ℓPᴰ β fᴰ (ρ , r))
            ∙ Aᴰ.∫reind _ _
            ∙ forall∫cong (β .N-obᴰ xᴰ ρ r .fst) a (Cᴰ.⋆IdL (_ , fᴰ))

      nat : ∀ c c' m β → _
      nat (S , Sᴰ , kS) (R , Rᴰ , kR) m β =
        CRNatTransᴰPathP Cᴰ ℓP ℓPᴰ refl
            (λ {x} xᴰ ((σ , a) , s) →
              Aᴰ.∫reind _ _ ∙ Aᴰ.∫reind _ _
              ∙ inst∫cong Cᴰ.idᴰ a
                  (cong (∫N-ob Cᴰ ℓP ℓPᴰ β) (sym (Mpt xᴰ σ a s)))
              ∙ sym (Aᴰ.∫reind _ _ ∙ Aᴰ.∫reind _ _))
        where
        module R = Pshᴰ Rᴰ
        module S = Pshᴰ Sᴰ
        δ = m .fst
        δᴰ = m .snd .fst
        M = wk Γ .F-hom m .snd .fst
        Mpt : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) σ a s
          → Path R.∫p[ xᴰ ] ((δ ⟦ x ⟧) σ , M .N-obᴰ xᴰ (σ , a) s)
              ((δ ⟦ x ⟧) σ , δᴰ .N-obᴰ xᴰ σ s)
        Mpt xᴰ σ a s = R.∫reind _ _
