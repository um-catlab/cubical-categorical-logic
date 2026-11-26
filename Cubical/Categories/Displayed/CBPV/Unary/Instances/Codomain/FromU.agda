{-# OPTIONS --prop --lossy-unification #-}
module Cubical.Categories.Displayed.CBPV.Unary.Instances.Codomain.FromU where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure

open import Cubical.Prop

open import Cubical.Data.Empty hiding (rec; elim)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.TotalCategory using (∫C)
open import Cubical.Categories.Instances.WalkingArrow
  renaming (WalkingArrow to KIND; Vertex to Kind; l to 𝒱; r to 𝒞)
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Adjoint.UniversalElements
open import Cubical.Categories.Limits.Terminal.More using (Initial')
open import Cubical.Categories.Limits.BinProduct.More using (BinCoProduct)
open import Cubical.Categories.Limits.Pullback.Alt
  using (Pullback; Pullbacks; Slice)

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Sets.Base
  hiding (_[-][-,_])
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects
open import Cubical.Categories.Displayed.Instances.Opposite
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Limits
open import Cubical.Categories.Displayed.Instances.Codomain.Fibration
open import Cubical.Categories.Displayed.Instances.Codomain.Colimits
open import Cubical.Categories.Displayed.Instances.Codomain.Sets
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Additive
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.FromProf
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Displayed.FromU

open UniversalElement

module _ {ℓ : Level} {C : Category (ℓ-suc ℓ) ℓ} (U : Functor C (SET ℓ)) where
  private
    D = ∫C (U→CBPV U)
    module D = Category D
    module CB = Categoryᴰ (U→CBPV U)

  Carrier : D.ob → hSet ℓ
  Carrier (𝒱 , A) = A
  Carrier (𝒞 , B) = U ⟅ B ⟆

  carrier : ∀ {c d} → D [ c , d ] → ⟨ Carrier c ⟩ → ⟨ Carrier d ⟩
  carrier {𝒱 , _} {𝒱 , _} (_ , f) = f
  carrier {𝒱 , _} {𝒞 , _} (_ , f) = f
  carrier {𝒞 , _} {𝒞 , _} (_ , g) = U ⟪ g ⟫
  carrier {𝒞 , _} {𝒱 , _} (ı () , _)

  valueHom : ∀ {W} {c} → (⟨ W ⟩ → ⟨ Carrier c ⟩) → D [ (𝒱 , W) , c ]
  valueHom {c = 𝒱 , _} h = ı tt , h
  valueHom {c = 𝒞 , _} h = ı tt , h

  carrier-valueHom : ∀ {W} {c} (h : ⟨ W ⟩ → ⟨ Carrier c ⟩)
    → carrier (valueHom {c = c} h) ≡ h
  carrier-valueHom {c = 𝒱 , _} h = refl
  carrier-valueHom {c = 𝒞 , _} h = refl

  valueHom≡ : ∀ {W} {c} {h h' : D [ (𝒱 , W) , c ]}
    → carrier h ≡ carrier h' → h ≡ h'
  valueHom≡ {c = 𝒱 , _} p = ΣPathP (refl , p)
  valueHom≡ {c = 𝒞 , _} p = ΣPathP (refl , p)

  carrier-⋆ : ∀ {W} {c d} (h : D [ (𝒱 , W) , c ]) (f : D [ c , d ])
    → carrier (h D.⋆ f) ≡ (λ w → carrier f (carrier h w))
  carrier-⋆ {c = 𝒱 , _} {𝒱 , _} h f = refl
  carrier-⋆ {c = 𝒱 , _} {𝒞 , _} h f = refl
  carrier-⋆ {c = 𝒞 , _} {𝒞 , _} h f = refl
  carrier-⋆ {c = 𝒞 , _} {𝒱 , _} h (ı () , _)

  valueCatIso : ∀ {A B : hSet ℓ} → Iso ⟨ A ⟩ ⟨ B ⟩
    → CatIso D (𝒱 , A) (𝒱 , B)
  valueCatIso e .fst = ı tt , Iso.fun e
  valueCatIso e .snd .isIso.inv = ı tt , Iso.inv e
  valueCatIso e .snd .isIso.sec = ΣPathP (refl , funExt (Iso.sec e))
  valueCatIso e .snd .isIso.ret = ΣPathP (refl , funExt (Iso.ret e))

  module _ {k} {L M : CB.ob[ k ]} {R : hSet ℓ}
    (f : D [ (k , L) , (k , M) ]) (g : D [ (𝒱 , R) , (k , M) ]) where
    private
      isSetM = Carrier (k , M) .snd

      P : hSet ℓ
      P .fst = Σ[ (l , r) ∈ ⟨ Carrier (k , L) ⟩ × ⟨ R ⟩ ]
        carrier f l ≡ carrier g r
      P .snd = isSetΣ (isSet× (Carrier (k , L) .snd) (R .snd)) λ _ →
        isProp→isSet (isSetM _ _)

      π₁ : D [ (𝒱 , P) , (k , L) ]
      π₁ = valueHom (λ w → w .fst .fst)

      π₂ : D [ (𝒱 , P) , (𝒱 , R) ]
      π₂ = ı tt , λ w → w .fst .snd

      π₂⋆g : π₂ D.⋆ g ≡ π₁ D.⋆ f
      π₂⋆g = valueHom≡
        ( carrier-⋆ π₂ g
        ∙ funExt (λ w → sym (w .snd))
        ∙ (λ i w → carrier f (carrier-valueHom {W = P} {c = k , L}
            (λ w → w .fst .fst) (~ i) w))
        ∙ sym (carrier-⋆ π₁ f))

      module _ {W} {z : D [ (𝒱 , W) , (k , M) ]}
        (p₁ : (Slice D (k , M)) [ ((𝒱 , W) , z) , ((k , L) , f) ])
        (p₂ : (Slice D (k , M)) [ ((𝒱 , W) , z) , ((𝒱 , R) , g) ])
        where
        pairFun : ⟨ W ⟩ → ⟨ P ⟩
        pairFun w .fst = carrier (p₁ .fst) w , carrier (p₂ .fst) w
        pairFun w .snd i = (sym (carrier-⋆ (p₁ .fst) f)
          ∙ cong carrier (p₁ .snd ∙ sym (p₂ .snd))
          ∙ carrier-⋆ (p₂ .fst) g) i w

        pair : D [ (𝒱 , W) , (𝒱 , P) ]
        pair = ı tt , pairFun

        pair⋆π₁ : pair D.⋆ π₁ ≡ p₁ .fst
        pair⋆π₁ = valueHom≡ (carrier-⋆ pair π₁
          ∙ λ i w → carrier-valueHom {W = P} {c = k , L}
              (λ w → w .fst .fst) i (pairFun w))

        pair⋆π₂ : pair D.⋆ π₂ ≡ p₂ .fst
        pair⋆π₂ = refl

    ValuePullback : Pullback D f g
    ValuePullback .vertex .fst = 𝒱 , P
    ValuePullback .vertex .snd = π₁ D.⋆ f
    ValuePullback .element .fst = π₁ , refl
    ValuePullback .element .snd = π₂ , π₂⋆g
    ValuePullback .universal ((𝒞 , W) , z) = isIsoToIsEquiv
      ( (λ { (_ , ((ı () , _) , _)) })
      , (λ { (_ , ((ı () , _) , _)) })
      , λ { ((ı () , _) , _) })
    ValuePullback .universal ((𝒱 , W) , z) = isIsoToIsEquiv
      ( (λ (p₁ , p₂) → pair p₁ p₂
          , sym (D.⋆Assoc _ _ _) ∙ cong (D._⋆ f) (pair⋆π₁ p₁ p₂) ∙ p₁ .snd)
      , (λ (p₁ , p₂) → ΣPathP
          ( Σ≡Prop (λ _ → D.isSetHom _ _) (pair⋆π₁ p₁ p₂)
          , Σ≡Prop (λ _ → D.isSetHom _ _) (pair⋆π₂ p₁ p₂)))
      , λ h → Σ≡Prop (λ _ → D.isSetHom _ _) (ΣPathP (refl , funExt λ w →
          ΣPathPProp (λ _ → isSetM _ _) (≡-×
            ( funExt⁻ (carrier-⋆ (h .fst) π₁) w
            ∙ funExt⁻ (carrier-valueHom {W = P} {c = k , L} (λ w → w .fst .fst))
                (h .fst .snd w))
            refl))))

  ValueInitial : Initial' D
  ValueInitial .vertex = 𝒱 , (⊥* , λ ())
  ValueInitial .element = tt
  ValueInitial .universal c = isIsoToIsEquiv
    ( (λ _ → valueHom (λ ()))
    , (λ _ → refl)
    , λ h → valueHom≡ (funExt λ ()))

  module _ (A B : hSet ℓ) where
    private
      A+B : hSet ℓ
      A+B = (⟨ A ⟩ ⊎ ⟨ B ⟩) , isSet⊎ (A .snd) (B .snd)

    ValueBinCoProduct : BinCoProduct D ((𝒱 , A) , (𝒱 , B))
    ValueBinCoProduct .vertex = 𝒱 , A+B
    ValueBinCoProduct .element = (ı tt , inl) , (ı tt , inr)
    ValueBinCoProduct .universal c = isIsoToIsEquiv
      ( (λ (h₁ , h₂) → valueHom (copair h₁ h₂))
      , (λ (h₁ , h₂) → ΣPathP
          ( valueHom≡ (carrier-⋆ (ı tt , inl) (valueHom (copair h₁ h₂))
            ∙ λ i a → carrier-valueHom {W = A+B} {c = c} (copair h₁ h₂) i
                (inl a))
          , valueHom≡ (carrier-⋆ (ı tt , inr) (valueHom (copair h₁ h₂))
            ∙ λ i b → carrier-valueHom {W = A+B} {c = c} (copair h₁ h₂) i
                (inr b))))
      , λ h → valueHom≡ (carrier-valueHom {W = A+B} {c = c} _
          ∙ funExt (elim
              (λ a → funExt⁻ (carrier-⋆ (ı tt , inl) h) a)
              (λ b → funExt⁻ (carrier-⋆ (ı tt , inr) h) b))))
      where
      copair : D [ (𝒱 , A) , c ] → D [ (𝒱 , B) , c ]
        → ⟨ A+B ⟩ → ⟨ Carrier c ⟩
      copair h₁ h₂ = rec (carrier h₁) (carrier h₂)

module _ {ℓ : Level} {C : Category (ℓ-suc ℓ) ℓ} (U : Functor C (SET ℓ))
  (F : LeftAdjoint U) where
  private
    D = ∫C (U→CBPV U)
    module D = Category D
    module C = Category C

  module _ {L M R : C.ob} {f : C [ L , M ]} {g : C [ R , M ]}
    (pb : Pullback C f g) where
    private
      module pb = UniversalElementNotation pb
      P = pb.vertex .fst
      pbπ = pb.vertex .snd
      π₁ = pb.element .fst .fst
      π₂ = pb.element .snd .fst

      module _ (W : hSet ℓ) where
        module FW = UniversalElementNotation (F W)

        ♯ : ∀ {c} → (⟨ W ⟩ → ⟨ U ⟅ c ⟆ ⟩) → C [ FW.vertex , c ]
        ♯ = FW.intro

        U♯η : ∀ {c} (x : ⟨ W ⟩ → ⟨ U ⟅ c ⟆ ⟩)
          → Path (⟨ W ⟩ → ⟨ U ⟅ c ⟆ ⟩)
              (λ w → (U ⟪ ♯ x ⟫) (FW.element w)) x
        U♯η x = FW.β

        U⋆η : ∀ {c d} (k : C [ FW.vertex , c ]) (h : C [ c , d ])
          → Path (⟨ W ⟩ → ⟨ U ⟅ d ⟆ ⟩)
              (λ w → (U ⟪ k C.⋆ h ⟫) (FW.element w))
              (λ w → (U ⟪ h ⟫) ((U ⟪ k ⟫) (FW.element w)))
        U⋆η k h i w = U .Functor.F-seq k h i (FW.element w)

        U⋆η≡ : ∀ {c d} (k : C [ FW.vertex , c ]) (h : C [ c , d ])
          {k' : C [ FW.vertex , d ]} {x : ⟨ W ⟩ → ⟨ U ⟅ d ⟆ ⟩}
          → k C.⋆ h ≡ k'
          → Path (⟨ W ⟩ → ⟨ U ⟅ d ⟆ ⟩) (λ w → (U ⟪ k' ⟫) (FW.element w)) x
          → Path (⟨ W ⟩ → ⟨ U ⟅ d ⟆ ⟩)
              (λ w → (U ⟪ h ⟫) ((U ⟪ k ⟫) (FW.element w))) x
        U⋆η≡ k h e β' =
          sym (U⋆η k h) ∙ (λ i w → (U ⟪ e i ⟫) (FW.element w)) ∙ β'

        ♯-sq : ∀ {c d} (x : ⟨ W ⟩ → ⟨ U ⟅ c ⟆ ⟩) (h : C [ c , d ])
          (y : ⟨ W ⟩ → ⟨ U ⟅ d ⟆ ⟩)
          → Path (⟨ W ⟩ → ⟨ U ⟅ d ⟆ ⟩) (λ w → (U ⟪ h ⟫) (x w)) y
          → ♯ x C.⋆ h ≡ ♯ y
        ♯-sq x h y e = FW.extensionality
          (U⋆η (♯ x) h ∙ (λ i w → (U ⟪ h ⟫) (U♯η x i w)) ∙ e
          ∙ sym (U♯η y))

        ♯-⋆ : ∀ {c d} (x : ⟨ W ⟩ → ⟨ U ⟅ c ⟆ ⟩) (h : C [ c , d ])
          → ♯ (λ w → (U ⟪ h ⟫) (x w)) ≡ ♯ x C.⋆ h
        ♯-⋆ x h = sym (♯-sq x h _ refl)

    private
      SD = Slice D (𝒞 , M)
      SC = Slice C M
      Vert : SD .Category.ob
      Vert = (𝒞 , P) , ı tt , pbπ

      Cone : SD .Category.ob → Type _
      Cone Z = SD [ Z , ((𝒞 , L) , ı tt , f) ]
        × SD [ Z , ((𝒞 , R) , ı tt , g) ]

      module _ {W : C.ob} {z : C [ W , M ]} where
        toC : Cone ((𝒞 , W) , ı tt , z)
          → SC [ (W , z) , (L , f) ] × SC [ (W , z) , (R , g) ]
        toC (p₁ , p₂) =
          (p₁ .fst .snd , cong snd (p₁ .snd))
          , (p₂ .fst .snd , cong snd (p₂ .snd))

        introC : Cone ((𝒞 , W) , ı tt , z) → SC [ (W , z) , pb.vertex ]
        introC ps = pb.intro (toC ps)

      module _ {W : hSet ℓ} {z : ⟨ W ⟩ → ⟨ U ⟅ M ⟆ ⟩} where
        toC♯ : Cone ((𝒱 , W) , ı tt , z)
          → SC [ (F W .vertex , ♯ W z) , (L , f) ]
            × SC [ (F W .vertex , ♯ W z) , (R , g) ]
        toC♯ (p₁ , p₂) =
          (♯ W (p₁ .fst .snd) , ♯-sq W _ f z (cong snd (p₁ .snd)))
          , (♯ W (p₂ .fst .snd) , ♯-sq W _ g z (cong snd (p₂ .snd)))

        intro♯ : Cone ((𝒱 , W) , ı tt , z)
          → SC [ (F W .vertex , ♯ W z) , pb.vertex ]
        intro♯ ps = pb.intro (toC♯ ps)

      elt₁ : SD [ Vert , ((𝒞 , L) , ı tt , f) ]
      elt₁ = (ı tt , π₁) , ΣPathP (refl , pb.element .fst .snd)

      elt₂ : SD [ Vert , ((𝒞 , R) , ı tt , g) ]
      elt₂ = (ı tt , π₂) , ΣPathP (refl , pb.element .snd .snd)

    ComputationPullback : Pullback D (ı tt , f) (ı tt , g)
    ComputationPullback .vertex = Vert
    ComputationPullback .element .fst = elt₁
    ComputationPullback .element .snd = elt₂
    ComputationPullback .universal ((𝒞 , W) , (_ , z)) = isIsoToIsEquiv
      ( (λ ps → (ı tt , introC ps .fst) , ΣPathP (refl , introC ps .snd))
      , (λ ps → ΣPathP
          ( Σ≡Prop (λ _ → D.isSetHom _ _)
              (ΣPathP (refl , cong (λ q → q .fst .fst) (pb.β {p = toC ps})))
          , Σ≡Prop (λ _ → D.isSetHom _ _)
              (ΣPathP (refl , cong (λ q → q .snd .fst) (pb.β {p = toC ps})))))
      , λ h → Σ≡Prop (λ _ → D.isSetHom _ _) (ΣPathP (refl ,
          cong fst (pb.intro≡ {f = h .fst .snd , cong snd (h .snd)}
            (ΣPathP
              ( Σ≡Prop (λ _ → C.isSetHom _ _) refl
              , Σ≡Prop (λ _ → C.isSetHom _ _) refl))))))
    ComputationPullback .universal ((𝒱 , W) , (_ , z)) = isIsoToIsEquiv
      ( (λ ps → (ı tt , λ w → (U ⟪ intro♯ ps .fst ⟫) (F♯.element w))
          , ΣPathP (refl
            , U⋆η≡ W (intro♯ ps .fst) pbπ (intro♯ ps .snd) (U♯η W z)))
      , (λ ps → ΣPathP
          ( Σ≡Prop (λ _ → D.isSetHom _ _) (ΣPathP (refl
            , U⋆η≡ W (intro♯ ps .fst) π₁
                (cong (λ q → q .fst .fst) (pb.β {p = toC♯ ps}))
                (U♯η W (ps .fst .fst .snd))))
          , Σ≡Prop (λ _ → D.isSetHom _ _) (ΣPathP (refl
            , U⋆η≡ W (intro♯ ps .fst) π₂
                (cong (λ q → q .snd .fst) (pb.β {p = toC♯ ps}))
                (U♯η W (ps .snd .fst .snd))))))
      , λ h → Σ≡Prop (λ _ → D.isSetHom _ _) (ΣPathP (refl
          , (λ i w → (U ⟪ intro♯≡ h i ⟫) (F♯.element w))
          ∙ U♯η W (h .fst .snd))))
      where
      module F♯ = UniversalElementNotation (F W)

      intro♯≡ : (h : SD [ ((𝒱 , W) , ı tt , z) , Vert ])
        → intro♯ (h ⋆⟨ SD ⟩ elt₁ , h ⋆⟨ SD ⟩ elt₂) .fst ≡ ♯ W (h .fst .snd)
      intro♯≡ h = cong fst (pb.intro≡
        {f = ♯ W (h .fst .snd) , ♯-sq W _ pbπ z (cong snd (h .snd))}
        (ΣPathP
          ( Σ≡Prop (λ _ → C.isSetHom _ _) (♯-⋆ W (h .fst .snd) π₁)
          , Σ≡Prop (λ _ → C.isSetHom _ _) (♯-⋆ W (h .fst .snd) π₂))))

module _ {ℓ : Level} {C : Category (ℓ-suc ℓ) ℓ} (U : Functor C (SET ℓ))
  {Cᴰ : Categoryᴰ C (ℓ-suc ℓ) ℓ} (Uᴰ : Functorᴰ U Cᴰ (SETᴰ ℓ ℓ))
  (cmpC : ∀ {B} → Categoryᴰ.ob[_] Cᴰ B → Categoryᴰ.ob[_] (Codomain C) B)
  where
  private
    D = ∫C (U→CBPV U)
    module D = Category D
    module Cᴰ = Categoryᴰ Cᴰ
    module CBᴰ = Categoryᴰ (U→CBPVᴰ U Uᴰ)
    module SETᴰ = Categoryᴰ (SETᴰ ℓ ℓ)

  cmpU : ∀ {c} → CBᴰ.ob[ c ] → Categoryᴰ.ob[_] (Codomain D) c
  cmpU {𝒱 , A} P = (𝒱 , ∫El ℓ P) , ı tt , fst
  cmpU {𝒞 , B} Bᴰ = (𝒞 , cmpC Bᴰ .fst) , ı tt , cmpC Bᴰ .snd

  UCod : CBPVCatᴰ (U→CBPV U) (ℓ-suc ℓ) ℓ
  UCod = ChangeOfObjectsᴰ (Codomain D) cmpU

  UCodReind : ChosenReind UCod
  UCodReind = ChangeOfObjectsReind (Codomain D) cmpU (CodomainReind D)

  private
    instance
      CodDReind : ChosenReind (Codomain D)
      CodDReind = CodomainReind D

  private
    cmpV : ∀ {X} → SETᴰ.ob[ X ] → Categoryᴰ.ob[_] (Codomain D) (𝒱 , X)
    cmpV {X} = cmpU {𝒱 , X}

    valueHomD : ∀ {A B : hSet ℓ} → (⟨ A ⟩ → ⟨ B ⟩) → D [ (𝒱 , A) , (𝒱 , B) ]
    valueHomD f = ı tt , f

    module UCod = Categoryᴰ UCod
    module UCodR = ChosenReindNotation UCod ⦃ UCodReind ⦄

  ValueTerminalsⱽUCod : ValueTerminalsⱽ UCod
  ValueTerminalsⱽUCod X =
    TerminalⱽChangeOfObjects (Codomain D) cmpU {x = 𝒱 , X}
      (TerminalsⱽCodomain (𝒱 , X)) 𝟙Cod
      (CatIsoⱽCodomain D (valueCatIso U 𝟙CodIso) refl)

  module _ {X : hSet ℓ} (a b : SETᴰ.ob[ X ]) where
    private
      transferred : BinProductⱽ UCod a b
      transferred =
        BinProductⱽChangeOfObjects (Codomain D) cmpU {x = 𝒱 , X}
          (BinProductⱽCodomain (cmpV a) (cmpV b)
            (ValuePullback U (cmpV a .snd) (cmpV b .snd)))
          (a ×Cod b)
          (CatIsoⱽCodomain D (valueCatIso U (×CodIso a b))
            (ΣPathP (refl , funExt λ z → z .snd .fst .snd)))

      π₁ᴰ : UCod.Hom[ D.id {x = 𝒱 , X} ][ a ×Cod b , a ]
      π₁ᴰ = (ı tt , λ z → z .snd .fst .fst)
        , ΣPathP (refl , funExt λ z → z .snd .fst .snd)

      π₂ᴰ : UCod.Hom[ D.id {x = 𝒱 , X} ][ a ×Cod b , b ]
      π₂ᴰ = (ı tt , λ z → z .snd .snd .fst)
        , ΣPathP (refl , funExt λ z → z .snd .snd .snd)

      pairᴰ : ∀ {Γ} {c : CBᴰ.ob[ Γ ]} {k : D [ Γ , (𝒱 , X) ]}
        → UCod.Hom[ k ][ c , a ] → UCod.Hom[ k ][ c , b ]
        → UCod.Hom[ k ][ c , a ×Cod b ]
      pairᴰ {𝒱 , W} {k = _ , k} g₁ g₂ =
        (ı tt , λ z → k (z .fst)
          , (g₁ .fst .snd z , λ i → g₁ .snd i .snd z)
          , (g₂ .fst .snd z , λ i → g₂ .snd i .snd z)) , refl
      pairᴰ {𝒞 , W} {k = ı () , _}

    ValueBinProductⱽUCod : BinProductⱽ UCod a b
    ValueBinProductⱽUCod .fst = a ×Cod b
    ValueBinProductⱽUCod .snd = improvePshIso (transferred .snd)
      ( (λ (_ , _ , k) h →
          UCodR.reind⟨ D.⋆IdR k ⟩ (h UCod.⋆ᴰ π₁ᴰ)
          , UCodR.reind⟨ D.⋆IdR k ⟩ (h UCod.⋆ᴰ π₂ᴰ))
      , funExt λ { ((𝒱 , W) , c , k) → funExt λ h →
                     ≡-× (Codomain≡ D refl refl) (Codomain≡ D refl refl)
                 ; ((𝒞 , W) , c , (ı () , _)) })
      ( (λ _ (g₁ , g₂) → pairᴰ g₁ g₂)
      , funExt λ { ((𝒱 , W) , c , k) → funExt λ (g₁ , g₂) →
                     Codomain≡ D refl (ΣPathP (refl , funExt λ z →
                       ΣPathP ((λ i → g₁ .snd i .snd z)
                         , ΣPathP (FibPathP ℓ _ refl , FibPathP ℓ _ refl))))
                 ; ((𝒞 , W) , c , (ı () , _)) })

  ValueBinProductsⱽUCod : ValueBinProductsⱽ UCod
  ValueBinProductsⱽUCod = ValueBinProductⱽUCod

  module _ {A A' : hSet ℓ} (f : ⟨ A ⟩ → ⟨ A' ⟩) (P : SETᴰ.ob[ A' ]) where
    private
      transferred : CartesianLift UCod (valueHomD f) P
      transferred =
        CartesianLiftChangeOfObjects (Codomain D) cmpU (valueHomD f)
          (CartesianLiftCodomain (cmpV P) (𝒱 , A) (valueHomD f)
            (ValuePullback U (cmpV P .snd) (valueHomD f)))
          (Pull f P)
          (CatIsoⱽCodomain D (valueCatIso U (PullCodIso f P)) refl)

      πPull : UCod.Hom[ valueHomD f ][ Pull f P , P ]
      πPull = (ı tt , λ z → z .snd .fst)
        , ΣPathP (refl , funExt λ z → z .snd .snd)

      introᴰ : ∀ {Γ} {c : CBᴰ.ob[ Γ ]} {k : D [ Γ , (𝒱 , A) ]}
        → UCod.Hom[ k D.⋆ valueHomD f ][ c , P ]
        → UCod.Hom[ k ][ c , Pull f P ]
      introᴰ {𝒱 , W} {k = _ , k} gᴰ .fst =
        ı tt , λ z → k (z .fst) , gᴰ .fst .snd z , λ i → gᴰ .snd i .snd z
      introᴰ {𝒱 , W} {k = _ , k} gᴰ .snd = refl
      introᴰ {𝒞 , W} {k = ı () , _}

    ValueCartesianLiftUCod : CartesianLift UCod (valueHomD f) P
    ValueCartesianLiftUCod .fst = Pull f P
    ValueCartesianLiftUCod .snd = improvePshIso (transferred .snd)
      ( (λ _ hᴰ → hᴰ UCod.⋆ᴰ πPull)
      , funExt λ { ((𝒱 , W) , c , k) → funExt λ hᴰ →
                     Codomain≡ D refl refl
                 ; ((𝒞 , W) , c , (ı () , _)) })
      ( (λ _ → introᴰ)
      , funExt λ { ((𝒱 , W) , c , k) → funExt λ gᴰ →
                     Codomain≡ D refl (ΣPathP (refl , funExt λ z →
                       ΣPathP (refl , ΣPathPProp (λ _ → A' .snd _ _) refl)))
                 ; ((𝒞 , W) , c , (ı () , _)) })

  ValueCartesianLiftsUCod : hasVerticalCartesianLiftsAt UCod 𝒱
  ValueCartesianLiftsUCod f P = ValueCartesianLiftUCod f P

  ValueInitialsⱽUCod : ValueInitialsⱽ UCod
  ValueInitialsⱽUCod X =
    InitialⱽChangeOfObjects (Codomain D) cmpU {x = 𝒱 , X}
      (InitialsⱽCodomain (ValueInitial U) (𝒱 , X)) 𝟘Cod
      (CatIsoⱽCodomain^op D (valueCatIso U 𝟘CodIso)
        (ΣPathP (refl , funExt λ { (_ , ()) })))

  module _ {X : hSet ℓ} (a b : SETᴰ.ob[ X ]) where
    private
      transferred : BinCoProductⱽ UCod a b
      transferred =
        BinCoProductⱽChangeOfObjects (Codomain D) cmpU {x = 𝒱 , X}
          (BinCoProductⱽCodomain (cmpV a) (cmpV b)
            (ValueBinCoProduct U (∫El ℓ a) (∫El ℓ b)))
          (a +Cod b)
          (CatIsoⱽCodomain^op D (valueCatIso U (+CodIso a b))
            (ΣPathP (refl , funExt (+Cod-tri a b))))

      σ₁ᴰ : UCod.Hom[ D.id {x = 𝒱 , X} ][ a , a +Cod b ]
      σ₁ᴰ = (ı tt , λ z → z .fst , inl (z .snd)) , refl

      σ₂ᴰ : UCod.Hom[ D.id {x = 𝒱 , X} ][ b , a +Cod b ]
      σ₂ᴰ = (ı tt , λ z → z .fst , inr (z .snd)) , refl

      caseᴰ : ∀ {Γ} {c : CBᴰ.ob[ Γ ]} {k : D [ (𝒱 , X) , Γ ]}
        → UCod.Hom[ k ][ a , c ] → UCod.Hom[ k ][ b , c ]
        → UCod.Hom[ k ][ a +Cod b , c ]
      caseᴰ {𝒱 , W} g h .fst .fst = ı tt
      caseᴰ {𝒱 , W} g h .fst .snd (x , inl p) = g .fst .snd (x , p)
      caseᴰ {𝒱 , W} g h .fst .snd (x , inr q) = h .fst .snd (x , q)
      caseᴰ {𝒱 , W} g h .snd i .fst = ı tt
      caseᴰ {𝒱 , W} g h .snd i .snd (x , inl p) = g .snd i .snd (x , p)
      caseᴰ {𝒱 , W} g h .snd i .snd (x , inr q) = h .snd i .snd (x , q)
      caseᴰ {𝒞 , W} g h .fst .fst = ı tt
      caseᴰ {𝒞 , W} g h .fst .snd (x , inl p) = g .fst .snd (x , p)
      caseᴰ {𝒞 , W} g h .fst .snd (x , inr q) = h .fst .snd (x , q)
      caseᴰ {𝒞 , W} g h .snd i .fst = ı tt
      caseᴰ {𝒞 , W} g h .snd i .snd (x , inl p) = g .snd i .snd (x , p)
      caseᴰ {𝒞 , W} g h .snd i .snd (x , inr q) = h .snd i .snd (x , q)

    ValueBinCoProductⱽUCod : BinCoProductⱽ UCod a b
    ValueBinCoProductⱽUCod .fst = a +Cod b
    ValueBinCoProductⱽUCod .snd = improvePshIso (transferred .snd)
      ( (λ (_ , _ , k) h →
          UCodR.reind⟨ D.⋆IdL k ⟩ (σ₁ᴰ UCod.⋆ᴰ h)
          , UCodR.reind⟨ D.⋆IdL k ⟩ (σ₂ᴰ UCod.⋆ᴰ h))
      , funExt λ { ((𝒱 , W) , c , k) → funExt λ h →
                     ≡-× (Codomain≡ D refl refl) (Codomain≡ D refl refl)
                 ; ((𝒞 , W) , c , k) → funExt λ h →
                     ≡-× (Codomain≡ D refl refl) (Codomain≡ D refl refl) })
      ( (λ _ (g , h) → caseᴰ g h)
      , funExt λ { ((𝒱 , W) , c , k) → funExt λ (g , h) →
                     Codomain≡ D refl (ΣPathP (refl ,
                       funExt λ { (x , inl p) → refl ; (x , inr q) → refl }))
                 ; ((𝒞 , W) , c , k) → funExt λ (g , h) →
                     Codomain≡ D refl (ΣPathP (refl ,
                       funExt λ { (x , inl p) → refl ; (x , inr q) → refl }))
                 })

  ValueBinCoProductsⱽUCod : ValueBinCoProductsⱽ UCod
  ValueBinCoProductsⱽUCod = ValueBinCoProductⱽUCod

  module _ {A A' : hSet ℓ} (f : ⟨ A ⟩ → ⟨ A' ⟩) (P : SETᴰ.ob[ A ]) where
    private
      transferred : CartesianLift (UCod ^opᴰ) (valueHomD f) P
      transferred =
        OpcartesianLiftChangeOfObjects (Codomain D) cmpU (valueHomD f)
          (isOpfibrationCodomain (cmpV P) (𝒱 , A') (valueHomD f))
          (Push f P)
          (CatIsoⱽCodomain^op D (valueCatIso U (PushCodIso f P))
            (ΣPathP (refl , funExt λ w → w .snd .snd)))

      σᴰ : UCod.Hom[ valueHomD f ][ P , Push f P ]
      σᴰ = (ı tt , λ z → f (z .fst) , z , refl) , refl

      introᴰ : ∀ {Γ} {c : CBᴰ.ob[ Γ ]} {k : D [ (𝒱 , A') , Γ ]}
        → UCod.Hom[ valueHomD f D.⋆ k ][ P , c ]
        → UCod.Hom[ k ][ Push f P , c ]
      introᴰ {𝒱 , W} {k = _ , k} gᴰ .fst =
        ı tt , λ w → gᴰ .fst .snd (w .snd .fst)
      introᴰ {𝒱 , W} {k = _ , k} gᴰ .snd = ΣPathP (refl , funExt λ w →
        (λ i → gᴰ .snd i .snd (w .snd .fst)) ∙ cong k (w .snd .snd))
      introᴰ {𝒞 , W} {k = _ , k} gᴰ .fst =
        ı tt , λ w → gᴰ .fst .snd (w .snd .fst)
      introᴰ {𝒞 , W} {k = _ , k} gᴰ .snd = ΣPathP (refl , funExt λ w →
        (λ i → gᴰ .snd i .snd (w .snd .fst)) ∙ cong k (w .snd .snd))

    ValueOpcartesianLiftUCod : CartesianLift (UCod ^opᴰ) (valueHomD f) P
    ValueOpcartesianLiftUCod .fst = Push f P
    ValueOpcartesianLiftUCod .snd = improvePshIso (transferred .snd)
      ( (λ _ hᴰ → σᴰ UCod.⋆ᴰ hᴰ)
      , funExt λ { ((𝒱 , W) , c , k) → funExt λ hᴰ → Codomain≡ D refl refl
                 ; ((𝒞 , W) , c , k) → funExt λ hᴰ → Codomain≡ D refl refl })
      ( (λ _ → introᴰ)
      , funExt λ { ((𝒱 , W) , c , k) → funExt λ gᴰ → Codomain≡ D refl refl
                 ; ((𝒞 , W) , c , k) → funExt λ gᴰ → Codomain≡ D refl refl })

  ValueOpcartesianLiftsUCod : hasVerticalOpcartesianLiftsAt UCod 𝒱
  ValueOpcartesianLiftsUCod f P = ValueOpcartesianLiftUCod f P

  module _ {A : hSet ℓ} {B : C .Category.ob} (f : ⟨ A ⟩ → ⟨ U ⟅ B ⟆ ⟩)
    (Bᴰ : Cᴰ.ob[ B ]) where
    private
      π = U ⟪ cmpC Bᴰ .snd ⟫

      hetHom : D [ (𝒱 , A) , (𝒞 , B) ]
      hetHom = ı tt , f

    PullU : SETᴰ.ob[ A ]
    PullU a .fst = Σ[ x ∈ ⟨ U ⟅ cmpC Bᴰ .fst ⟆ ⟩ ] π x ≡ f a
    PullU a .snd = isSetΣ ((U ⟅ cmpC Bᴰ .fst ⟆) .snd) λ _ →
      isProp→isSet ((U ⟅ B ⟆) .snd _ _)

    private
      transferred : CartesianLift UCod hetHom Bᴰ
      transferred =
        CartesianLiftChangeOfObjects (Codomain D) cmpU hetHom
          (CartesianLiftCodomain (cmpU {𝒞 , B} Bᴰ) (𝒱 , A) hetHom
            (ValuePullback U (cmpU {𝒞 , B} Bᴰ .snd) hetHom))
          PullU
          (CatIsoⱽCodomain D
            (valueCatIso U (iso
              (λ z → (z .snd .fst , z .fst) , z .snd .snd)
              (λ w → w .fst .snd , w .fst .fst , w .snd)
              (λ _ → refl) (λ _ → refl)))
            refl)

      πU : UCod.Hom[ hetHom ][ PullU , Bᴰ ]
      πU .fst = ı tt , λ z → z .snd .fst
      πU .snd = ΣPathP (refl , funExt λ z → z .snd .snd)

      introU : ∀ {Γ} {c : CBᴰ.ob[ Γ ]} {k : D [ Γ , (𝒱 , A) ]}
        → UCod.Hom[ k D.⋆ hetHom ][ c , Bᴰ ] → UCod.Hom[ k ][ c , PullU ]
      introU {𝒱 , W} {k = _ , k} gᴰ .fst =
        ı tt , λ z → k (z .fst) , gᴰ .fst .snd z , λ i → gᴰ .snd i .snd z
      introU {𝒱 , W} {k = _ , k} gᴰ .snd = refl
      introU {𝒞 , W} {k = ı () , _}

    UCod-Uⱽ : CartesianLift UCod hetHom Bᴰ
    UCod-Uⱽ .fst = PullU
    UCod-Uⱽ .snd = improvePshIso (transferred .snd)
      ( (λ _ hᴰ → hᴰ UCod.⋆ᴰ πU)
      , funExt λ { ((𝒱 , W) , c , k) → funExt λ hᴰ →
                     Codomain≡ D refl refl
                 ; ((𝒞 , W) , c , (ı () , _)) })
      ( (λ _ → introU)
      , funExt λ { ((𝒱 , W) , c , k) → funExt λ gᴰ →
                     Codomain≡ D refl (ΣPathP (refl , funExt λ z →
                       ΣPathP (refl , ΣPathPProp
                         (λ _ → (U ⟅ B ⟆) .snd _ _) refl)))
                 ; ((𝒞 , W) , c , (ı () , _)) })

  module _ (F : LeftAdjoint U) (pbC : Pullbacks C)
    (FibC : ∀ {M B} → C [ M , B ] → Cᴰ.ob[ B ])
    (fibIso : ∀ {M B} (h : C [ M , B ])
      → Σ[ e ∈ CatIso C (cmpC (FibC h) .fst) M ]
          e .fst ⋆⟨ C ⟩ h ≡ cmpC (FibC h) .snd)
    where
    private
      module C = Category C

      fibIsoⱽ : ∀ {M B} (h : C [ M , B ])
        → CatIsoⱽ (Codomain D) (cmpU {𝒞 , B} (FibC h)) ((𝒞 , M) , ı tt , h)
      fibIsoⱽ h = CatIsoⱽCodomain D
        ( (ı tt , fibIso h .fst .fst)
        , isiso (ı tt , fibIso h .fst .snd .isIso.inv)
            (ΣPathP (refl , fibIso h .fst .snd .isIso.sec))
            (ΣPathP (refl , fibIso h .fst .snd .isIso.ret)))
        (ΣPathP (refl , fibIso h .snd))

    ComputationTerminalsⱽUCod : ComputationTerminalsⱽ UCod
    ComputationTerminalsⱽUCod B =
      TerminalⱽChangeOfObjects (Codomain D) cmpU {x = 𝒞 , B}
        (TerminalsⱽCodomain (𝒞 , B)) (FibC (C.id {B})) (fibIsoⱽ C.id)

    ComputationBinProductsⱽUCod : ComputationBinProductsⱽ UCod
    ComputationBinProductsⱽUCod {B} a b =
      BinProductⱽChangeOfObjects (Codomain D) cmpU {x = 𝒞 , B}
        (BinProductⱽCodomain (cmpU {𝒞 , B} a) (cmpU {𝒞 , B} b)
          (ComputationPullback U F (pbC (cmpC a .snd) (cmpC b .snd))))
        (FibC (pbC (cmpC a .snd) (cmpC b .snd) .vertex .snd))
        (fibIsoⱽ _)

    ComputationCartesianLiftsUCod : hasVerticalCartesianLiftsAt UCod 𝒞
    ComputationCartesianLiftsUCod {B} {B'} ϕ Bᴰ =
      CartesianLiftChangeOfObjects (Codomain D) cmpU ϕ' cl
        (FibC (cl .fst .snd .snd)) (fibIsoⱽ _)
      where
      ϕ' : D [ (𝒞 , B) , (𝒞 , B') ]
      ϕ' = ı tt , ϕ

      cl : CartesianLift (Codomain D) ϕ' (cmpU {𝒞 , B'} Bᴰ)
      cl = CartesianLiftCodomain (cmpU {𝒞 , B'} Bᴰ) (𝒞 , B) ϕ'
        (ComputationPullback U F (pbC (cmpC Bᴰ .snd) ϕ))

  module _ (F : LeftAdjoint U)
    (FibC : ∀ {M B} → C [ M , B ] → Cᴰ.ob[ B ])
    (fibIso : ∀ {M B} (h : C [ M , B ])
      → Σ[ e ∈ CatIso C (cmpC (FibC h) .fst) M ]
          e .fst ⋆⟨ C ⟩ h ≡ cmpC (FibC h) .snd)
    {A : hSet ℓ} {B : C .Category.ob} (f : ⟨ A ⟩ → ⟨ U ⟅ B ⟆ ⟩)
    (Aᴰ : SETᴰ.ob[ A ]) where
    private
      module C = Category C
      module FA = UniversalElementNotation (F (∫El ℓ Aᴰ))

      hetHom : D [ (𝒱 , A) , (𝒞 , B) ]
      hetHom = ı tt , f

    FreeFib : Cᴰ.ob[ B ]
    FreeFib = FibC (FA.intro (λ z → f (z .fst)))

    private
      ♯f = FA.intro (λ z → f (z .fst))
      e = fibIso ♯f .fst
      e⁻ = e .snd .isIso.inv
      π' = cmpC FreeFib .snd

      U-seq : ∀ {a b c} (k : C [ a , b ]) (l : C [ b , c ]) x
        → (U ⟪ k C.⋆ l ⟫) x ≡ (U ⟪ l ⟫) ((U ⟪ k ⟫) x)
      U-seq k l x i = U .Functor.F-seq k l i x

      e⁻⋆e : ∀ {c} (k : C [ FA.vertex , c ]) → e⁻ C.⋆ (e .fst C.⋆ k) ≡ k
      e⁻⋆e k = sym (C.⋆Assoc _ _ _)
        ∙ cong (C._⋆ k) (e .snd .isIso.sec) ∙ C.⋆IdL _

      unit : ⟨ ∫El ℓ Aᴰ ⟩ → ⟨ U ⟅ cmpC FreeFib .fst ⟆ ⟩
      unit z = (U ⟪ e⁻ ⟫) (FA.element z)

      unit-π : ∀ z → (U ⟪ π' ⟫) (unit z) ≡ f (z .fst)
      unit-π z = sym (U-seq e⁻ π' (FA.element z))
        ∙ (λ i → (U ⟪ (cong (e⁻ C.⋆_) (sym (fibIso ♯f .snd)) ∙ e⁻⋆e ♯f) i ⟫)
            (FA.element z))
        ∙ (λ i → FA.β {p = λ z → f (z .fst)} i z)

      σ : UCod.Hom[ hetHom ][ Aᴰ , FreeFib ]
      σ .fst = ı tt , unit
      σ .snd = ΣPathP (refl , funExt unit-π)

      η : Categoryᴰ.Hom[_][_,_] (Codomain D) (D.id {x = 𝒞 , B})
        (OpcartesianLiftCodomain (cmpV Aᴰ) (𝒞 , B) hetHom .fst)
        (cmpU {𝒞 , B} FreeFib)
      η .fst = ı tt , unit
      η .snd = ΣPathP (refl , funExt λ z →
        unit-π z ∙ sym (λ i → U .Functor.F-id i (f (z .fst))))

      ext : ∀ {Γ} {c : CBᴰ.ob[ Γ ]} {g : D [ (𝒞 , B) , Γ ]}
        → Categoryᴰ.Hom[_][_,_] (Codomain D) g
            (OpcartesianLiftCodomain (cmpV Aᴰ) (𝒞 , B) hetHom .fst) (cmpU c)
        → UCod.Hom[ g ][ FreeFib , c ]
      ext {𝒞 , C'} {c} {g = _ , ψ} h .fst =
        ı tt , e .fst C.⋆ FA.intro (h .fst .snd)
      ext {𝒞 , C'} {c} {g = _ , ψ} h .snd = ΣPathP (refl ,
        C.⋆Assoc _ _ _
        ∙ cong (e .fst C.⋆_) (FA.extensionality (funExt λ z →
            U-seq (FA.intro (h .fst .snd)) (cmpC c .snd) (FA.element z)
            ∙ cong (U ⟪ cmpC c .snd ⟫) (λ i → FA.β {p = h .fst .snd} i z)
            ∙ (λ i → h .snd i .snd z)
            ∙ cong (U ⟪ ψ ⟫) (λ i → FA.β {p = λ z → f (z .fst)} (~ i) z)
            ∙ sym (U-seq ♯f ψ (FA.element z))))
        ∙ sym (C.⋆Assoc _ _ _)
        ∙ cong (C._⋆ ψ) (fibIso ♯f .snd))
      ext {𝒱 , _} {g = ı () , _}

      ext-sec : ∀ {Γ} {c : CBᴰ.ob[ Γ ]} {g : D [ (𝒞 , B) , Γ ]}
        (h : Categoryᴰ.Hom[_][_,_] (Codomain D) g
          (OpcartesianLiftCodomain (cmpV Aᴰ) (𝒞 , B) hetHom .fst) (cmpU c))
        → ChosenReindNotation._⋆ⱽᴰ_ (Codomain D) η (ext h) ≡ h
      ext-sec {𝒞 , C'} {c} {g = _ , ψ} h = Codomain≡ D refl (ΣPathP (refl ,
        funExt λ z → sym (U-seq e⁻ _ (FA.element z))
          ∙ (λ i → (U ⟪ e⁻⋆e (FA.intro (h .fst .snd)) i ⟫) (FA.element z))
          ∙ (λ i → FA.β {p = h .fst .snd} i z)))
      ext-sec {𝒱 , _} {g = ı () , _}

      ext-ret : ∀ {Γ} {c : CBᴰ.ob[ Γ ]} {g : D [ (𝒞 , B) , Γ ]}
        (h : UCod.Hom[ g ][ FreeFib , c ])
        → ext (ChosenReindNotation._⋆ⱽᴰ_ (Codomain D) η h) ≡ h
      ext-ret {𝒞 , C'} {c} {g = _ , ψ} h = Codomain≡ D refl (ΣPathP (refl ,
        cong (e .fst C.⋆_) (FA.intro≡ (funExt λ z →
          sym (U-seq e⁻ (h .fst .snd) (FA.element z))))
        ∙ sym (C.⋆Assoc _ _ _)
        ∙ cong (C._⋆ h .fst .snd) (e .snd .isIso.ret) ∙ C.⋆IdL _))
      ext-ret {𝒱 , _} {g = ı () , _}

      reflected : CartesianLift (UCod ^opᴰ) hetHom Aᴰ
      reflected =
        ReflectedOpcartesianLiftChangeOfObjects (Codomain D) cmpU hetHom
          (OpcartesianLiftCodomain (cmpV Aᴰ) (𝒞 , B) hetHom) FreeFib
          η ext ext-sec ext-ret

      improved : CartesianLift (UCod ^opᴰ) hetHom Aᴰ
      improved .fst = FreeFib
      improved .snd = improvePshIso (reflected .snd)
        ( (λ _ hᴰ → σ UCod.⋆ᴰ hᴰ)
        , funExt λ { ((𝒱 , W) , c , (ı () , _))
                   ; ((𝒞 , W) , c , k) → funExt λ hᴰ → Codomain≡ D refl refl })
        ( (λ _ q → ext (q .fst , q .snd ∙ sym (D.⋆Assoc _ _ _)))
        , funExt λ { ((𝒱 , W) , c , (ı () , _))
                   ; ((𝒞 , W) , c , k) → funExt λ gᴰ → Codomain≡ D refl refl })

    UCod-Fⱽ : CartesianLift (UCod ^opᴰᴰ) hetHom Aᴰ
    UCod-Fⱽ = CartesianLift^opᴰ→^opᴰᴰ UCod improved
