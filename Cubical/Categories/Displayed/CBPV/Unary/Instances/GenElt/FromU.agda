{-# OPTIONS --prop --lossy-unification #-}
module Cubical.Categories.Displayed.CBPV.Unary.Instances.GenElt.FromU where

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
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects
open import Cubical.Categories.Displayed.Instances.Opposite
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Limits
open import Cubical.Categories.Displayed.Instances.GenElt.Fibration
open import Cubical.Categories.Displayed.Instances.GenElt.Colimits
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Additive
open import Cubical.Categories.Displayed.CBPV.Unary.MultiplicativeAdditive
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.FromProf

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

  carrier-valueHom : ∀ W c (h : ⟨ W ⟩ → ⟨ Carrier c ⟩)
    → carrier (valueHom {c = c} h) ≡ h
  carrier-valueHom W (𝒱 , _) h = refl
  carrier-valueHom W (𝒞 , _) h = refl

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
        ∙ (λ i w → carrier f (carrier-valueHom P (k , L)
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
          ∙ λ i w → carrier-valueHom P (k , L)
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
            ∙ funExt⁻ (carrier-valueHom P (k , L) (λ w → w .fst .fst))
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
            ∙ λ i a → carrier-valueHom A+B c (copair h₁ h₂) i
                (inl a))
          , valueHom≡ (carrier-⋆ (ı tt , inr) (valueHom (copair h₁ h₂))
            ∙ λ i b → carrier-valueHom A+B c (copair h₁ h₂) i
                (inr b))))
      , λ h → valueHom≡ (carrier-valueHom A+B c _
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

        U♯η : ∀ {c} (x : ⟨ W ⟩ → ⟨ U ⟅ c ⟆ ⟩)
          → Path (⟨ W ⟩ → ⟨ U ⟅ c ⟆ ⟩)
              (λ w → (U ⟪ FW.intro x ⟫) (FW.element w)) x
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
          → FW.intro x C.⋆ h ≡ FW.intro y
        ♯-sq x h y e = FW.extensionality
          (U⋆η (FW.intro x) h ∙ (λ i w → (U ⟪ h ⟫) (U♯η x i w)) ∙ e
          ∙ sym (U♯η y))

        ♯-⋆ : ∀ {c d} (x : ⟨ W ⟩ → ⟨ U ⟅ c ⟆ ⟩) (h : C [ c , d ])
          → FW.intro (λ w → (U ⟪ h ⟫) (x w)) ≡ FW.intro x C.⋆ h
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
          → SC [ (F W .vertex , FW.intro W z) , (L , f) ]
            × SC [ (F W .vertex , FW.intro W z) , (R , g) ]
        toC♯ (p₁ , p₂) =
          (FW.intro W (p₁ .fst .snd) , ♯-sq W _ f z (cong snd (p₁ .snd)))
          , (FW.intro W (p₂ .fst .snd) , ♯-sq W _ g z (cong snd (p₂ .snd)))

        intro♯ : Cone ((𝒱 , W) , ı tt , z)
          → SC [ (F W .vertex , FW.intro W z) , pb.vertex ]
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
      ( (λ ps → (ı tt , λ w → (U ⟪ intro♯ ps .fst ⟫) (FW.element W w))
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
          , (λ i w → (U ⟪ intro♯≡ h i ⟫) (FW.element W w))
          ∙ U♯η W (h .fst .snd))))
      where
      intro♯≡ : (h : SD [ ((𝒱 , W) , ı tt , z) , Vert ])
        → intro♯ (h ⋆⟨ SD ⟩ elt₁ , h ⋆⟨ SD ⟩ elt₂) .fst
          ≡ FW.intro W (h .fst .snd)
      intro♯≡ h = cong fst (pb.intro≡
        {f = FW.intro W (h .fst .snd) , ♯-sq W _ pbπ z (cong snd (h .snd))}
        (ΣPathP
          ( Σ≡Prop (λ _ → C.isSetHom _ _) (♯-⋆ W (h .fst .snd) π₁)
          , Σ≡Prop (λ _ → C.isSetHom _ _) (♯-⋆ W (h .fst .snd) π₂))))

module _ {ℓ : Level} {C : Category (ℓ-suc ℓ) ℓ} (U : Functor C (SET ℓ)) where
  private
    D = ∫C (U→CBPV U)
    module D = Category D
    module C = Category C

  UOb : D.ob → Type (ℓ-suc ℓ)
  UOb (𝒱 , A) = Categoryᴰ.ob[ GENELT (SET ℓ) ] A
  UOb (𝒞 , B) = Categoryᴰ.ob[ GENELT C ] B

  cmpU : ∀ {c} → UOb c → Categoryᴰ.ob[_] (GENELT D) c
  cmpU {𝒱 , A} P = (𝒱 , P .fst) , ı tt , P .snd
  cmpU {𝒞 , B} P = (𝒞 , P .fst) , ı tt , P .snd

  UGenElt : ChosenReindCategoryᴰ (∫C (U→CBPV U)) (ℓ-suc ℓ) ℓ
  UGenElt = ChangeOfObjectsReind (GENELTReind D) cmpU

  private
    module UGenElt = ChosenReindNotation UGenElt

    valueHomD : ∀ {A B : hSet ℓ} → (⟨ A ⟩ → ⟨ B ⟩) → D [ (𝒱 , A) , (𝒱 , B) ]
    valueHomD f = ı tt , f

  ValueTerminalsⱽUGenElt : ValueTerminalsⱽ UGenElt.Cᴰ
  ValueTerminalsⱽUGenElt X =
    TerminalⱽChangeOfObjects (GENELTReind D) cmpU (𝒱 , X)
      (X , λ x → x) (TerminalsⱽGENELT (𝒱 , X) .snd)

  module _ {X : hSet ℓ} (a b : UOb (𝒱 , X)) where
    private
      bp = BinProductⱽGENELT (cmpU {𝒱 , X} a) (cmpU {𝒱 , X} b)
        (ValuePullback U (cmpU {𝒱 , X} a .snd) (cmpU {𝒱 , X} b .snd))

    ValueBinProductsⱽUGenElt : BinProductⱽ UGenElt.Cᴰ a b
    ValueBinProductsⱽUGenElt =
      BinProductⱽChangeOfObjects (GENELTReind D) cmpU (𝒱 , X)
        (bp .fst .fst .snd , bp .fst .snd .snd) (bp .snd)

  module _ {A A' : hSet ℓ} (f : ⟨ A ⟩ → ⟨ A' ⟩) (P : UOb (𝒱 , A')) where
    private
      cl = CartesianLiftGENELT (cmpU {𝒱 , A'} P) (𝒱 , A) (valueHomD f)
        (ValuePullback U (cmpU {𝒱 , A'} P .snd) (valueHomD f))

    ValueCartesianLiftsUGenElt : CartesianLift UGenElt.Cᴰ (valueHomD f) P
    ValueCartesianLiftsUGenElt =
      CartesianLiftChangeOfObjects (GENELTReind D) cmpU (valueHomD f)
        (cl .fst .fst .snd , cl .fst .snd .snd) (cl .snd)

  ValueInitialsⱽUGenElt : ValueInitialsⱽ UGenElt.Cᴰ
  ValueInitialsⱽUGenElt X =
    InitialⱽChangeOfObjects (GENELTReind D) cmpU (𝒱 , X)
      (init .fst .fst .snd , init .fst .snd .snd) (init .snd)
    where init = InitialsⱽGENELT (ValueInitial U) (𝒱 , X)

  module _ {X : hSet ℓ} (a b : UOb (𝒱 , X)) where
    private
      bcp = BinCoProductⱽGENELT (cmpU {𝒱 , X} a) (cmpU {𝒱 , X} b)
        (ValueBinCoProduct U (a .fst) (b .fst))

    ValueBinCoProductsⱽUGenElt : BinCoProductⱽ UGenElt.Cᴰ a b
    ValueBinCoProductsⱽUGenElt =
      BinCoProductⱽChangeOfObjects (GENELTReind D) cmpU (𝒱 , X)
        (bcp .fst .fst .snd , bcp .fst .snd .snd) (bcp .snd)

  module _ {A A' : hSet ℓ} (f : ⟨ A ⟩ → ⟨ A' ⟩) (P : UOb (𝒱 , A)) where
    private
      ol = OpcartesianLiftGENELT (cmpU {𝒱 , A} P) (𝒱 , A') (valueHomD f)

    ValueOpcartesianLiftsUGenElt :
      CartesianLift (UGenElt.Cᴰ ^opᴰ) (valueHomD f) P
    ValueOpcartesianLiftsUGenElt =
      OpcartesianLiftChangeOfObjects (GENELTReind D) cmpU (valueHomD f)
        (ol .fst .fst .snd , ol .fst .snd .snd) (ol .snd)

  module _ {A : hSet ℓ} {B : C.ob} (f : ⟨ A ⟩ → ⟨ U ⟅ B ⟆ ⟩)
    (Bᴰ : UOb (𝒞 , B)) where
    private
      hetHom : D [ (𝒱 , A) , (𝒞 , B) ]
      hetHom = ı tt , f

      cl = CartesianLiftGENELT (cmpU {𝒞 , B} Bᴰ) (𝒱 , A) hetHom
        (ValuePullback U (cmpU {𝒞 , B} Bᴰ .snd) hetHom)

    UGenElt-Uⱽ : CartesianLift UGenElt.Cᴰ hetHom Bᴰ
    UGenElt-Uⱽ =
      CartesianLiftChangeOfObjects (GENELTReind D) cmpU hetHom
        (cl .fst .fst .snd , cl .fst .snd .snd) (cl .snd)

  ComputationTerminalsⱽUGenElt : ComputationTerminalsⱽ UGenElt.Cᴰ
  ComputationTerminalsⱽUGenElt B =
    TerminalⱽChangeOfObjects (GENELTReind D) cmpU (𝒞 , B)
      (B , C.id) (TerminalsⱽGENELT (𝒞 , B) .snd)

  module _ (F : LeftAdjoint U) (pbC : Pullbacks C) where
    ComputationBinProductsⱽUGenElt : ComputationBinProductsⱽ UGenElt.Cᴰ
    ComputationBinProductsⱽUGenElt {B} a b =
      BinProductⱽChangeOfObjects (GENELTReind D) cmpU (𝒞 , B)
        (bp .fst .fst .snd , bp .fst .snd .snd) (bp .snd)
      where
      bp = BinProductⱽGENELT (cmpU {𝒞 , B} a) (cmpU {𝒞 , B} b)
        (ComputationPullback U F (pbC (a .snd) (b .snd)))

    ComputationCartesianLiftsUGenElt : hasVerticalCartesianLiftsAt UGenElt.Cᴰ 𝒞
    ComputationCartesianLiftsUGenElt {B} {B'} ϕ Bᴰ =
      CartesianLiftChangeOfObjects (GENELTReind D) cmpU ϕ'
        (cl .fst .fst .snd , cl .fst .snd .snd) (cl .snd)
      where
      ϕ' : D [ (𝒞 , B) , (𝒞 , B') ]
      ϕ' = ı tt , ϕ

      cl = CartesianLiftGENELT (cmpU {𝒞 , B'} Bᴰ) (𝒞 , B) ϕ'
        (ComputationPullback U F (pbC (Bᴰ .snd) ϕ))

  module _ (F : LeftAdjoint U) {A : hSet ℓ} {B : C.ob}
    (f : ⟨ A ⟩ → ⟨ U ⟅ B ⟆ ⟩) (Aᴰ : UOb (𝒱 , A)) where
    private
      module FA = UniversalElementNotation (F (Aᴰ .fst))

      hetHom : D [ (𝒱 , A) , (𝒞 , B) ]
      hetHom = ı tt , f

    FLift : UOb (𝒞 , B)
    FLift = FA.vertex , FA.intro (λ z → f (Aᴰ .snd z))

    private
      ol = OpcartesianLiftGENELT (cmpU {𝒱 , A} Aᴰ) (𝒞 , B) hetHom

      η : Categoryᴰ.Hom[_][_,_] (GENELT D) (D.id {x = 𝒞 , B})
        (ol .fst) (cmpU {𝒞 , B} FLift)
      η .fst = ı tt , FA.element
      η .snd = ΣPathP (refl , FA.β
        ∙ sym (λ i z → U .Functor.F-id i (f (Aᴰ .snd z))))

      ext : ∀ {Γ} {c : UOb Γ} {g : D [ (𝒞 , B) , Γ ]}
        → Categoryᴰ.Hom[_][_,_] (GENELT D) g (ol .fst) (cmpU c)
        → UGenElt.Hom[ g ][ FLift , c ]
      ext {𝒞 , C'} {c} {g = _ , ψ} h .fst = ı tt , FA.intro (h .fst .snd)
      ext {𝒞 , C'} {c} {g = _ , ψ} h .snd = ΣPathP (refl ,
        FA.extensionality (funExt λ z →
          funExt⁻ (U .Functor.F-seq (FA.intro (h .fst .snd)) (c .snd))
            (FA.element z)
          ∙ cong (U ⟪ c .snd ⟫) (λ i → FA.β {p = h .fst .snd} i z)
          ∙ (λ i → h .snd i .snd z)
          ∙ cong (U ⟪ ψ ⟫) (λ i → FA.β {p = λ z → f (Aᴰ .snd z)} (~ i) z)
          ∙ sym (funExt⁻ (U .Functor.F-seq (FA.intro (λ z → f (Aᴰ .snd z))) ψ)
            (FA.element z))))
      ext {𝒱 , _} {g = ı () , _}

      ext-sec : ∀ {Γ} {c : UOb Γ} {g : D [ (𝒞 , B) , Γ ]}
        (h : Categoryᴰ.Hom[_][_,_] (GENELT D) g (ol .fst) (cmpU c))
        → ChosenReindNotation._⋆ⱽᴰ_ (GENELTReind D) η (ext h)
          ≡ h
      ext-sec {𝒞 , C'} {c} {g = _ , ψ} h = GENELT≡ D refl (ΣPathP (refl ,
        λ i z → FA.β {p = h .fst .snd} i z))
      ext-sec {𝒱 , _} {g = ı () , _}

      ext-ret : ∀ {Γ} {c : UOb Γ} {g : D [ (𝒞 , B) , Γ ]}
        (h : UGenElt.Hom[ g ][ FLift , c ])
        → ext (ChosenReindNotation._⋆ⱽᴰ_ (GENELTReind D)
            η h) ≡ h
      ext-ret {𝒞 , C'} {c} {g = _ , ψ} h = GENELT≡ D refl (ΣPathP (refl ,
        FA.intro≡ refl))
      ext-ret {𝒱 , _} {g = ı () , _}

      reflected : CartesianLift (UGenElt.Cᴰ ^opᴰ) hetHom Aᴰ
      reflected =
        ReflectedOpcartesianLiftChangeOfObjects (GENELTReind D) cmpU
          hetHom ol FLift η ext ext-sec ext-ret

      σ : UGenElt.Hom[ hetHom ][ Aᴰ , FLift ]
      σ .fst = ı tt , FA.element
      σ .snd = ΣPathP (refl , FA.β)

      improved : CartesianLift (UGenElt.Cᴰ ^opᴰ) hetHom Aᴰ
      improved .fst = FLift
      improved .snd = improvePshIso (reflected .snd)
        ( (λ _ hᴰ → σ UGenElt.⋆ᴰ hᴰ)
        , funExt λ { ((𝒱 , W) , c , (ı () , _))
                   ; ((𝒞 , W) , c , k) → funExt λ hᴰ → GENELT≡ D refl refl })
        ( (λ (Γ , c , g) q → ext {Γ} {c} {g}
            (q .fst , q .snd ∙ sym (D.⋆Assoc (cmpU {𝒱 , A} Aᴰ .snd) hetHom g)))
        , funExt λ { ((𝒱 , W) , c , (ı () , _))
                   ; ((𝒞 , W) , c , k) → funExt λ gᴰ → GENELT≡ D refl refl })

    UGenElt-Fⱽ : CartesianLift (UGenElt.Cᴰ ^opᴰᴰ) hetHom Aᴰ
    UGenElt-Fⱽ = CartesianLift^opᴰ→^opᴰᴰ UGenElt.Cᴰ improved

module _ {ℓ : Level} {C : Category (ℓ-suc ℓ) ℓ} (U : Functor C (SET ℓ))
  (F : LeftAdjoint U) where
  UGenEltⱽ : MultCBPVCatⱽ (U→CBPV U) (ℓ-suc ℓ) ℓ
  UGenEltⱽ .fst = UGenElt U
  UGenEltⱽ .snd .fst f Bᴰ = UGenElt-Uⱽ U f Bᴰ
  UGenEltⱽ .snd .snd f Aᴰ = UGenElt-Fⱽ U F f Aᴰ

  UGenEltAddⱽ : Pullbacks C → MultAddCBPVCatⱽ (U→CBPV U) (ℓ-suc ℓ) ℓ
  UGenEltAddⱽ pbC .fst = UGenEltⱽ
  UGenEltAddⱽ pbC .snd .fst = ValueTerminalsⱽUGenElt U
  UGenEltAddⱽ pbC .snd .snd .fst = ValueBinProductsⱽUGenElt U
  UGenEltAddⱽ pbC .snd .snd .snd .fst = ValueCartesianLiftsUGenElt U
  UGenEltAddⱽ pbC .snd .snd .snd .snd .fst = ValueInitialsⱽUGenElt U
  UGenEltAddⱽ pbC .snd .snd .snd .snd .snd .fst = ValueBinCoProductsⱽUGenElt U
  UGenEltAddⱽ pbC .snd .snd .snd .snd .snd .snd .fst =
    ValueOpcartesianLiftsUGenElt U
  UGenEltAddⱽ pbC .snd .snd .snd .snd .snd .snd .snd .fst =
    ComputationTerminalsⱽUGenElt U
  UGenEltAddⱽ pbC .snd .snd .snd .snd .snd .snd .snd .snd .fst =
    ComputationBinProductsⱽUGenElt U F pbC
  UGenEltAddⱽ pbC .snd .snd .snd .snd .snd .snd .snd .snd .snd =
    ComputationCartesianLiftsUGenElt U F pbC
