{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Presheaves.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Data.Empty
open import Cubical.Data.Sigma
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Functors
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.CCC
open import Cubical.Categories.Presheaf.LocallyCartesianClosed
  using (∫ᴾ; πᴾ) public
open import Cubical.Categories.Presheaf.LocallyCartesianClosed
  using (Pullbacks𝓟; PullbackPsh)
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Instances.Terminal.Base
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions
  hiding (ΣPsh)
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Limits
open import Cubical.Categories.Displayed.Instances.Codomain.Fibration
open import Cubical.Categories.Displayed.Instances.Codomain.Colimits

private
  variable
    ℓC ℓC' : Level

open Functor
open NatTrans
open UniversalElement

module _ {C : Category ℓC ℓC'} (ℓ : Level) where
  private
    module C = Category C

  PSH : Category _ _
  PSH = PresheafCategory C ℓ

  ΣPsh : ∀ {P} → Presheafᴰ P (Unitᴰ C) ℓ → Categoryᴰ.ob[ Codomain PSH ] P
  ΣPsh Pᴰ = ∫ᴾ ℓ Pᴰ , πᴾ ℓ Pᴰ

  PSHCod : Categoryᴰ PSH _ _
  PSHCod = ChangeOfObjectsᴰ (Codomain PSH) ΣPsh

  PSHCodReind : ChosenReind PSHCod
  PSHCodReind = ChangeOfObjectsReind (Codomain PSH) ΣPsh (CodomainReind PSH)

  private
    module PSHCod = Categoryᴰ PSHCod

  module _ {X : Presheaf C ℓ} where
    private
      module X = PresheafNotation X

    FibPsh : Presheafᴰ X (Unitᴰ C) ℓ → (Γ : C.ob) → X.p[ Γ ] → Type ℓ
    FibPsh a Γ x = Σ[ w ∈ ⟨ ∫ᴾ ℓ a .F-ob Γ ⟩ ] (w .fst ≡ x)

    isSetFibPsh : (a : Presheafᴰ X (Unitᴰ C) ℓ) (Γ : C.ob) (x : X.p[ Γ ]) →
      isSet (FibPsh a Γ x)
    isSetFibPsh a Γ x =
      isSetΣ (∫ᴾ ℓ a .F-ob Γ .snd) λ w → isProp→isSet (X.isSetPsh (w .fst) x)

    FibᴰPsh : Presheafᴰ X (Unitᴰ C) ℓ → Presheafᴰ X (Unitᴰ C) ℓ
    FibᴰPsh a .F-ob (Γ , _ , x) = FibPsh a Γ x , isSetFibPsh a Γ x
    FibᴰPsh a .F-hom (ρ , _ , e) (w , p) =
      ∫ᴾ ℓ a .F-hom ρ w , cong (ρ X.⋆_) p ∙ e
    FibᴰPsh a .F-id = funExt λ u →
      ΣPathPProp (λ _ → X.isSetPsh _ _) (funExt⁻ (∫ᴾ ℓ a .F-id) (u .fst))
    FibᴰPsh a .F-seq f g = funExt λ u →
      ΣPathPProp (λ _ → X.isSetPsh _ _)
        (funExt⁻ (∫ᴾ ℓ a .F-seq (f .fst) (g .fst)) (u .fst))

    FibPathPPsh : ∀ {Γ} {x x' : X.p[ Γ ]} (r : x ≡ x') {a : Presheafᴰ X (Unitᴰ
      C) ℓ}
      {u : FibPsh a Γ x} {u' : FibPsh a Γ x'} → u .fst ≡ u' .fst
      → PathP (λ i → FibPsh a Γ (r i)) u u'
    FibPathPPsh r {u = u} {u'} p i .fst = p i
    FibPathPPsh r {u = u} {u'} p i .snd =
      isProp→PathP (λ i → X.isSetPsh (p i .fst) (r i)) (u .snd) (u' .snd) i

  PointwisePsh : {X Y : Presheaf C ℓ} (h : PSH [ X , Y ]) (P : Presheafᴰ X
    (Unitᴰ C) ℓ)
    (Q : Presheafᴰ Y (Unitᴰ C) ℓ) → Type _
  PointwisePsh h P Q =
    Σ[ g ∈ (∀ Γ (z : ⟨ ∫ᴾ ℓ P .F-ob Γ ⟩) → FibPsh Q Γ (h .N-ob Γ (z .fst))) ]
      N-hom-Type (∫ᴾ ℓ P) (∫ᴾ ℓ Q) (λ Γ z → g Γ z .fst)

  module _ {X Y : Presheaf C ℓ} {h : PSH [ X , Y ]} {P : Presheafᴰ X (Unitᴰ C)
    ℓ}
    {Q : Presheafᴰ Y (Unitᴰ C) ℓ} where
    ptPsh : PSHCod.Hom[ h ][ P , Q ] → PointwisePsh h P Q
    ptPsh φ .fst Γ z .fst = φ .fst .N-ob Γ z
    ptPsh φ .fst Γ z .snd i = φ .snd i .N-ob Γ z
    ptPsh φ .snd = φ .fst .N-hom

    mkPsh : PointwisePsh h P Q → PSHCod.Hom[ h ][ P , Q ]
    mkPsh g .fst .N-ob Γ z = g .fst Γ z .fst
    mkPsh g .fst .N-hom = g .snd
    mkPsh g .snd = makeNatTransPath λ i Γ z → g .fst Γ z .snd i

  _ : {X Y Z : Presheaf C ℓ} {f : PSH [ X , Y ]} {g : PSH [ Y , Z ]}
    {P : Presheafᴰ X (Unitᴰ C) ℓ} {Q : Presheafᴰ Y (Unitᴰ C) ℓ} {R : Presheafᴰ Z
      (Unitᴰ C) ℓ}
    (φ : PSHCod.Hom[ f ][ P , Q ]) (ψ : PSHCod.Hom[ g ][ Q , R ])
    (Γ : C.ob) (z : ⟨ ∫ᴾ ℓ P .F-ob Γ ⟩)
    → ptPsh (φ PSHCod.⋆ᴰ ψ) .fst Γ z .fst ≡ ψ .fst .N-ob Γ (φ .fst .N-ob Γ z)
  _ = λ φ ψ Γ z → refl

  _ : {X Y : Presheaf C ℓ} {f g : PSH [ X , Y ]} {P : Presheafᴰ X (Unitᴰ C) ℓ}
    {Q : Presheafᴰ Y (Unitᴰ C) ℓ} (e : f ≡ g) (φ : PSHCod.Hom[ f ][ P , Q ])
    → ChosenReind.reind⟨_⟩ PSHCodReind e φ .fst ≡ φ .fst
  _ = λ e φ → refl

  module _ {X Y : Presheaf C ℓ} {f : PSH [ X , Y ]} {P : Presheafᴰ X (Unitᴰ C)
    ℓ}
    {Q : Presheafᴰ Y (Unitᴰ C) ℓ} (φ : PSHCod.Hom[ f ][ P , Q ])
    (N : ∀ Γ → ⟨ ∫ᴾ ℓ P .F-ob Γ ⟩ → ⟨ ∫ᴾ ℓ Q .F-ob Γ ⟩)
    (p : φ .fst .N-ob ≡ N) where
    improvePsh : PSHCod.Hom[ f ][ P , Q ]
    improvePsh .fst .N-ob = N
    improvePsh .fst .N-hom =
      subst (N-hom-Type (∫ᴾ ℓ P) (∫ᴾ ℓ Q)) p (φ .fst .N-hom)
    improvePsh .snd = makeNatTransPath
      (cong (λ M Γ z → M Γ z .fst) (sym p) ∙ cong N-ob (φ .snd))

    improveᴾ≡ : φ ≡ improvePsh
    improveᴾ≡ = Codomain≡ PSH refl (makeNatTransPath p)

instance
  PSHCodReindInst : ∀ {ℓC ℓC' ℓ} {C : Category ℓC ℓC'}
    → ChosenReind (PSHCod {C = C} ℓ)
  PSHCodReindInst = PSHCodReind _


module _ {C : Category ℓC ℓC'} {ℓ : Level} where
  private
    module C = Category C
    module PSH = Category (PSH {C = C} ℓ)
    module PSHCod = Categoryᴰ (PSHCod {C = C} ℓ)
    module F = Fibers (PSHCod {C = C} ℓ)

  pshIso : {P Q : Presheaf C ℓ}
    (f : ∀ Γ → ⟨ P .F-ob Γ ⟩ → ⟨ Q .F-ob Γ ⟩)
    (g : ∀ Γ → ⟨ Q .F-ob Γ ⟩ → ⟨ P .F-ob Γ ⟩)
    → N-hom-Type P Q f
    → (∀ Γ q → f Γ (g Γ q) ≡ q) → (∀ Γ p → g Γ (f Γ p) ≡ p)
    → CatIso (PSH {C = C} ℓ) P Q
  pshIso f g nat sec ret = NatIso→FUNCTORIso _ _ record
    { trans = natTrans f nat
    ; nIso = λ Γ → isiso (g Γ) (funExt (sec Γ)) (funExt (ret Γ)) }

  reind-fstPsh : ∀ {X Y : Presheaf C ℓ} {f g : PSH {C = C} ℓ [ X , Y ]}
    {P : Presheafᴰ X (Unitᴰ C) ℓ} {Q : Presheafᴰ Y (Unitᴰ C) ℓ} (e : f ≡ g)
    (φ : PSHCod.Hom[ f ][ P , Q ])
    → F.reind {aᴰ = P} {bᴰ = Q} e φ .fst .N-ob ≡ φ .fst .N-ob
  reind-fstPsh {P = P} {Q} e φ =
    cong (λ z → z .snd .fst .N-ob) (sym (F.reind-filler {aᴰ = P} {bᴰ = Q} e))

  module _ {X : Presheaf C ℓ} where
    𝟙ᴾ : Presheafᴰ X (Unitᴰ C) ℓ
    𝟙ᴾ .F-ob _ = Unit* , isSetUnit*
    𝟙ᴾ .F-hom _ _ = tt*
    𝟙ᴾ .F-id = refl
    𝟙ᴾ .F-seq _ _ = refl

    𝟘Psh : Presheafᴰ X (Unitᴰ C) ℓ
    𝟘Psh .F-ob _ = ⊥* , isProp→isSet isProp⊥*
    𝟘Psh .F-hom _ ()
    𝟘Psh .F-id = funExt λ ()
    𝟘Psh .F-seq _ _ = funExt λ ()

    infixr 6 _×ᴾ_ _+Psh_

    _×ᴾ_ : Presheafᴰ X (Unitᴰ C) ℓ → Presheafᴰ X (Unitᴰ C) ℓ → Presheafᴰ X
      (Unitᴰ C) ℓ
    (a ×ᴾ b) .F-ob (Γ , _ , x) = (FibPsh ℓ a Γ x × FibPsh ℓ b Γ x)
      , isSet× (isSetFibPsh ℓ a Γ x) (isSetFibPsh ℓ b Γ x)
    (a ×ᴾ b) .F-hom f (u , v) = FibᴰPsh ℓ a .F-hom f u , FibᴰPsh ℓ b .F-hom f v
    (a ×ᴾ b) .F-id = funExt λ uv →
      ≡-× (funExt⁻ (FibᴰPsh ℓ a .F-id) (uv .fst))
        (funExt⁻ (FibᴰPsh ℓ b .F-id) (uv .snd))
    (a ×ᴾ b) .F-seq f g = funExt λ uv →
      ≡-× (funExt⁻ (FibᴰPsh ℓ a .F-seq f g) (uv .fst))
        (funExt⁻ (FibᴰPsh ℓ b .F-seq f g) (uv .snd))

    _+Psh_ : Presheafᴰ X (Unitᴰ C) ℓ → Presheafᴰ X (Unitᴰ C) ℓ → Presheafᴰ X
      (Unitᴰ C) ℓ
    (a +Psh b) .F-ob Γx = (⟨ a .F-ob Γx ⟩ ⊎ ⟨ b .F-ob Γx ⟩)
      , isSet⊎ (a .F-ob Γx .snd) (b .F-ob Γx .snd)
    (a +Psh b) .F-hom f = Sum.map (a .F-hom f) (b .F-hom f)
    (a +Psh b) .F-id = funExt (Sum.elim
      (λ p → cong inl (funExt⁻ (a .F-id) p))
      (λ p → cong inr (funExt⁻ (b .F-id) p)))
    (a +Psh b) .F-seq f g = funExt (Sum.elim
      (λ p → cong inl (funExt⁻ (a .F-seq f g) p))
      (λ p → cong inr (funExt⁻ (b .F-seq f g) p)))

  module _ {X Y : Presheaf C ℓ} (f : PSH {C = C} ℓ [ Y , X ]) where
    private
      module X = PresheafNotation X

    Pull : Presheafᴰ X (Unitᴰ C) ℓ → Presheafᴰ Y (Unitᴰ C) ℓ
    Pull Q .F-ob (Γ , _ , y) = FibPsh ℓ Q Γ (f .N-ob Γ y) , isSetFibPsh ℓ Q Γ _
    Pull Q .F-hom {x = Γ , _ , y} {y = Δ , _ , _} (ρ , _ , e) (w , p) =
      ∫ᴾ ℓ Q .F-hom ρ w
      , cong (ρ X.⋆_) p ∙ sym (funExt⁻ (f .N-hom ρ) y) ∙ cong (f .N-ob Δ) e
    Pull Q .F-id = funExt λ u →
      ΣPathPProp (λ _ → X.isSetPsh _ _) (funExt⁻ (∫ᴾ ℓ Q .F-id) (u .fst))
    Pull Q .F-seq g g' = funExt λ u →
      ΣPathPProp (λ _ → X.isSetPsh _ _)
        (funExt⁻ (∫ᴾ ℓ Q .F-seq (g .fst) (g' .fst)) (u .fst))

  module _ {X Y : Presheaf C ℓ} (f : PSH {C = C} ℓ [ X , Y ]) where
    private
      module Y = PresheafNotation Y

    Push : Presheafᴰ X (Unitᴰ C) ℓ → Presheafᴰ Y (Unitᴰ C) ℓ
    Push P .F-ob (Γ , _ , y) =
      (Σ[ z ∈ ⟨ ∫ᴾ ℓ P .F-ob Γ ⟩ ] (f .N-ob Γ (z .fst) ≡ y))
      , isSetΣ (∫ᴾ ℓ P .F-ob Γ .snd) λ _ → isProp→isSet (Y.isSetPsh _ _)
    Push P .F-hom (ρ , _ , e) (z , p) =
      ∫ᴾ ℓ P .F-hom ρ z
      , funExt⁻ (f .N-hom ρ) (z .fst) ∙ cong (ρ Y.⋆_) p ∙ e
    Push P .F-id = funExt λ u →
      ΣPathPProp (λ _ → Y.isSetPsh _ _) (funExt⁻ (∫ᴾ ℓ P .F-id) (u .fst))
    Push P .F-seq g g' = funExt λ u →
      ΣPathPProp (λ _ → Y.isSetPsh _ _)
        (funExt⁻ (∫ᴾ ℓ P .F-seq (g .fst) (g' .fst)) (u .fst))


  private
    pb = Pullbacks𝓟 C ℓ

  TerminalsⱽPSHCod : Terminalsⱽ (PSHCod ℓ)
  TerminalsⱽPSHCod X =
    TerminalⱽChangeOfObjects (Codomain (PSH ℓ)) (ΣPsh ℓ)
      (TerminalsⱽCodomain X) 𝟙ᴾ
      (CatIsoⱽCodomain (PSH ℓ)
        (pshIso {P = ∫ᴾ ℓ 𝟙ᴾ} {Q = X} (λ _ z → z .fst) (λ _ x → x , tt*)
          (λ _ → refl)
          (λ _ _ → refl) (λ _ _ → refl))
        (makeNatTransPath refl))

  module _ {X : Presheaf C ℓ} (a b : Presheafᴰ X (Unitᴰ C) ℓ) where
    private
      module X = PresheafNotation X

    BinProductⱽPSHCod : BinProductⱽ (PSHCod ℓ) a b
    BinProductⱽPSHCod =
      BinProductⱽChangeOfObjects (Codomain (PSH ℓ)) (ΣPsh ℓ)
        (BinProductsⱽCodomain pb (ΣPsh ℓ a) (ΣPsh ℓ b)) (a ×ᴾ b)
        (CatIsoⱽCodomain (PSH ℓ)
          (pshIso {P = ∫ᴾ ℓ (a ×ᴾ b)}
            (λ _ z → (z .snd .fst .fst , z .snd .snd .fst)
              , z .snd .fst .snd ∙ sym (z .snd .snd .snd))
            (λ _ w → w .fst .fst .fst
              , (w .fst .fst , refl) , (w .fst .snd , sym (w .snd)))
            (λ _ → funExt λ _ → ΣPathPProp (λ _ → X.isSetPsh _ _) refl)
            (λ _ _ → ΣPathPProp (λ _ → X.isSetPsh _ _) refl)
            (λ _ z → ΣPathP
              ( z .snd .fst .snd
              , ΣPathP
                ( ΣPathPProp (λ _ → X.isSetPsh _ _) refl
                , ΣPathPProp (λ _ → X.isSetPsh _ _) refl))))
          (makeNatTransPath (funExt λ _ → funExt λ z → z .snd .fst .snd)))

  BinProductsⱽPSHCod : BinProductsⱽ (PSHCod ℓ)
  BinProductsⱽPSHCod = BinProductⱽPSHCod

  PullIsoPSH : ∀ {X Y : Presheaf C ℓ} (f : PSH {C = C} ℓ [ Y , X ])
    (Q : Presheafᴰ X (Unitᴰ C) ℓ)
    → CatIsoⱽ (Codomain (PSH ℓ)) (ΣPsh ℓ (Pull f Q))
        (isFibrationCodomain pb (ΣPsh ℓ Q) Y f .fst)
  PullIsoPSH {X} f Q = CatIsoⱽCodomain (PSH ℓ)
    (pshIso {P = ∫ᴾ ℓ (Pull f Q)}
      (λ _ z → (z .snd .fst , z .fst) , z .snd .snd)
      (λ _ w → w .fst .snd , w .fst .fst , w .snd)
      (λ _ → funExt λ _ →
        ΣPathPProp (λ _ → PresheafNotation.isSetPsh X _ _) refl)
      (λ _ _ → refl) (λ _ _ → refl))
    (makeNatTransPath refl)

  isFibrationPSHCod : isFibration (PSHCod {C = C} ℓ)
  isFibrationPSHCod Q Y f =
    CartesianLiftChangeOfObjects (Codomain (PSH ℓ)) (ΣPsh ℓ) f
      (isFibrationCodomain pb (ΣPsh ℓ Q) Y f) (Pull f Q) (PullIsoPSH f Q)

  isOpfibrationPSHCod : isFibration (PSHCod {C = C} ℓ ^opᴰ)
  isOpfibrationPSHCod P Y f =
    OpcartesianLiftChangeOfObjects (Codomain (PSH ℓ)) (ΣPsh ℓ) f
      (isOpfibrationCodomain (ΣPsh ℓ P) Y f) (Push f P)
      (CatIsoⱽCodomain^op (PSH ℓ)
        (pshIso {P = ∫ᴾ ℓ (Push f P)} {Q = ∫ᴾ ℓ P}
          (λ _ w → w .snd .fst)
          (λ Γ z → f .N-ob Γ (z .fst) , z , refl)
          (λ _ → refl)
          (λ _ _ → refl)
          (λ _ w i → w .snd .snd i , w .snd .fst , λ j → w .snd .snd (i ∧ j)))
        (makeNatTransPath (funExt λ _ → funExt λ w → w .snd .snd)))

  InitialsⱽPSHCod : Initialsⱽ (PSHCod {C = C} ℓ)
  InitialsⱽPSHCod X =
    InitialⱽChangeOfObjects (Codomain (PSH ℓ)) (ΣPsh ℓ)
      (InitialsⱽCodomain (⊥𝓟 C ℓ) X) 𝟘Psh
      (CatIsoⱽCodomain^op (PSH ℓ)
        (pshIso {P = ∫ᴾ ℓ 𝟘Psh} (λ _ z → z .snd) (λ _ ())
          (λ _ → funExt λ { (_ , ()) })
          (λ _ ()) (λ _ ()))
        (makeNatTransPath (funExt λ _ → funExt λ { (_ , ()) })))

  module _ {X : Presheaf C ℓ} (a b : Presheafᴰ X (Unitᴰ C) ℓ) where
    private
      module X = PresheafNotation X
      +→⊎ : ∀ Γ → ⟨ ∫ᴾ ℓ (a +Psh b) .F-ob Γ ⟩
        → ⟨ ∫ᴾ ℓ a .F-ob Γ ⟩ ⊎ ⟨ ∫ᴾ ℓ b .F-ob Γ ⟩
      +→⊎ _ (x , inl p) = inl (x , p)
      +→⊎ _ (x , inr q) = inr (x , q)

      ⊎→+ : ∀ Γ → ⟨ ∫ᴾ ℓ a .F-ob Γ ⟩ ⊎ ⟨ ∫ᴾ ℓ b .F-ob Γ ⟩
        → ⟨ ∫ᴾ ℓ (a +Psh b) .F-ob Γ ⟩
      ⊎→+ _ (inl z) = z .fst , inl (z .snd)
      ⊎→+ _ (inr z) = z .fst , inr (z .snd)

      +-nat : N-hom-Type (∫ᴾ ℓ (a +Psh b))
        (+𝓟 C ℓ (∫ᴾ ℓ a , ∫ᴾ ℓ b) .vertex) +→⊎
      +-nat ρ = funExt λ { (x , inl p) → refl ; (x , inr q) → refl }

      +-tri : ∀ Γ z → Sum.rec fst fst (+→⊎ Γ z) ≡ z .fst
      +-tri _ (x , inl p) = refl
      +-tri _ (x , inr q) = refl

    BinCoProductⱽPSHCod : BinCoProductⱽ (PSHCod ℓ) a b
    BinCoProductⱽPSHCod =
      BinCoProductⱽChangeOfObjects (Codomain (PSH ℓ)) (ΣPsh ℓ)
        (BinCoProductsⱽCodomain (+𝓟 C ℓ) (ΣPsh ℓ a) (ΣPsh ℓ b)) (a +Psh b)
        (CatIsoⱽCodomain^op (PSH ℓ)
          (pshIso +→⊎ ⊎→+ +-nat
            (λ _ → Sum.elim (λ _ → refl) (λ _ → refl))
            (λ _ → λ { (x , inl p) → refl ; (x , inr q) → refl }))
          (makeNatTransPath (funExt λ Γ → funExt (+-tri Γ))))

  BinCoProductsⱽPSHCod : BinCoProductsⱽ (PSHCod {C = C} ℓ)
  BinCoProductsⱽPSHCod = BinCoProductⱽPSHCod

  _ : ∀ {X W : Presheaf C ℓ} {a b : Presheafᴰ X (Unitᴰ C) ℓ}
    {k : PSH {C = C} ℓ [ W , X ]} {c : Presheafᴰ W (Unitᴰ C) ℓ}
    (hᴰ : PSHCod.Hom[ k ][ c , a ×ᴾ b ]) Γ z
    → BinProductsⱽPSHCod a b .snd .PshIso.trans .PshHom.N-ob (W , c , k) hᴰ
      .fst .fst .N-ob Γ z
      ≡ hᴰ .fst .N-ob Γ z .snd .fst .fst
  _ = λ hᴰ Γ z → refl

  _ : ∀ {X Y W : Presheaf C ℓ} {Q : Presheafᴰ X (Unitᴰ C) ℓ}
    {f : PSH {C = C} ℓ [ Y , X ]} {g : PSH {C = C} ℓ [ W , Y ]}
    {c : Presheafᴰ W (Unitᴰ C) ℓ}
    (hᴰ : PSHCod.Hom[ g ][ c , Pull f Q ]) Γ z
    → isFibrationPSHCod Q Y f .snd .PshIso.trans .PshHom.N-ob (W , c , g) hᴰ
      .fst .N-ob Γ z
      ≡ hᴰ .fst .N-ob Γ z .snd .fst
  _ = λ hᴰ Γ z → refl

  _ : ∀ {X Y W : Presheaf C ℓ} {P : Presheafᴰ X (Unitᴰ C) ℓ}
    {f : PSH {C = C} ℓ [ X , Y ]} {g : PSH {C = C} ℓ [ Y , W ]}
    {c : Presheafᴰ W (Unitᴰ C) ℓ}
    (hᴰ : PSHCod.Hom[ g ][ Push f P , c ]) Γ z
    → isOpfibrationPSHCod P Y f .snd .PshIso.trans .PshHom.N-ob (W , c , g) hᴰ
      .fst .N-ob Γ z
      ≡ hᴰ .fst .N-ob Γ (f .N-ob Γ (z .fst) , z , refl)
  _ = λ hᴰ Γ z → refl

module _ {C : Category ℓC ℓC'} {ℓ : Level} where
  PSHCodCCⱽ : CartesianCategoryⱽ (PSH {C = C} ℓ) _ _
  PSHCodCCⱽ = cartesiancategoryⱽ (PSHCod ℓ) TerminalsⱽPSHCod BinProductsⱽPSHCod
    isFibrationPSHCod
