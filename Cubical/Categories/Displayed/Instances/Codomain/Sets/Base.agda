{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Sets.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Empty
open import Cubical.Data.Sigma
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets hiding (PullbacksSET)
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Constructions.BinProduct.Base
  using (_×Psh_)
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.Sets.Base
  hiding (_[-][-,_])
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.Exponential
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Limits
open import Cubical.Categories.Displayed.Instances.Codomain.Fibration
open import Cubical.Categories.Displayed.Instances.Codomain.Colimits

module _ (ℓ : Level) where
  private
    module SETᴰ = Categoryᴰ (SETᴰ ℓ ℓ)

    El : {X : hSet ℓ} → SETᴰ.ob[ X ] → ⟨ X ⟩ → Type ℓ
    El P x = ⟨ P x ⟩

  ∫El : {X : hSet ℓ} → SETᴰ.ob[ X ] → hSet ℓ
  ∫El {X} P = (Σ ⟨ X ⟩ (El P)) , isSetΣ (X .snd) λ x → P x .snd
  open Functorᴰ

  Σcmp : Functorⱽ (SETᴰ ℓ ℓ) (Codomain (SET ℓ))
  Σcmp .F-obᴰ P = ∫El P , fst
  Σcmp .F-homᴰ {f = h} φ .fst z = h (z .fst) , φ (z .fst) (z .snd)
  Σcmp .F-homᴰ φ .snd = refl
  Σcmp .F-idᴰ = Codomain≡ (SET ℓ) refl refl
  Σcmp .F-seqᴰ φ ψ = Codomain≡ (SET ℓ) refl refl

  SETCod : Categoryᴰ (SET ℓ) (ℓ-suc ℓ) ℓ
  SETCod = ChangeOfObjectsᴰ (Codomain (SET ℓ)) (Σcmp .F-obᴰ)

  SETCodReind : ChosenReind SETCod
  SETCodReind =
    ChangeOfObjectsReind (Codomain (SET ℓ)) (Σcmp .F-obᴰ) (CodomainReind _)

  private
    module SETCod = Categoryᴰ SETCod

  Fib : {Y : hSet ℓ} → SETᴰ.ob[ Y ] → ⟨ Y ⟩ → Type ℓ
  Fib {Y} Q y = Σ[ w ∈ Σ ⟨ Y ⟩ (El Q) ] (w .fst ≡ y)

  isSetFib : {Y : hSet ℓ} (Q : SETᴰ.ob[ Y ]) (y : ⟨ Y ⟩) → isSet (Fib Q y)
  isSetFib {Y} Q y =
    isSetΣ (∫El Q .snd) λ w → isProp→isSet (Y .snd (w .fst) y)

  Fibᴰ : {Y : hSet ℓ} → SETᴰ.ob[ Y ] → SETᴰ.ob[ Y ]
  Fibᴰ Q y = Fib Q y , isSetFib Q y

  Pointwise : {X Y : hSet ℓ} (h : ⟨ X ⟩ → ⟨ Y ⟩) (P : SETᴰ.ob[ X ])
    (Q : SETᴰ.ob[ Y ]) → Type ℓ
  Pointwise {X} {Y} h P Q = (z : Σ ⟨ X ⟩ (El P)) → Fib Q (h (z .fst))

  module _ {X Y : hSet ℓ} {h : ⟨ X ⟩ → ⟨ Y ⟩} {P : SETᴰ.ob[ X ]}
    {Q : SETᴰ.ob[ Y ]} where
    pt : SETCod.Hom[ h ][ P , Q ] → Pointwise h P Q
    pt φ z .fst = φ .fst z
    pt φ z .snd i = φ .snd i z

    mk : Pointwise h P Q → SETCod.Hom[ h ][ P , Q ]
    mk g .fst z = g z .fst
    mk g .snd i z = g z .snd i

  module _ {X : hSet ℓ} where
    FibPathP : {x x' : ⟨ X ⟩} (r : x ≡ x') {a : SETᴰ.ob[ X ]}
      {u : Fib a x} {u' : Fib a x'} → u .fst ≡ u' .fst
      → PathP (λ i → Fib a (r i)) u u'
    FibPathP r {u = u} {u'} p i .fst = p i
    FibPathP r {u = u} {u'} p i .snd =
      isProp→PathP (λ i → X .snd (p i .fst) (r i)) (u .snd) (u' .snd) i

  _ : {X Y Z : hSet ℓ} {f : ⟨ X ⟩ → ⟨ Y ⟩} {g : ⟨ Y ⟩ → ⟨ Z ⟩}
    {P : SETᴰ.ob[ X ]} {Q : SETᴰ.ob[ Y ]} {R : SETᴰ.ob[ Z ]}
    (φ : SETCod.Hom[ f ][ P , Q ]) (ψ : SETCod.Hom[ g ][ Q , R ]) (z : _)
    → (φ SETCod.⋆ᴰ ψ) .fst z ≡ ψ .fst (φ .fst z)
  _ = λ φ ψ z → refl

  _ : {X Y : hSet ℓ} {f g : ⟨ X ⟩ → ⟨ Y ⟩} {P : SETᴰ.ob[ X ]}
    {Q : SETᴰ.ob[ Y ]} (e : f ≡ g) (φ : SETCod.Hom[ f ][ P , Q ])
    → ChosenReind.reind⟨_⟩ SETCodReind e φ .fst ≡ φ .fst
  _ = λ e φ → refl

instance
  SETCodReindInst : ∀ {ℓ} → ChosenReind (SETCod ℓ)
  SETCodReindInst = SETCodReind _

module _ {ℓ : Level} where
  private
    module SETᴰ = Categoryᴰ (SETᴰ ℓ ℓ)
    module SETCod = Categoryᴰ (SETCod ℓ)
    module F = Fibers (SETCod ℓ)
    module F^op = Fibers (SETCod ℓ ^opᴰ)

  reind-fst : ∀ {X Y : hSet ℓ} {f g : ⟨ X ⟩ → ⟨ Y ⟩}
    {P : SETᴰ.ob[ X ]} {Q : SETᴰ.ob[ Y ]} (e : f ≡ g)
    (φ : SETCod.Hom[ f ][ P , Q ])
    → F.reind {aᴰ = P} {bᴰ = Q} e φ .fst ≡ φ .fst
  reind-fst {P = P} {Q} e φ =
    cong (λ z → z .snd .fst) (sym (F.reind-filler {aᴰ = P} {bᴰ = Q} e))

  reind^op-fst : ∀ {X Y : hSet ℓ} {f g : ⟨ X ⟩ → ⟨ Y ⟩}
    {P : SETᴰ.ob[ Y ]} {Q : SETᴰ.ob[ X ]} (e : f ≡ g)
    (φ : SETCod.Hom[ f ][ Q , P ])
    → F^op.reind {aᴰ = P} {bᴰ = Q} e φ .fst ≡ φ .fst
  reind^op-fst {P = P} {Q} e φ =
    cong (λ z → z .snd .fst) (sym (F^op.reind-filler {aᴰ = P} {bᴰ = Q} e))

  module _ {X : hSet ℓ} where
    𝟙Cod : SETᴰ.ob[ X ]
    𝟙Cod x = Unit* , isSetUnit*

    𝟘Cod : SETᴰ.ob[ X ]
    𝟘Cod x = ⊥* , isProp→isSet isProp⊥*

    infixr 6 _×Cod_ _+Cod_

    _×Cod_ : SETᴰ.ob[ X ] → SETᴰ.ob[ X ] → SETᴰ.ob[ X ]
    (a ×Cod b) x = (Fib ℓ a x × Fib ℓ b x)
      , isSet× (isSetFib ℓ a x) (isSetFib ℓ b x)

    _+Cod_ : SETᴰ.ob[ X ] → SETᴰ.ob[ X ] → SETᴰ.ob[ X ]
    (a +Cod b) x = (⟨ a x ⟩ ⊎ ⟨ b x ⟩) , isSet⊎ (a x .snd) (b x .snd)

  module _ {X Y : hSet ℓ} (f : ⟨ X ⟩ → ⟨ Y ⟩) where
    Pull : SETᴰ.ob[ Y ] → SETᴰ.ob[ X ]
    Pull Q x = Fibᴰ ℓ Q (f x)

    Push : SETᴰ.ob[ X ] → SETᴰ.ob[ Y ]
    Push P y =
      (Σ[ z ∈ ⟨ ∫El ℓ P ⟩ ] (f (z .fst) ≡ y))
      , isSetΣ (∫El ℓ P .snd) λ z → isProp→isSet (Y .snd _ _)

  module _ {X W : hSet ℓ} {k : ⟨ W ⟩ → ⟨ X ⟩} {c : SETᴰ.ob[ W ]} where
    !Cod : SETCod.Hom[ k ][ c , 𝟙Cod {X} ]
    !Cod = mk ℓ λ z → (k (z .fst) , tt*) , refl

    !Cod-η : (hᴰ : SETCod.Hom[ k ][ c , 𝟙Cod {X} ]) → !Cod ≡ hᴰ
    !Cod-η hᴰ = Codomain≡ (SET ℓ) refl λ i z → hᴰ .snd (~ i) z , tt*


  open UniversalElement

  private
    F = Σcmp ℓ .Functorᴰ.F-obᴰ

  𝟙CodIso : ∀ {X : hSet ℓ} → Iso ⟨ ∫El ℓ (𝟙Cod {X}) ⟩ ⟨ X ⟩
  𝟙CodIso = iso fst (λ x → x , tt*) (λ _ → refl) (λ _ → refl)

  TerminalsⱽSETCod : Terminalsⱽ (SETCod ℓ)
  TerminalsⱽSETCod X =
    TerminalⱽChangeOfObjects (Codomain (SET ℓ)) F (TerminalsⱽCodomain X) 𝟙Cod
      (CatIsoⱽCodomain (SET ℓ) (Iso→CatIso {A = ∫El ℓ 𝟙Cod} {B = X} 𝟙CodIso)
        refl)

  module _ {X : hSet ℓ} (a b : SETᴰ.ob[ X ]) where
    ×CodIso : Iso ⟨ ∫El ℓ (a ×Cod b) ⟩
      (Σ[ (x , y) ∈ ⟨ ∫El ℓ a ⟩ × ⟨ ∫El ℓ b ⟩ ] x .fst ≡ y .fst)
    ×CodIso .Iso.fun z = (z .snd .fst .fst , z .snd .snd .fst)
      , z .snd .fst .snd ∙ sym (z .snd .snd .snd)
    ×CodIso .Iso.inv w =
      w .fst .fst .fst , (w .fst .fst , refl) , (w .fst .snd , sym (w .snd))
    ×CodIso .Iso.sec w = ΣPathP (refl , X .snd _ _ _ _)
    ×CodIso .Iso.ret z = ΣPathP
      ( z .snd .fst .snd
      , ΣPathP
        ( ΣPathPProp (λ _ → X .snd _ _) refl
        , ΣPathPProp (λ _ → X .snd _ _) refl))

    BinProductsⱽSETCod' : BinProductⱽ (SETCod ℓ) a b
    BinProductsⱽSETCod' =
      BinProductⱽChangeOfObjects (Codomain (SET ℓ)) F
        (BinProductsⱽCodomain PullbacksSET (F a) (F b)) (a ×Cod b)
        (CatIsoⱽCodomain (SET ℓ)
          (Iso→CatIso {A = ∫El ℓ (a ×Cod b)}
            {B = PullbacksSET {l = ∫El ℓ a} {m = X} {r = ∫El ℓ b} fst fst
              .vertex .fst}
            (×CodIso))
          (funExt λ z → z .snd .fst .snd))

  BinProductsⱽSETCod : BinProductsⱽ (SETCod ℓ)
  BinProductsⱽSETCod = BinProductsⱽSETCod'

  PullCodIso : ∀ {X Y : hSet ℓ} (f : ⟨ Y ⟩ → ⟨ X ⟩) (Q : SETᴰ.ob[ X ])
    → Iso ⟨ ∫El ℓ (Pull f Q) ⟩
        (Σ[ (w , y) ∈ ⟨ ∫El ℓ Q ⟩ × ⟨ Y ⟩ ] w .fst ≡ f y)
  PullCodIso f Q = iso (λ z → (z .snd .fst , z .fst) , z .snd .snd)
    (λ w → w .fst .snd , w .fst .fst , w .snd) (λ _ → refl) (λ _ → refl)

  PullIso : ∀ {X Y : hSet ℓ} (f : ⟨ Y ⟩ → ⟨ X ⟩) (Q : SETᴰ.ob[ X ])
    → CatIsoⱽ (Codomain (SET ℓ)) (F (Pull f Q))
        (isFibrationCodomain PullbacksSET (F Q) Y f .fst)
  PullIso f Q = CatIsoⱽCodomain (SET ℓ)
    (Iso→CatIso {A = ∫El ℓ (Pull f Q)}
      {B = isFibrationCodomain PullbacksSET (F Q) _ f .fst .fst}
      (PullCodIso f Q))
    refl

  isFibrationSETCod : isFibration (SETCod ℓ)
  isFibrationSETCod Q Y f =
    CartesianLiftChangeOfObjects (Codomain (SET ℓ)) F f
      (isFibrationCodomain PullbacksSET (F Q) Y f) (Pull f Q) (PullIso f Q)

  PushCodIso : ∀ {X Y : hSet ℓ} (f : ⟨ X ⟩ → ⟨ Y ⟩) (P : SETᴰ.ob[ X ])
    → Iso ⟨ ∫El ℓ (Push f P) ⟩ ⟨ ∫El ℓ P ⟩
  PushCodIso f P = iso (λ w → w .snd .fst) (λ z → f (z .fst) , z , refl)
    (λ _ → refl)
    (λ w i → w .snd .snd i , w .snd .fst , λ j → w .snd .snd (i ∧ j))

  isOpfibrationSETCod : isFibration (SETCod ℓ ^opᴰ)
  isOpfibrationSETCod {X} P Y f =
    OpcartesianLiftChangeOfObjects (Codomain (SET ℓ)) F f
      (isOpfibrationCodomain (F P) Y f) (Push f P)
      (CatIsoⱽCodomain^op (SET ℓ)
        (Iso→CatIso {A = ∫El ℓ (Push f P)} {B = ∫El ℓ P} (PushCodIso f P))
        (funExt λ w → w .snd .snd))

  𝟘CodIso : ∀ {X : hSet ℓ} → Iso ⟨ ∫El ℓ (𝟘Cod {X}) ⟩ (⊥* {ℓ})
  𝟘CodIso = iso (λ z → z .snd) (λ ()) (λ ()) (λ { (_ , ()) })

  InitialsⱽSETCod : Initialsⱽ (SETCod ℓ)
  InitialsⱽSETCod X =
    InitialⱽChangeOfObjects (Codomain (SET ℓ)) F
      (InitialsⱽCodomain InitialSET X) 𝟘Cod
      (CatIsoⱽCodomain^op (SET ℓ)
        (Iso→CatIso {A = ∫El ℓ 𝟘Cod} {B = InitialSET .vertex} 𝟘CodIso)
        (funExt λ { (_ , ()) }))

  module _ {X : hSet ℓ} (a b : SETᴰ.ob[ X ]) where
    private
      +Cod→⊎ : ⟨ ∫El ℓ (a +Cod b) ⟩ → ⟨ ∫El ℓ a ⟩ ⊎ ⟨ ∫El ℓ b ⟩
      +Cod→⊎ (x , inl p) = inl (x , p)
      +Cod→⊎ (x , inr q) = inr (x , q)

      ⊎→+Cod : ⟨ ∫El ℓ a ⟩ ⊎ ⟨ ∫El ℓ b ⟩ → ⟨ ∫El ℓ (a +Cod b) ⟩
      ⊎→+Cod (inl z) = z .fst , inl (z .snd)
      ⊎→+Cod (inr z) = z .fst , inr (z .snd)

    +CodIso : Iso ⟨ ∫El ℓ (a +Cod b) ⟩ (⟨ ∫El ℓ a ⟩ ⊎ ⟨ ∫El ℓ b ⟩)
    +CodIso = iso +Cod→⊎ ⊎→+Cod (Sum.elim (λ _ → refl) (λ _ → refl))
      λ { (x , inl p) → refl ; (x , inr q) → refl }

    +Cod-tri : ∀ z → Sum.rec fst fst (+Cod→⊎ z) ≡ z .fst
    +Cod-tri (x , inl p) = refl
    +Cod-tri (x , inr q) = refl

    BinCoProductsⱽSETCod' : BinCoProductⱽ (SETCod ℓ) a b
    BinCoProductsⱽSETCod' =
      BinCoProductⱽChangeOfObjects (Codomain (SET ℓ)) F
        (BinCoProductsⱽCodomain BinCoProductsSET (F a) (F b)) (a +Cod b)
        (CatIsoⱽCodomain^op (SET ℓ)
          (Iso→CatIso {A = ∫El ℓ (a +Cod b)}
            {B = BinCoProductsSET (F a .fst , F b .fst) .vertex} +CodIso)
          (funExt +Cod-tri))

  BinCoProductsⱽSETCod : BinCoProductsⱽ (SETCod ℓ)
  BinCoProductsⱽSETCod = BinCoProductsⱽSETCod'

  _ : ∀ {X W : hSet ℓ} {a b : SETᴰ.ob[ X ]} {k : ⟨ W ⟩ → ⟨ X ⟩}
    {c : SETᴰ.ob[ W ]} (hᴰ : SETCod.Hom[ k ][ c , a ×Cod b ]) z
    → BinProductsⱽSETCod a b .snd .PshIso.trans .PshHom.N-ob (W , c , k) hᴰ
      .fst .fst z
      ≡ hᴰ .fst z .snd .fst .fst
  _ = λ hᴰ z → refl

  _ : ∀ {X W : hSet ℓ} {a b : SETᴰ.ob[ X ]} {k : ⟨ W ⟩ → ⟨ X ⟩}
    {c : SETᴰ.ob[ W ]} (g₁ : SETCod.Hom[ k ][ c , a ])
    (g₂ : SETCod.Hom[ k ][ c , b ]) z
    → invPshIso (BinProductsⱽSETCod a b .snd) .PshIso.trans .PshHom.N-ob
        (W , c , k) (g₁ , g₂) .fst z
      ≡ (g₁ .fst z .fst , (g₁ .fst z , refl) , (g₂ .fst z , _))
  _ = λ g₁ g₂ z → refl

  _ : ∀ {X W : hSet ℓ} {a b : SETᴰ.ob[ X ]} {k : ⟨ X ⟩ → ⟨ W ⟩}
    {c : SETᴰ.ob[ W ]} (hᴰ : SETCod.Hom[ k ][ a +Cod b , c ]) z
    → BinCoProductsⱽSETCod a b .snd .PshIso.trans .PshHom.N-ob (W , c , k) hᴰ
      .fst .fst z
      ≡ hᴰ .fst (z .fst , inl (z .snd))
  _ = λ hᴰ z → refl

  _ : ∀ {X W : hSet ℓ} {a b : SETᴰ.ob[ X ]} {k : ⟨ X ⟩ → ⟨ W ⟩}
    {c : SETᴰ.ob[ W ]} (g₁ : SETCod.Hom[ k ][ a , c ])
    (g₂ : SETCod.Hom[ k ][ b , c ]) x p
    → invPshIso (BinCoProductsⱽSETCod a b .snd) .PshIso.trans .PshHom.N-ob
        (W , c , k) (g₁ , g₂) .fst (x , inl p)
      ≡ g₁ .fst (x , p)
  _ = λ g₁ g₂ x p → refl

  _ : ∀ {X Y W : hSet ℓ} {Q : SETᴰ.ob[ X ]} {f : ⟨ Y ⟩ → ⟨ X ⟩}
    {g : ⟨ W ⟩ → ⟨ Y ⟩} {c : SETᴰ.ob[ W ]}
    (hᴰ : SETCod.Hom[ g ][ c , Pull f Q ]) z
    → isFibrationSETCod Q Y f .snd .PshIso.trans .PshHom.N-ob (W , c , g) hᴰ
      .fst z
      ≡ hᴰ .fst z .snd .fst
  _ = λ hᴰ z → refl

  _ : ∀ {X Y W : hSet ℓ} {Q : SETᴰ.ob[ X ]} {f : ⟨ Y ⟩ → ⟨ X ⟩}
    {g : ⟨ W ⟩ → ⟨ Y ⟩} {c : SETᴰ.ob[ W ]}
    (φ : SETCod.Hom[ (λ w → f (g w)) ][ c , Q ]) z
    → invPshIso (isFibrationSETCod Q Y f .snd) .PshIso.trans .PshHom.N-ob
        (W , c , g) φ .fst z .snd .fst
      ≡ φ .fst z
  _ = λ φ z → refl

  _ : ∀ {X Y W : hSet ℓ} {P : SETᴰ.ob[ X ]} {f : ⟨ X ⟩ → ⟨ Y ⟩}
    {g : ⟨ Y ⟩ → ⟨ W ⟩} {c : SETᴰ.ob[ W ]}
    (hᴰ : SETCod.Hom[ g ][ Push f P , c ]) z
    → isOpfibrationSETCod P Y f .snd .PshIso.trans .PshHom.N-ob (W , c , g) hᴰ
      .fst z
      ≡ hᴰ .fst (f (z .fst) , z , refl)
  _ = λ hᴰ z → refl

  _ : ∀ {X Y W : hSet ℓ} {P : SETᴰ.ob[ X ]} {f : ⟨ X ⟩ → ⟨ Y ⟩}
    {g : ⟨ Y ⟩ → ⟨ W ⟩} {c : SETᴰ.ob[ W ]}
    (φ : SETCod.Hom[ (λ x → g (f x)) ][ P , c ]) w
    → invPshIso (isOpfibrationSETCod P Y f .snd) .PshIso.trans .PshHom.N-ob
        (W , c , g) φ .fst w
      ≡ φ .fst (w .snd .fst)
  _ = λ φ w → refl

module _ {ℓ : Level} where
  SETCodCCⱽ : CartesianCategoryⱽ (SET ℓ) (ℓ-suc ℓ) ℓ
  SETCodCCⱽ = cartesiancategoryⱽ (SETCod ℓ) TerminalsⱽSETCod BinProductsⱽSETCod
    isFibrationSETCod
