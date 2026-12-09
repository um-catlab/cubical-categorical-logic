{-

  CRSETᴰ is a vertical bicartesian closed category over SET. The
  universal properties are given directly, as for Codomain: each is a
  pointwise isomorphism, natural because reindexing a displayed hom is
  the chosen reindexing of its codomain.

  Reindexing a family of sections wraps it, so the universal
  quantifiers of the bundles are taken in their co-Yoneda presentation:
  CoYoneda P is isomorphic to P, and its reindexing only extends a
  path. A displayed exponential is a universal quantifier over a
  vertical one, so this also keeps reindexing of functions cheap and
  the vertical exponentials can stay as they are.

-}
{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Foundations.More
open import Cubical.Foundations.Equiv.Dependent.More

open import Cubical.Data.Unit
open import Cubical.Data.Empty
open import Cubical.Data.Sum.Base as ⊎
open import Cubical.Data.Sum.Properties
open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Constructions.BinProduct.Base
  using (_×Psh_)

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.Exponential
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.UniversalQuantifier
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Limits.BiCartesianClosedV
open import Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Base

private
  variable
    ℓ ℓ' : Level
    X Y : hSet ℓ

  D : ∀ ℓ ℓ' → Categoryᴰ (SET ℓ) (ℓ-max ℓ (ℓ-suc ℓ')) (ℓ-max ℓ ℓ')
  D ℓ ℓ' = CRSETᴰ ℓ ℓ' .ChosenReindCategoryᴰ.Cᴰ

open Category
open Functor
open Iso
open PshHom
open PshIso

-- The vertices: the SETᴰ ones, each with its chosen reindexing
1CR : CRSetᴰ ℓ' X
1CR .fst x = Unit* , isSetUnit*
1CR .snd = constReindOver

0CR : CRSetᴰ ℓ' X
0CR .fst x = ⊥* , isProp→isSet isProp⊥*
0CR .snd = constReindOver

_×CR_ : CRSetᴰ ℓ' X → CRSetᴰ ℓ' X → CRSetᴰ ℓ' X
(P ×CR Q) .fst x =
  (⟨ P .fst x ⟩ × ⟨ Q .fst x ⟩) , isSet× (P .fst x .snd) (Q .fst x .snd)
(P ×CR Q) .snd = mkReindOver
  (λ e (p , q) → reindCR P e p , reindCR Q e q)
  (λ (p , q) → ≡-× (reindCR-refl P p) (reindCR-refl Q q))

_⊎CR_ : CRSetᴰ ℓ' X → CRSetᴰ ℓ' X → CRSetᴰ ℓ' X
(P ⊎CR Q) .fst x =
  (⟨ P .fst x ⟩ ⊎ ⟨ Q .fst x ⟩) , isSet⊎ (P .fst x .snd) (Q .fst x .snd)
(P ⊎CR Q) .snd = mkReindOver
  (λ e → ⊎.map (reindCR P e) (reindCR Q e))
  (λ { (inl p) → cong inl (reindCR-refl P p)
     ; (inr q) → cong inr (reindCR-refl Q q) })

_⇒CR_ : CRSetᴰ ℓ' X → CRSetᴰ ℓ' X → CRSetᴰ ℓ' X
(P ⇒CR Q) .fst x = (⟨ P .fst x ⟩ → ⟨ Q .fst x ⟩) , isSet→ (Q .fst x .snd)
(P ⇒CR Q) .snd = mkReindOver
  (λ e f p → reindCR Q e (f (reindCR P (sym e) p)))
  (λ f → funExt λ p → reindCR-refl Q _ ∙ cong f (reindCR-refl P p))

_*CR_ : (⟨ X ⟩ → ⟨ Y ⟩) → CRSetᴰ ℓ' Y → CRSetᴰ ℓ' X
(f *CR Q) .fst x = Q .fst (f x)
(f *CR Q) .snd = mkReindOver (λ e → reindCR Q (cong f e)) (reindCR-refl Q)

ΣCR : {X Y : hSet ℓ} → (⟨ Y ⟩ → ⟨ X ⟩) → CRSetᴰ ℓ Y → CRSetᴰ ℓ X
ΣCR {X = X} {Y = Y} f Q .fst x =
  (Σ[ y ∈ ⟨ Y ⟩ ] (f y ≡ x) × ⟨ Q .fst y ⟩) ,
  isSetΣ (Y .snd) λ y →
    isSet× (isProp→isSet (X .snd _ _)) (Q .fst y .snd)
ΣCR f Q .snd = mkReindOver
  (λ e (y , p , q) → y , p ∙ e , q)
  (λ (y , p , q) → ΣPathP (refl , ΣPathP (sym (rUnit p) , refl)))

-- co-Yoneda of P: P x :≡ Σ[ y ] (y ≡ x) × P y
-- Practically this is useful because
-- 1. It is equivalent to P
-- 2. But its chosenreind is always cheap (compose with the path).
CoYoneda : {X : hSet ℓ} → CRSetᴰ ℓ X → CRSetᴰ ℓ X
CoYoneda = ΣCR (λ x → x)

∀CR : {X Y : hSet ℓ}
  → CRSetᴰ ℓ (BinProductsSET (Y , X) .UniversalElement.vertex)
  → CRSetᴰ ℓ Y
∀CR P .fst y =
  (∀ x → ⟨ P .fst (y , x) ⟩) , isSetΠ λ x → P .fst (y , x) .snd
∀CR P .snd = mkReindOver
  (λ e f x → reindCR P (cong (_, x) e) (f x))
  (λ f → funExt λ x → reindCR-refl P (f x))


-- Reindexing a displayed hom is the chosen reindexing of its codomain
module _ {ℓ ℓ' : Level} where
  private
    module D = Fibers (D ℓ ℓ')
    module Dop = Fibers (D ℓ ℓ' ^opᴰ)
    module CR = ChosenReindNotation (CRSETᴰ ℓ ℓ')
    module CRop = ChosenReindNotation (ChosenReind^op (CRSETᴰ ℓ ℓ'))

  reindD≡ : ∀ {X Y : hSet ℓ} {k k' : ⟨ X ⟩ → ⟨ Y ⟩}
    (P : CRSetᴰ ℓ' X) (Q : CRSetᴰ ℓ' Y) (e : k ≡ k')
    (g : D.Hom[ k ][ P , Q ])
    → D.reind {aᴰ = P} {bᴰ = Q} e g ≡ (λ x p → reindCR Q (funExt⁻ e x) (g x p))
  reindD≡ P Q e g = sym (CR.reind⟨⟩≡reind e {a = P} {b = Q} g)

  reindDop≡ : ∀ {X Y : hSet ℓ} {k k' : ⟨ X ⟩ → ⟨ Y ⟩}
    (P : CRSetᴰ ℓ' X) (Q : CRSetᴰ ℓ' Y) (e : k ≡ k')
    (g : Dop.Hom[ k ][ Q , P ])
    → Dop.reind {aᴰ = Q} {bᴰ = P} e g
      ≡ (λ x p → reindCR Q (funExt⁻ e x) (g x p))
  reindDop≡ P Q e g = sym (CRop.reind⟨⟩≡reind e {a = Q} {b = P} g)

reindCR-irrel : ∀ {X : hSet ℓ} (P : CRSetᴰ ℓ' X) {x x'} {e e' : x ≡ x'}
  (p : ⟨ P .fst x ⟩) → reindCR P e p ≡ reindCR P e' p
reindCR-irrel {X = X} P p = cong (λ e → reindCR P e p) (X .snd _ _ _ _)

∫reind : ∀ {X : hSet ℓ} (P : CRSetᴰ ℓ' X) {x x'} (e : x ≡ x')
  (p : ⟨ P .fst x ⟩)
  → Path (Σ[ x ∈ ⟨ X ⟩ ] ⟨ P .fst x ⟩) (x' , reindCR P e p) (x , p)
∫reind P e p i = e (~ i) , reindCR-filler P e p (~ i)

reindCR-comp : ∀ {X : hSet ℓ} (P : CRSetᴰ ℓ' X) {x x' x''} {e : x ≡ x'}
  {e' : x' ≡ x''} {e'' : x ≡ x''} (p : ⟨ P .fst x ⟩)
  → reindCR P e' (reindCR P e p) ≡ reindCR P e'' p
reindCR-comp {X = X} P {e = e} {e'} {e''} p =
  hSetReasoning.rectifyOut X (λ x → ⟨ P .fst x ⟩) {e' = refl}
    (∫reind P e' _ ∙ ∫reind P e p ∙ sym (∫reind P e'' p))

-- Terminal and initial objects
CRTerminalsⱽ : Terminalsⱽ (D ℓ ℓ')
CRTerminalsⱽ X .fst = 1CR
CRTerminalsⱽ X .snd .trans .N-ob _ _ = tt
CRTerminalsⱽ X .snd .trans .N-hom _ _ _ _ = refl
CRTerminalsⱽ X .snd .nIso _ .fst _ _ _ = tt*
CRTerminalsⱽ X .snd .nIso _ .snd .fst _ = refl
CRTerminalsⱽ X .snd .nIso _ .snd .snd _ = refl

CRInitialsⱽ : Initialsⱽ (D ℓ ℓ')
CRInitialsⱽ X .fst = 0CR
CRInitialsⱽ X .snd .trans .N-ob _ _ = tt
CRInitialsⱽ X .snd .trans .N-hom _ _ _ _ = refl
CRInitialsⱽ X .snd .nIso _ .fst _ _ ()
CRInitialsⱽ X .snd .nIso _ .snd .fst _ = refl
CRInitialsⱽ X .snd .nIso _ .snd .snd h =
  isContr→isProp (isContrΠ λ _ → isContrΠ⊥*) _ h

-- Binary products
module _ {ℓ ℓ' : Level} {X : hSet ℓ} (P Q : CRSetᴰ ℓ' X) where
  private
    module D = Fibers (D ℓ ℓ')

    isos : ∀ ((Γ , R , k) : (D ℓ ℓ' / (SET ℓ [-, X ])) .ob)
      → Iso (D.Hom[ k ][ R , P ×CR Q ])
            (D.Hom[ k ][ R , P ] × D.Hom[ k ][ R , Q ])
    isos _ .fun h = (λ x r → h x r .fst) , (λ x r → h x r .snd)
    isos _ .inv (h₁ , h₂) x r = h₁ x r , h₂ x r
    isos _ .sec _ = refl
    isos _ .ret _ = refl

  CRBinProductⱽ : BinProductⱽ (D ℓ ℓ') P Q
  CRBinProductⱽ .fst = P ×CR Q
  CRBinProductⱽ .snd = Isos→PshIso isos λ c@(_ , R , _) _ f h →
    cong (isos c .fun) (reindD≡ R (P ×CR Q) _ _)
    ∙ ΣPathP (sym (reindD≡ R P _ _) , sym (reindD≡ R Q _ _))

CRBinProductsⱽ : BinProductsⱽ (D ℓ ℓ')
CRBinProductsⱽ = CRBinProductⱽ

-- Binary coproducts
module _ {ℓ ℓ' : Level} {X : hSet ℓ} (P Q : CRSetᴰ ℓ' X) where
  private
    module D = Fibers (D ℓ ℓ')

    isos : ∀ ((Γ , R , k) : ((D ℓ ℓ' ^opᴰ) / ((SET ℓ ^op) [-, X ])) .ob)
      → Iso (D.Hom[ k ][ P ⊎CR Q , R ])
            (D.Hom[ k ][ P , R ] × D.Hom[ k ][ Q , R ])
    isos _ .fun h = (λ x p → h x (inl p)) , (λ x q → h x (inr q))
    isos _ .inv (h₁ , h₂) x = ⊎.rec (h₁ x) (h₂ x)
    isos _ .sec _ = refl
    isos _ .ret h =
      funExt λ x → funExt λ { (inl _) → refl ; (inr _) → refl }

  CRBinCoProductⱽ : BinCoProductⱽ (D ℓ ℓ') P Q
  CRBinCoProductⱽ .fst = P ⊎CR Q
  CRBinCoProductⱽ .snd = Isos→PshIso isos λ c@(_ , R , _) _ f h →
    cong (isos c .fun) (reindDop≡ (P ⊎CR Q) R _ _)
    ∙ ΣPathP (sym (reindDop≡ P R _ _) , sym (reindDop≡ Q R _ _))

CRBinCoProductsⱽ : BinCoProductsⱽ (D ℓ ℓ')
CRBinCoProductsⱽ = CRBinCoProductⱽ

-- Cartesian lifts
module _ {ℓ ℓ' : Level} {X Y : hSet ℓ} (Q : CRSetᴰ ℓ' X)
  (f : ⟨ Y ⟩ → ⟨ X ⟩) where
  private
    module D = Fibers (D ℓ ℓ')

    isos : ∀ ((Γ , R , g) : (D ℓ ℓ' / (SET ℓ [-, Y ])) .ob)
      → Iso (D.Hom[ g ][ R , f *CR Q ]) (D.Hom[ (λ z → f (g z)) ][ R , Q ])
    isos _ = idIso

  CRCartesianLift : CartesianLift (D ℓ ℓ') f Q
  CRCartesianLift .fst = f *CR Q
  CRCartesianLift .snd = Isos→PshIso isos λ (_ , R , _) _ _ h →
    reindD≡ R (f *CR Q) _ _
    ∙ funExt (λ x → funExt λ r → reindCR-irrel Q _)
    ∙ sym (reindD≡ R Q _ _)

CRisFibration : isFibration (D ℓ ℓ')
CRisFibration Q Y f = CRCartesianLift Q f

-- Opcartesian lifts: the lift is introduced by the chosen reindexing
-- of the target
module _ {ℓ : Level} {X Y : hSet ℓ} (Q : CRSetᴰ ℓ X)
  (f : ⟨ X ⟩ → ⟨ Y ⟩) where
  private
    module D = Fibers (D ℓ ℓ)

    isos : ∀ ((Γ , R , g) : ((D ℓ ℓ ^opᴰ) / ((SET ℓ ^op) [-, Y ])) .ob)
      → Iso (D.Hom[ g ][ ΣCR f Q , R ]) (D.Hom[ (λ x → g (f x)) ][ Q , R ])
    isos _ .fun h x q = h (f x) (x , refl , q)
    isos (Γ , R , g) .inv h y (x , p , q) = reindCR R (cong g p) (h x q)
    isos (Γ , R , g) .sec h =
      funExt λ x → funExt λ q → reindCR-refl R (h x q)
    isos (Γ , R , g) .ret h = funExt λ y → funExt λ { (x , p , q) →
      J (λ y' p' → reindCR R (cong g p') (h (f x) (x , refl , q))
                  ≡ h y' (x , p' , q))
        (reindCR-refl R _) p }

  CROpcartesianLift : CartesianLift (D ℓ ℓ ^opᴰ) f Q
  CROpcartesianLift .fst = ΣCR f Q
  CROpcartesianLift .snd = Isos→PshIso isos λ c@(_ , R , _) _ _ h →
    cong (isos c .fun) (reindDop≡ (ΣCR f Q) R _ _)
    ∙ funExt (λ x → funExt λ q → reindCR-irrel R _)
    ∙ sym (reindDop≡ Q R _ _)

CRisOpfibration : isFibration (D ℓ ℓ ^opᴰ)
CRisOpfibration Q Y f = CROpcartesianLift Q f

-- Local representability
module _ {ℓ ℓ' : Level} {X Γ : hSet ℓ} (A : CRSetᴰ ℓ' X)
  (C : CRSetᴰ ℓ' Γ) (k : ⟨ Γ ⟩ → ⟨ X ⟩) where
  private
    module D = Fibers (D ℓ ℓ')

    isos : ∀ ((Δ , R , g) : (D ℓ ℓ' / (SET ℓ [-, Γ ])) .ob)
      → Iso (D.Hom[ g ][ R , C ×CR (k *CR A) ])
            (D.Hom[ g ][ R , C ] × D.Hom[ (λ z → k (g z)) ][ R , A ])
    isos _ .fun h = (λ x r → h x r .fst) , (λ x r → h x r .snd)
    isos _ .inv (h₁ , h₂) x r = h₁ x r , h₂ x r
    isos _ .sec _ = refl
    isos _ .ret _ = refl

  CRLRⱽ : Representableⱽ (D ℓ ℓ') Γ
    ((D ℓ ℓ' [-][-, C ])
      ×Psh reindPshᴰNatTrans (yoRec (SET ℓ [-, X ]) k) (D ℓ ℓ' [-][-, A ]))
  CRLRⱽ .fst = C ×CR (k *CR A)
  CRLRⱽ .snd = Isos→PshIso isos λ c@(_ , R , _) _ _ h →
    cong (isos c .fun) (reindD≡ R (C ×CR (k *CR A)) _ _)
    ∙ ΣPathP
      ( sym (reindD≡ R C _ _)
      , funExt (λ x → funExt λ r → reindCR-irrel A _)
        ∙ sym (reindD≡ R A _ _))

CRAllLRⱽ : AllLRⱽ (D ℓ ℓ')
CRAllLRⱽ A C k = CRLRⱽ A C k

-- Exponentials
module _ {ℓ ℓ' : Level} {X : hSet ℓ} (A B : CRSetᴰ ℓ' X) where
  private
    module D = Fibers (D ℓ ℓ')
    LRa = LRⱽObᴰ→LRⱽ (D ℓ ℓ') (A , CRAllLRⱽ A)
    ×LR = ×LRⱽPshᴰ LRa
    Q = LRa ⇒ⱽPshSmall (D ℓ ℓ' [-][-, B ])
    module Q = PresheafNotation Q
    module Ax = hSetReasoning X (λ x → ⟨ A .fst x ⟩)
    module Bx = hSetReasoning X (λ x → ⟨ B .fst x ⟩)

    isos : ∀ ((Γ , C , k) : (D ℓ ℓ' / (SET ℓ [-, X ])) .ob)
      → Iso (D.Hom[ k ][ C , A ⇒CR B ]) Q.p[ Γ , C , k ]
    isos _ .fun h x (c , a) = h x c a
    isos _ .inv g x c a = g x (c , a)
    isos _ .sec _ = refl
    isos _ .ret _ = refl

    module _ {Δ Γ : hSet ℓ} {R : CRSetᴰ ℓ' Δ} {C : CRSetᴰ ℓ' Γ}
      {k' : ⟨ Δ ⟩ → ⟨ X ⟩} {k : ⟨ Γ ⟩ → ⟨ X ⟩}
      (f : (D ℓ ℓ' / (SET ℓ [-, X ])) [ (Δ , R , k') , (Γ , C , k) ])
      (h : D.Hom[ k ][ C , A ⇒CR B ]) where
      private
        γ = f .fst
        γᴰ = f .snd .fst
        e = f .snd .snd
        γ' = ×LR .F-hom f .fst
        L = ×LR .F-hom f .snd .fst
        e' = ×LR .F-hom f .snd .snd
        β₁ = ×LRⱽPshᴰ-β₁ⱽ A (CRAllLRⱽ A) f
        β₂ = ×LRⱽPshᴰ-β₂ⱽ A (CRAllLRⱽ A) f

        module _ (x : ⟨ Δ ⟩) (r : ⟨ R .fst x ⟩) (a : ⟨ A .fst (k' x) ⟩) where
          b₁ : Path (Σ[ g ∈ ⟨ Γ ⟩ ] ⟨ C .fst g ⟩)
            (γ' x , L x (r , a) .fst) (γ x , γᴰ x r)
          b₁ i = β₁ i .fst x , β₁ i .snd x (r , a)

          b₂ : Path (Σ[ y ∈ ⟨ X ⟩ ] ⟨ A .fst y ⟩)
            (k (γ' x) , L x (r , a) .snd) (k' x , a)
          b₂ i = β₂ i .fst x , β₂ i .snd x (r , a)

          t : Path (Σ[ g ∈ ⟨ Γ ⟩ ] ⟨ C .fst g ⟩ × ⟨ A .fst (k g) ⟩)
            (γ x , γᴰ x r , reindCR A (sym (funExt⁻ e x)) a)
            (γ' x , L x (r , a) .fst , L x (r , a) .snd)
          t i = b₁ (~ i) .fst , b₁ (~ i) .snd
            , Ax.rectifyOut {e' = λ j → k (b₁ (~ j) .fst)}
                ( sym (ΣPathP (_ , reindCR-filler A (sym (funExt⁻ e x)) a))
                ∙ sym b₂) i

          pt : reindCR B (funExt⁻ e x)
                 (h (γ x) (γᴰ x r) (reindCR A (sym (funExt⁻ e x)) a))
             ≡ reindCR B (funExt⁻ e' x)
                 (h (γ' x) (L x (r , a) .fst) (L x (r , a) .snd))
          pt = Bx.rectifyOut {e' = refl}
            ( sym (ΣPathP (_ , reindCR-filler B (funExt⁻ e x) _))
            ∙ cong (λ (g , c , a') → k g , h g c a') t
            ∙ ΣPathP (_ , reindCR-filler B (funExt⁻ e' x) _))

      nat : isos (Δ , R , k') .fun ((D ℓ ℓ' [-][-, A ⇒CR B ]) .F-hom f h)
        ≡ Q .F-hom f (isos (Γ , C , k) .fun h)
      nat = cong (isos (Δ , R , k') .fun) (reindD≡ R (A ⇒CR B) _ _)
        ∙ funExt (λ x → funExt λ (r , a) → pt x r a)
        ∙ sym (reindD≡ (R ×CR (k' *CR A)) B _ _)

  CRExponentialⱽ : Exponentialⱽ (D ℓ ℓ') (A , CRAllLRⱽ A) B
  CRExponentialⱽ .fst = A ⇒CR B
  CRExponentialⱽ .snd = Isos→PshIso isos λ _ _ f h → nat f h

CRExponentialsⱽ : Exponentialsⱽ (D ℓ ℓ') CRAllLRⱽ
CRExponentialsⱽ = CRExponentialⱽ

-- Universal quantifiers
module _ {ℓ : Level} {Y X : hSet ℓ}
  (P : CRSetᴰ ℓ (BinProductsSET (Y , X) .UniversalElement.vertex)) where
  private
    module D = Fibers (D ℓ ℓ)
    π* : ∀ (Δ : hSet ℓ) (R : CRSetᴰ ℓ Δ) → CartesianLift (D ℓ ℓ) fst R
    π* Δ R = CRisFibration R (BinProductsSET (Δ , X) .UniversalElement.vertex)
      fst

    wk = wkA (D ℓ ℓ) X (λ c → BinProductsSET (c , X)) π*
    ∀Spec = ∀Pshⱽ (D ℓ ℓ) X (λ c → BinProductsSET (c , X)) π* P
    module ∀Spec = PresheafNotation ∀Spec

    isos : ∀ ((Δ , R , γ) : (D ℓ ℓ / (SET ℓ [-, Y ])) .ob)
      → Iso (D.Hom[ γ ][ R , ∀CR {X = X} {Y = Y} P ]) ∀Spec.p[ Δ , R , γ ]
    isos _ .fun h (z , a) r = h z r a
    isos _ .inv g z r a = g (z , a) r
    isos _ .sec _ = refl
    isos _ .ret _ = refl

    module _ {Δ' Δ : hSet ℓ} {R' : CRSetᴰ ℓ Δ'} {R : CRSetᴰ ℓ Δ}
      {γ' : ⟨ Δ' ⟩ → ⟨ Y ⟩} {γ : ⟨ Δ ⟩ → ⟨ Y ⟩}
      (f : (D ℓ ℓ / (SET ℓ [-, Y ])) [ (Δ' , R' , γ') , (Δ , R , γ) ])
      (h : D.Hom[ γ ][ R , ∀CR {X = X} {Y = Y} P ]) where
      private
        δ = f .fst
        δᴰ = f .snd .fst
        M = wk Y .F-hom f .snd .fst

        Mfun : M ≡ (λ za r → reindCR R _ (δᴰ (za .fst) r))
        Mfun = reindD≡ (fst *CR R') R _ (λ za r → δᴰ (za .fst) r)

        Mpt : ∀ z a (r : ⟨ R' .fst z ⟩) → M (z , a) r ≡ δᴰ z r
        Mpt z a r = funExt⁻ (funExt⁻ Mfun (z , a)) r
          ∙ reindCR-irrel R {e' = refl} _
          ∙ reindCR-refl R _

      nat : isos (Δ' , R' , γ') .fun
              ((D ℓ ℓ [-][-, ∀CR {X = X} {Y = Y} P ]) .F-hom f h)
        ≡ ∀Spec .F-hom f (isos (Δ , R , γ) .fun h)
      nat = cong (isos (Δ' , R' , γ') .fun)
          (reindD≡ R' (∀CR {X = X} {Y = Y} P) _ _)
        ∙ funExt (λ (z , a) → funExt λ r →
            reindCR-irrel P _
            ∙ cong (λ m → reindCR P _ (h (δ z) m a)) (sym (Mpt z a r)))
        ∙ sym (reindD≡ (fst *CR R') P _ _)

  CRUniversalQuantifier : UniversalQuantifier (D ℓ ℓ) X
    (λ c → BinProductsSET (c , X)) π* P
  CRUniversalQuantifier .fst = ∀CR {X = X} {Y = Y} P
  CRUniversalQuantifier .snd = Isos→PshIso isos λ _ _ f h → nat f h

CRUniversalQuantifiers :
  UniversalQuantifiers (D ℓ ℓ) BinProductsSET CRisFibration
CRUniversalQuantifiers = CRUniversalQuantifier

-- CoYoneda P represents what P does
module _ {ℓ : Level} {X : hSet ℓ} (P : CRSetᴰ ℓ X) where
  private
    module D = Fibers (D ℓ ℓ)

    coYoneda-ε : ∀ {x} → ⟨ CoYoneda P .fst x ⟩ → ⟨ P .fst x ⟩
    coYoneda-ε (y , p , q) = reindCR P p q

    coYoneda-η : ∀ {x} (v : ⟨ CoYoneda P .fst x ⟩)
      → (x , refl , coYoneda-ε v) ≡ v
    coYoneda-η (y , p , q) =
      J (λ x p → Path ⟨ CoYoneda P .fst x ⟩
           (x , refl , reindCR P p q) (y , p , q))
        (λ i → y , refl , reindCR-refl P q i)
        p

    isos : ∀ ((Γ , R , k) : (D ℓ ℓ / (SET ℓ [-, X ])) .ob)
      → Iso (D.Hom[ k ][ R , CoYoneda P ]) (D.Hom[ k ][ R , P ])
    isos _ .fun h x r = coYoneda-ε (h x r)
    isos (Γ , R , k) .inv g x r = k x , refl , g x r
    isos _ .sec g = funExt λ x → funExt λ r → reindCR-refl P (g x r)
    isos _ .ret h = funExt λ x → funExt λ r → coYoneda-η (h x r)

  CoYonedaPshIsoⱽ : PshIsoⱽ (D ℓ ℓ [-][-, CoYoneda P ]) (D ℓ ℓ [-][-, P ])
  CoYonedaPshIsoⱽ = Isos→PshIso isos λ c@(_ , R , _) _ f h →
    cong (isos c .fun) (reindD≡ R (CoYoneda P) _ _)
    ∙ funExt (λ x → funExt λ r → sym (reindCR-comp P _))
    ∙ sym (reindD≡ R P _ _)

CoYonedaReprⱽ : ∀ {ℓP} {X : hSet ℓ} {Pⱽ : Presheafⱽ X (D ℓ ℓ) ℓP}
  → Representableⱽ (D ℓ ℓ) X Pⱽ → Representableⱽ (D ℓ ℓ) X Pⱽ
CoYonedaReprⱽ r .fst = CoYoneda (r .fst)
CoYonedaReprⱽ r .snd = CoYonedaPshIsoⱽ (r .fst) ⋆PshIso r .snd

-- The bundles
module _ {ℓ : Level} where
  open CartesianCategoryⱽ
  open CartesianClosedCategoryⱽ
  open BiCartesianClosedCategoryⱽ

  CRSETᴰCCⱽ : CartesianCategoryⱽ (SET ℓ) (ℓ-suc ℓ) ℓ
  CRSETᴰCCⱽ .chosenReindCᴰ = CRSETᴰ ℓ ℓ
  CRSETᴰCCⱽ .termⱽ = CRTerminalsⱽ
  CRSETᴰCCⱽ .bpⱽ = CRBinProductsⱽ
  CRSETᴰCCⱽ .cartesianLifts = CRisFibration

  CRSETᴰCCCⱽ : CartesianClosedCategoryⱽ (SETCC {ℓ}) (ℓ-suc ℓ) ℓ
  CRSETᴰCCCⱽ .CCⱽ = CRSETᴰCCⱽ
  CRSETᴰCCCⱽ .lrⱽ = CRAllLRⱽ
  CRSETᴰCCCⱽ .expⱽ = CRExponentialsⱽ
  CRSETᴰCCCⱽ .forallⱽ P = CoYonedaReprⱽ (CRUniversalQuantifier P)

  CRSETᴰBCCCⱽ : BiCartesianClosedCategoryⱽ (SETCC {ℓ}) (ℓ-suc ℓ) ℓ
  CRSETᴰBCCCⱽ .CCCⱽ = CRSETᴰCCCⱽ
  CRSETᴰBCCCⱽ .initⱽ = CRInitialsⱽ
  CRSETᴰBCCCⱽ .bcpⱽ = CRBinCoProductsⱽ
  CRSETᴰBCCCⱽ .opcartesianLifts = CRisOpfibration
