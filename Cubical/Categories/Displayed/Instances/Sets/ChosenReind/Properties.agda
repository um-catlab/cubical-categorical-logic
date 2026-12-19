{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Sets.ChosenReind.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Foundations.More
open import Cubical.Foundations.Equiv.Dependent.More
open import Cubical.Foundations.Equiv.Dependent.ReindOver

open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty
open import Cubical.Data.Sum as ⊎ using (inl ; inr)

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Constructions.BinProduct.Base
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

open Category
open Functor
open Iso
open PshHom
open PshIso
open ChosenReindCategoryᴰ

private
  D : ∀ ℓ ℓ' → Categoryᴰ (SET ℓ) (ℓ-max ℓ (ℓ-suc ℓ')) (ℓ-max ℓ ℓ')
  D ℓ ℓ' = CRSETᴰ ℓ ℓ' .Cᴰ

module _ {X Y : hSet ℓ} (f : ⟨ X ⟩ → ⟨ Y ⟩) (Q : CRSetᴰ ℓ' Y) where
  private
    module D = Fibers (D ℓ ℓ')

  CartesianLiftCRSETᴰ : CartesianLift (CRSETᴰ ℓ ℓ') f Q
  CartesianLiftCRSETᴰ .fst = reindexCR f Q
  CartesianLiftCRSETᴰ .snd = Isos→PshIso (λ _ → idIso)
    λ (_ , R , _) _ _ h →
      funExt (λ x → funExt λ r → reindOver-irrel (Q .snd) (Y .snd) _)

isFibrationCRSETᴰ : isFibration (CRSETᴰ ℓ ℓ')
isFibrationCRSETᴰ Q _ f = CartesianLiftCRSETᴰ f Q

module _ {X Y : hSet ℓ} (f : ⟨ X ⟩ → ⟨ Y ⟩) (P : CRSetᴰ ℓ X) where
  private
    module D = Fibers (D ℓ ℓ)

    isos : ∀ ((_ , R , g) : ((D ℓ ℓ ^opᴰ) / ((SET ℓ ^op) [-, Y ])) .ob)
      → Iso (D.Hom[ g ][ ΣAlongCR f P , R ])
            (D.Hom[ (λ x → g (f x)) ][ P , R ])
    isos (_ , R , g) = ΣAlongIso (reindexReindOver g (R .snd))

  OpcartesianLiftCRSETᴰ : CartesianLift (ChosenReind^op (CRSETᴰ ℓ ℓ)) f P
  OpcartesianLiftCRSETᴰ .fst = ΣAlongCR f P
  OpcartesianLiftCRSETᴰ .snd = Isos→PshIso isos λ c@(Γ , R , _) _ _ h →
    funExt (λ x → funExt λ u → reindOver-irrel (R .snd) (Γ .snd) _)

isOpfibrationCRSETᴰ : isFibration (ChosenReind^op (CRSETᴰ ℓ ℓ))
isOpfibrationCRSETᴰ P _ f = OpcartesianLiftCRSETᴰ f P

TerminalsⱽCRSETᴰ : Terminalsⱽ (CRSETᴰ ℓ ℓ')
TerminalsⱽCRSETᴰ X .fst = ⊤CR
TerminalsⱽCRSETᴰ X .snd .trans .N-ob _ _ = tt
TerminalsⱽCRSETᴰ X .snd .trans .N-hom _ _ _ _ = refl
TerminalsⱽCRSETᴰ X .snd .nIso _ .fst _ _ _ = tt*
TerminalsⱽCRSETᴰ X .snd .nIso _ .snd .fst _ = refl
TerminalsⱽCRSETᴰ X .snd .nIso _ .snd .snd _ = refl

module _ {X : hSet ℓ} (P Q : CRSetᴰ ℓ' X) where
  private
    module D = Fibers (D ℓ ℓ')

    isos : ∀ ((_ , R , k) : (D ℓ ℓ' / (SET ℓ [-, X ])) .ob)
      → Iso (D.Hom[ k ][ R , P ×CR Q ])
            (D.Hom[ k ][ R , P ] × D.Hom[ k ][ R , Q ])
    isos _ .fun h = (λ x r → h x r .fst) , (λ x r → h x r .snd)
    isos _ .inv (h₁ , h₂) x r = h₁ x r , h₂ x r
    isos _ .sec _ = refl
    isos _ .ret _ = refl

  BinProductⱽCRSETᴰ : BinProductⱽ (CRSETᴰ ℓ ℓ') P Q
  BinProductⱽCRSETᴰ .fst = P ×CR Q
  BinProductⱽCRSETᴰ .snd = Isos→PshIso isos λ c@(_ , R , _) _ _ h →
    refl

BinProductsⱽCRSETᴰ : BinProductsⱽ (CRSETᴰ ℓ ℓ')
BinProductsⱽCRSETᴰ = BinProductⱽCRSETᴰ

AllLRⱽCRSETᴰ : AllLRⱽ (CRSETᴰ ℓ ℓ')
AllLRⱽCRSETᴰ =
  BinProductsⱽ+Fibration→AllLRⱽ (CRSETᴰ _ _)
    BinProductsⱽCRSETᴰ isFibrationCRSETᴰ

InitialsⱽCRSETᴰ : Initialsⱽ (CRSETᴰ ℓ ℓ')
InitialsⱽCRSETᴰ X .fst = ⊥CR
InitialsⱽCRSETᴰ X .snd .trans .N-ob _ _ = tt
InitialsⱽCRSETᴰ X .snd .trans .N-hom _ _ _ _ = refl
InitialsⱽCRSETᴰ X .snd .nIso _ .fst _ _ ()
InitialsⱽCRSETᴰ X .snd .nIso _ .snd .fst _ = refl
InitialsⱽCRSETᴰ X .snd .nIso _ .snd .snd h =
  isContr→isProp (isContrΠ λ _ → isContrΠ⊥*) _ h

module _ {X : hSet ℓ} (P Q : CRSetᴰ ℓ' X) where
  private
    module D = Fibers (D ℓ ℓ')

    isos : ∀ ((_ , R , k) : ((D ℓ ℓ' ^opᴰ) / ((SET ℓ ^op) [-, X ])) .ob)
      → Iso (D.Hom[ k ][ P ⊎CR Q , R ])
            (D.Hom[ k ][ P , R ] × D.Hom[ k ][ Q , R ])
    isos _ .fun h = (λ x p → h x (inl p)) , (λ x q → h x (inr q))
    isos _ .inv (h₁ , h₂) x = ⊎.rec (h₁ x) (h₂ x)
    isos _ .sec _ = refl
    isos _ .ret h = funExt λ x → funExt λ { (inl _) → refl ; (inr _) → refl }

  BinCoProductⱽCRSETᴰ : BinCoProductⱽ (CRSETᴰ ℓ ℓ') P Q
  BinCoProductⱽCRSETᴰ .fst = P ⊎CR Q
  BinCoProductⱽCRSETᴰ .snd = Isos→PshIso isos λ c@(_ , R , _) _ _ h →
    refl

BinCoProductsⱽCRSETᴰ : BinCoProductsⱽ (CRSETᴰ ℓ ℓ')
BinCoProductsⱽCRSETᴰ = BinCoProductⱽCRSETᴰ

module _ {X : hSet ℓ} (A B : CRSetᴰ ℓ' X) where
  private
    module D = Fibers (D ℓ ℓ')
    module A = ReindOver (A .snd)
    module B = ReindOver (B .snd)
    module Ax = hSetReasoning X (λ x → ⟨ A .fst x ⟩)
    module Bx = hSetReasoning X (λ x → ⟨ B .fst x ⟩)
    LRa = LRⱽObᴰ→LRⱽ (CRSETᴰ ℓ ℓ') (A , AllLRⱽCRSETᴰ A)
    ×LR = ×LRⱽPshᴰ LRa
    Q = LRa ⇒ⱽPshSmall (CRSETᴰ ℓ ℓ' [-][-, B ])
    module Q = PresheafNotation Q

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
        β₁ = ×LRⱽPshᴰ-β₁ⱽ A (AllLRⱽCRSETᴰ A) f
        β₂ = ×LRⱽPshᴰ-β₂ⱽ A (AllLRⱽCRSETᴰ A) f

        module _ (x : ⟨ Δ ⟩) (r : ⟨ R .fst x ⟩) (a : ⟨ A .fst (k' x) ⟩) where
          b₁ : Path (Σ[ g ∈ ⟨ Γ ⟩ ] ⟨ C .fst g ⟩)
            (γ' x , L x (r , a) .fst) (γ x , γᴰ x r)
          b₁ i = β₁ i .fst x , β₁ i .snd x (r , a)

          b₂ : Path (Σ[ y ∈ ⟨ X ⟩ ] ⟨ A .fst y ⟩)
            (k (γ' x) , L x (r , a) .snd) (k' x , a)
          b₂ i = β₂ i .fst x , β₂ i .snd x (r , a)

          t : Path (Σ[ g ∈ ⟨ Γ ⟩ ] ⟨ C .fst g ⟩ × ⟨ A .fst (k g) ⟩)
            (γ x , γᴰ x r , A.reind (sym (funExt⁻ e x)) a)
            (γ' x , L x (r , a) .fst , L x (r , a) .snd)
          t i = b₁ (~ i) .fst , b₁ (~ i) .snd
            , Ax.rectifyOut {e' = λ j → k (b₁ (~ j) .fst)}
                ( sym (ΣPathP (_ , A.reind-filler (sym (funExt⁻ e x)) a))
                ∙ sym b₂) i

          pt : B.reind (funExt⁻ e x)
                 (h (γ x) (γᴰ x r) (A.reind (sym (funExt⁻ e x)) a))
             ≡ B.reind (funExt⁻ e' x)
                 (h (γ' x) (L x (r , a) .fst) (L x (r , a) .snd))
          pt = Bx.rectifyOut {e' = refl}
            ( sym (ΣPathP (_ , B.reind-filler (funExt⁻ e x) _))
            ∙ cong (λ (g , c , a') → k g , h g c a') t
            ∙ ΣPathP (_ , B.reind-filler (funExt⁻ e' x) _))

      nat : isos (Δ , R , k') .fun ((CRSETᴰ ℓ ℓ' [-][-, A ⇒CR B ]) .F-hom f h)
        ≡ Q .F-hom f (isos (Γ , C , k) .fun h)
      nat = funExt (λ x → funExt λ (r , a) → pt x r a)

  ExponentialⱽCRSETᴰ : Exponentialⱽ (CRSETᴰ ℓ ℓ') (A , AllLRⱽCRSETᴰ A) B
  ExponentialⱽCRSETᴰ .fst = A ⇒CR B
  ExponentialⱽCRSETᴰ .snd = Isos→PshIso isos λ _ _ f h → nat f h

ExponentialsⱽCRSETᴰ : Exponentialsⱽ (CRSETᴰ ℓ ℓ') AllLRⱽCRSETᴰ
ExponentialsⱽCRSETᴰ = ExponentialⱽCRSETᴰ

module _ {Y X : hSet ℓ}
  (P : CRSetᴰ ℓ (BinProductsSET (Y , X) .UniversalElement.vertex)) where
  private
    module D = Fibers (D ℓ ℓ)
    module P = ReindOver (P .snd)
    π* : ∀ (Δ : hSet ℓ) (R : CRSetᴰ ℓ Δ) → CartesianLift (CRSETᴰ ℓ ℓ) fst R
    π* Δ R =
      isFibrationCRSETᴰ R (BinProductsSET (Δ , X) .UniversalElement.vertex)
      fst

    wk = wkA (CRSETᴰ ℓ ℓ) X (λ c → BinProductsSET (c , X)) π*
    ∀Spec = ∀Pshⱽ (CRSETᴰ ℓ ℓ) X (λ c → BinProductsSET (c , X)) π* P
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

        Mpt : ∀ z a (r : ⟨ R' .fst z ⟩) → M (z , a) r ≡ δᴰ z r
        Mpt z a r =
          reindOver-irrel (R .snd) (Δ .snd) {e' = refl} _
          ∙ reindOver-refl (R .snd) _

      nat : isos (Δ' , R' , γ') .fun
              ((CRSETᴰ ℓ ℓ [-][-, ∀CR {X = X} {Y = Y} P ]) .F-hom f h)
        ≡ ∀Spec .F-hom f (isos (Δ , R , γ) .fun h)
      nat = funExt (λ (z , a) → funExt λ r →
            reindOver-irrel (P .snd) (isSet× (Y .snd) (X .snd)) _
            ∙ cong (P.reind _) (cong (λ m → h (δ z) m a) (sym (Mpt z a r))))

  UniversalQuantifierCRSETᴰ : UniversalQuantifier (CRSETᴰ ℓ ℓ) X
    (λ c → BinProductsSET (c , X)) π* P
  UniversalQuantifierCRSETᴰ .fst = ∀CR {X = X} {Y = Y} P
  UniversalQuantifierCRSETᴰ .snd = Isos→PshIso isos λ _ _ f h → nat f h

UniversalQuantifiersCRSETᴰ :
  UniversalQuantifiers (CRSETᴰ ℓ ℓ) BinProductsSET isFibrationCRSETᴰ
UniversalQuantifiersCRSETᴰ = UniversalQuantifierCRSETᴰ

module _ {ℓ : Level} where
  open CartesianCategoryⱽ
  open CartesianClosedCategoryⱽ
  open BiCartesianClosedCategoryⱽ

  CRSETᴰCCⱽ : CartesianCategoryⱽ (SET ℓ) (ℓ-suc ℓ) ℓ
  CRSETᴰCCⱽ .chosenReindCᴰ = CRSETᴰ ℓ ℓ
  CRSETᴰCCⱽ .termⱽ = TerminalsⱽCRSETᴰ
  CRSETᴰCCⱽ .bpⱽ = BinProductsⱽCRSETᴰ
  CRSETᴰCCⱽ .cartesianLifts = isFibrationCRSETᴰ

  CRSETᴰCCCⱽ : CartesianClosedCategoryⱽ (SETCC {ℓ}) (ℓ-suc ℓ) ℓ
  CRSETᴰCCCⱽ .CCⱽ = CRSETᴰCCⱽ
  CRSETᴰCCCⱽ .lrⱽ = AllLRⱽCRSETᴰ
  CRSETᴰCCCⱽ .expⱽ = ExponentialsⱽCRSETᴰ
  CRSETᴰCCCⱽ .forallⱽ = UniversalQuantifierCRSETᴰ

  CRSETᴰBCCCⱽ : BiCartesianClosedCategoryⱽ (SETCC {ℓ}) (ℓ-suc ℓ) ℓ
  CRSETᴰBCCCⱽ .CCCⱽ = CRSETᴰCCCⱽ
  CRSETᴰBCCCⱽ .initⱽ = InitialsⱽCRSETᴰ
  CRSETᴰBCCCⱽ .bcpⱽ = BinCoProductsⱽCRSETᴰ
  CRSETᴰBCCCⱽ .opcartesianLifts = isOpfibrationCRSETᴰ
