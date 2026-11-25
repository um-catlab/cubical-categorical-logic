{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Fibration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Pullback.Alt using (Pullbacks; Slice)
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Instances.Codomain.Base

private
  variable
    ℓC ℓC' : Level

open Iso
open PshHom
open PshIso
open UniversalElement

module _ {C : Category ℓC ℓC'} where
  private
    module C = Category C
    module Cod = Fibers (Codomain C)

  module _ (pb : Pullbacks C) where
    module _ {x} (q : Cod.ob[ x ]) y (f : C [ y , x ]) where
      private
        SC = Slice C x
        module S = Category SC
        P : RepresentationPshIso (BinProductProf SC ⟅ q , (y , f) ⟆)
        P = pb (q .snd) f .vertex ,
          UniversalElementNotation.asPshIso (pb (q .snd) f)
        V = P .fst

        intro : ∀ {Z} → SC [ Z , q ] × SC [ Z , (y , f) ] → SC [ Z , V ]
        intro = P .snd .nIso _ .fst

        π = P .snd .trans .N-ob V S.id

        nat : ∀ {Z} (k : SC [ Z , V ])
          → P .snd .trans .N-ob Z k ≡ (k S.⋆ π .fst , k S.⋆ π .snd)
        nat {Z} k = cong (P .snd .trans .N-ob Z) (sym (S.⋆IdR k))
          ∙ P .snd .trans .N-hom Z V k S.id

        β : ∀ {Z} (u : SC [ Z , q ] × SC [ Z , (y , f) ])
          → (intro u S.⋆ π .fst , intro u S.⋆ π .snd) ≡ u
        β u = sym (nat (intro u)) ∙ P .snd .nIso _ .snd .fst u

        isos : ∀ ((Γ , c , g) : (Codomain C / (C [-, y ])) .Category.ob)
          → Iso (Cod.Hom[ g ][ c , (V .fst , π .snd .fst) ])
                (Cod.Hom[ g C.⋆ f ][ c , q ])
        isos (Γ , c , g) .fun h .fst = h .fst C.⋆ π .fst .fst
        isos (Γ , c , g) .fun h .snd =
          C.⋆Assoc _ _ _
          ∙ cong (h .fst C.⋆_) (π .fst .snd ∙ sym (π .snd .snd))
          ∙ sym (C.⋆Assoc _ _ _)
          ∙ cong (C._⋆ f) (h .snd)
          ∙ C.⋆Assoc _ _ _
        isos (Γ , c , g) .inv h .fst =
          intro (h , c .snd C.⋆ g , C.⋆Assoc _ _ _) .fst
        isos (Γ , c , g) .inv h .snd =
          cong (λ u → u .snd .fst) (β (h , c .snd C.⋆ g , C.⋆Assoc _ _ _))
        isos (Γ , c , g) .sec h = Codomain≡ C refl
          (cong (λ u → u .fst .fst) (β (h , c .snd C.⋆ g , C.⋆Assoc _ _ _)))
        isos (Γ , c , g) .ret h = Codomain≡ C refl
          (cong (λ u → intro u .fst)
            (ΣPathP
              ( ΣPathPProp (λ _ → C.isSetHom _ _) refl
              , ΣPathPProp (λ _ → C.isSetHom _ _) (sym (h .snd)))
            ∙ sym (nat h̃))
          ∙ cong fst (P .snd .nIso _ .snd .snd h̃))
          where
          h̃ : SC [ (c .fst , c .snd C.⋆ (g C.⋆ f)) , V ]
          h̃ .fst = h .fst
          h̃ .snd =
            cong (h .fst C.⋆_) (sym (π .snd .snd))
            ∙ sym (C.⋆Assoc _ _ _)
            ∙ cong (C._⋆ f) (h .snd)
            ∙ C.⋆Assoc _ _ _

      CartesianLiftCodomain : CartesianLift (Codomain C) f q
      CartesianLiftCodomain .fst = V .fst , π .snd .fst
      CartesianLiftCodomain .snd = Isos→PshIso isos λ _ _ _ h →
        Codomain≡ C refl
          ( cong (C._⋆ π .fst .fst) (Codomain-reind-fst C _ _)
          ∙ C.⋆Assoc _ _ _
          ∙ sym (Codomain-reind-fst C _ _))

    isFibrationCodomain : isFibration (Codomain C)
    isFibrationCodomain q y f = CartesianLiftCodomain q y f

  module _ {x} (q : Cod.ob[ x ]) y (f : C [ x , y ]) where
    private
      isos : ∀ ((Γ , c , g) : ((Codomain C ^opᴰ) / ((C ^op) [-, y ]))
          .Category.ob)
        → Iso (Cod.Hom[ g ][ (q .fst , q .snd C.⋆ f) , c ])
              (Cod.Hom[ f C.⋆ g ][ q , c ])
      isos _ .fun h = h .fst , h .snd ∙ C.⋆Assoc _ _ _
      isos _ .inv h = h .fst , h .snd ∙ sym (C.⋆Assoc _ _ _)
      isos _ .sec h = Codomain≡ C refl refl
      isos _ .ret h = Codomain≡ C refl refl

    OpcartesianLiftCodomain : CartesianLift (Codomain C ^opᴰ) f q
    OpcartesianLiftCodomain .fst = q .fst , q .snd C.⋆ f
    OpcartesianLiftCodomain .snd = Isos→PshIso isos λ _ _ _ h →
      Codomain≡ C refl
        (Codomain^op-reind-fst C _ _ ∙ sym (Codomain^op-reind-fst C _ _))

  isOpfibrationCodomain : isFibration (Codomain C ^opᴰ)
  isOpfibrationCodomain q y f = OpcartesianLiftCodomain q y f
