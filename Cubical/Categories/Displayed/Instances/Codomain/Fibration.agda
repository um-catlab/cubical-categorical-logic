{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Fibration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Limits.Pullback.Alt
  using (Pullback; Pullbacks; Slice; module PullbackNotation)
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

  module _ {x} (q : Cod.ob[ x ]) y (f : C [ y , x ])
    (pbqf : Pullback C (q .snd) f) where
    private
      module P = PullbackNotation pbqf

      isos : ∀ ((Γ , c , g) : (Codomain C / (C [-, y ])) .Category.ob)
        → Iso (Cod.Hom[ g ][ c , (P.vert , P.pbπ₂) ])
              (Cod.Hom[ g C.⋆ f ][ c , q ])
      isos _ .fun h .fst = h .fst C.⋆ P.pbπ₁
      isos _ .fun h .snd =
        C.⋆Assoc _ _ _
        ∙ cong (h .fst C.⋆_) P.pbCommutes
        ∙ sym (C.⋆Assoc _ _ _)
        ∙ cong (C._⋆ f) (h .snd)
        ∙ C.⋆Assoc _ _ _
      isos (Γ , c , g) .inv h .fst = P.pbIntro (h .fst) (c .snd C.⋆ g)
        (h .snd ∙ sym (C.⋆Assoc _ _ _))
      isos _ .inv h .snd = P.pbβ₂
      isos _ .sec h = Codomain≡ C refl P.pbβ₁
      isos _ .ret h = Codomain≡ C refl
        (P.pbExtensionality P.pbβ₁ (P.pbβ₂ ∙ sym (h .snd)))

    CartesianLiftCodomain : CartesianLift (Codomain C) f q
    CartesianLiftCodomain .fst = P.vert , P.pbπ₂
    CartesianLiftCodomain .snd = Isos→PshIso isos λ _ _ _ h →
      Codomain≡ C refl
        ( cong (C._⋆ P.pbπ₁) (Codomain-reind-fst C _ _)
        ∙ C.⋆Assoc _ _ _
        ∙ sym (Codomain-reind-fst C _ _))

  isFibrationCodomain : Pullbacks C → isFibration (Codomain C)
  isFibrationCodomain pb q y f = CartesianLiftCodomain q y f (pb (q .snd) f)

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
