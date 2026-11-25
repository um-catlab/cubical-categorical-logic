{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Colimits where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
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

  module _ (init : Initial' C) where
    private
      module init = UniversalElementNotation init

      ¡ : ∀ Z → C [ init.vertex , Z ]
      ¡ Z = init.intro {c = Z} tt

      ¡-η : ∀ {Z} (h : C [ init.vertex , Z ]) → ¡ Z ≡ h
      ¡-η {Z} h = init.intro≡ refl

    InitialsⱽCodomain : Initialsⱽ (Codomain C)
    InitialsⱽCodomain x .fst = init.vertex , ¡ x
    InitialsⱽCodomain x .snd .trans .N-ob _ _ = tt
    InitialsⱽCodomain x .snd .trans .N-hom _ _ _ _ = refl
    InitialsⱽCodomain x .snd .nIso (Γ , c , k) .fst _ =
      ¡ (c .fst) , sym (¡-η _) ∙ ¡-η _
    InitialsⱽCodomain x .snd .nIso _ .snd .fst _ = refl
    InitialsⱽCodomain x .snd .nIso _ .snd .snd h =
      Codomain≡ C refl (¡-η (h .fst))

  module _ (cp : BinCoProducts C) where
    module _ {x} (a b : Cod.ob[ x ]) where
      private
        S : RepresentationPshIso (BinProductProf (C ^op) ⟅ a .fst , b .fst ⟆)
        S = cp (a .fst , b .fst) .vertex ,
          UniversalElementNotation.asPshIso (cp (a .fst , b .fst))

        σ : ∀ {Z} → C [ S .fst , Z ] → C [ a .fst , Z ] × C [ b .fst , Z ]
        σ = S .snd .trans .N-ob _

        cotuple : ∀ {Z} → C [ a .fst , Z ] → C [ b .fst , Z ]
          → C [ S .fst , Z ]
        cotuple f g = S .snd .nIso _ .fst (f , g)

        σ-nat : ∀ {Z Z'} (h : C [ S .fst , Z ]) (φ : C [ Z , Z' ])
          → σ (h C.⋆ φ) ≡ (σ h .fst C.⋆ φ , σ h .snd C.⋆ φ)
        σ-nat h φ = S .snd .trans .N-hom _ _ φ h

        σ-β : ∀ {Z} (f : C [ a .fst , Z ]) (g : C [ b .fst , Z ])
          → σ (cotuple f g) ≡ (f , g)
        σ-β f g = S .snd .nIso _ .snd .fst (f , g)

        σ-η : ∀ {Z} (h : C [ S .fst , Z ]) → cotuple (σ h .fst) (σ h .snd) ≡ h
        σ-η h = S .snd .nIso _ .snd .snd h

        σ-inj : ∀ {Z} {h h' : C [ S .fst , Z ]} → σ h ≡ σ h' → h ≡ h'
        σ-inj {h = h} {h'} p =
          sym (σ-η h) ∙ cong (λ u → cotuple (u .fst) (u .snd)) p ∙ σ-η h'

        vert : Cod.ob[ x ]
        vert = S .fst , cotuple (a .snd) (b .snd)

        σ-vert : ∀ {Z} {k : C [ x , Z ]} {c : Cod.ob[ Z ]}
          (h : Cod.Hom[ k ][ vert , c ])
          → σ (h .fst C.⋆ c .snd) ≡ (a .snd C.⋆ k , b .snd C.⋆ k)
        σ-vert {k = k} h =
          cong σ (h .snd)
          ∙ σ-nat _ k
          ∙ cong (λ u → u .fst C.⋆ k , u .snd C.⋆ k)
              (σ-β (a .snd) (b .snd))

        isos : ∀ ((Γ , c , k) : ((Codomain C ^opᴰ) / ((C ^op) [-, x ]))
            .Category.ob)
          → Iso (Cod.Hom[ k ][ vert , c ])
                (Cod.Hom[ k ][ a , c ] × Cod.Hom[ k ][ b , c ])
        isos (Γ , c , k) .fun h .fst .fst = σ (h .fst) .fst
        isos (Γ , c , k) .fun h .fst .snd =
          sym (cong fst (σ-nat (h .fst) (c .snd))) ∙ cong fst (σ-vert h)
        isos (Γ , c , k) .fun h .snd .fst = σ (h .fst) .snd
        isos (Γ , c , k) .fun h .snd .snd =
          sym (cong snd (σ-nat (h .fst) (c .snd))) ∙ cong snd (σ-vert h)
        isos (Γ , c , k) .inv h .fst = cotuple (h .fst .fst) (h .snd .fst)
        isos (Γ , c , k) .inv h .snd = σ-inj
          ( σ-nat _ (c .snd)
          ∙ cong (λ u → u .fst C.⋆ c .snd , u .snd C.⋆ c .snd)
              (σ-β (h .fst .fst) (h .snd .fst))
          ∙ ΣPathP (h .fst .snd , h .snd .snd)
          ∙ cong (λ u → u .fst C.⋆ k , u .snd C.⋆ k)
              (sym (σ-β (a .snd) (b .snd)))
          ∙ sym (σ-nat _ k))
        isos (Γ , c , k) .sec h = ΣPathP
          ( Codomain≡ C refl (cong fst (σ-β (h .fst .fst) (h .snd .fst)))
          , Codomain≡ C refl (cong snd (σ-β (h .fst .fst) (h .snd .fst))))
        isos (Γ , c , k) .ret h = Codomain≡ C refl (σ-η (h .fst))

      BinCoProductⱽCodomain : BinCoProductⱽ (Codomain C) a b
      BinCoProductⱽCodomain .fst = vert
      BinCoProductⱽCodomain .snd = Isos→PshIso isos λ _ _ _ h → ΣPathP
        ( Codomain≡ C refl
          ( cong (λ z → σ z .fst) (Codomain^op-reind-fst C _ _)
          ∙ cong fst (σ-nat _ _)
          ∙ sym (Codomain^op-reind-fst C _ _))
        , Codomain≡ C refl
          ( cong (λ z → σ z .snd) (Codomain^op-reind-fst C _ _)
          ∙ cong snd (σ-nat _ _)
          ∙ sym (Codomain^op-reind-fst C _ _)))

    BinCoProductsⱽCodomain : BinCoProductsⱽ (Codomain C)
    BinCoProductsⱽCodomain = BinCoProductⱽCodomain
