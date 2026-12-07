{-# OPTIONS --lossy-unification #-}
module Gluing.Conservativity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Presheaf
open import Cubical.Categories.Adjoint.UniversalElements
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Instances.Terminal.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Presheaves

private
  variable ℓC ℓD ℓ : Level

open Category
open Functor

module _ {C : Category ℓC ℓ} {D : Category ℓD ℓ} (F : Functor C D) where
  private
    module C = Category C
    module D = Category D
    module Cod = Categoryᴰ (Codomain (PresheafCategory C ℓ))

  nerve : Functor D (PresheafCategory C ℓ)
  nerve = RightAdjointProf F

  ImageFamily : (c : C.ob) → Presheafᴰ (nerve ⟅ F ⟅ c ⟆ ⟆) (Unitᴰ C) ℓ
  ImageFamily c .F-ob (c' , _ , f) =
    (Σ[ g ∈ C [ c' , c ] ] F ⟪ g ⟫ ≡ f) ,
    isSetΣ C.isSetHom (λ _ → isSet→isGroupoid D.isSetHom _ _)
  ImageFamily c .F-hom (h , _ , e) (g , p) =
    h C.⋆ g , F .F-seq h g ∙ cong (F ⟪ h ⟫ D.⋆_) p ∙ e
  ImageFamily c .F-id = funExt λ _ → ΣPathPProp
    (λ _ → D.isSetHom _ _) (C.⋆IdL _)
  ImageFamily c .F-seq _ _ = funExt λ _ → ΣPathPProp
    (λ _ → D.isSetHom _ _) (C.⋆Assoc _ _ _)

  ImageOb : (c : C.ob) → Cod.ob[ nerve ⟅ F ⟅ c ⟆ ⟆ ]
  ImageOb c = ΣPsh ℓ (ImageFamily c)

  ImageHom : ∀ {c c'} (g : C [ c , c' ])
    → Cod.Hom[ nerve ⟪ F ⟪ g ⟫ ⟫ ][ ImageOb c , ImageOb c' ]
  ImageHom g = mkPsh ℓ
    ( (λ Γ z →
        ( z .fst D.⋆ F ⟪ g ⟫
        , z .snd .fst C.⋆ g
        , F .F-seq (z .snd .fst) g ∙ cong (D._⋆ F ⟪ g ⟫) (z .snd .snd))
        , refl)
    , λ ρ → funExt λ z → ΣPathP
        ( D.⋆Assoc _ _ _
        , ΣPathPProp (λ _ → D.isSetHom _ _) (C.⋆Assoc _ _ _)))

  imagePreimage : ∀ {c c'} {f : D [ F ⟅ c ⟆ , F ⟅ c' ⟆ ]}
    → Cod.Hom[ nerve ⟪ f ⟫ ][ ImageOb c , ImageOb c' ]
    → Σ[ g ∈ C [ c , c' ] ] F ⟪ g ⟫ ≡ D.id D.⋆ f
  imagePreimage {c} φ =
    let w = ptPsh ℓ φ .fst c (D.id , C.id , F .F-id)
    in w .fst .snd .fst , w .fst .snd .snd ∙ w .snd
