{-# OPTIONS --lossy-unification #-}
module Gluing.Conservativity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf
open import Cubical.Categories.Adjoint.UniversalElements
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Presheaves

private
  variable ℓC ℓC' ℓD ℓD' ℓ : Level

open Category
open Functor
open NatTrans

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (F : Functor C D) where
  nerve : Functor D (PresheafCategory C ℓD')
  nerve = RightAdjointProf F

module _ {C : Category ℓC ℓ} {D : Category ℓD ℓ} (F : Functor C D) where
  private
    module C = Category C
    module D = Category D
    module GenElt = Categoryᴰ (GENELT (PresheafCategory C ℓ))

  ImageOb : (c : C.ob) → GenElt.ob[ nerve F ⟅ F ⟅ c ⟆ ⟆ ]
  ImageOb c .fst = C [-, c ]
  ImageOb c .snd .N-ob _ g = F ⟪ g ⟫
  ImageOb c .snd .N-hom h = funExt λ g → F .F-seq h g

  ImageHom : ∀ {c c'} (g : C [ c , c' ])
    → GenElt.Hom[ nerve F ⟪ F ⟪ g ⟫ ⟫ ][ ImageOb c , ImageOb c' ]
  ImageHom g .fst .N-ob _ h = h C.⋆ g
  ImageHom g .fst .N-hom h = funExt λ k → C.⋆Assoc h k g
  ImageHom g .snd = makeNatTransPath (funExt λ _ → funExt λ h → F .F-seq h g)

  imagePreimage : ∀ {c c'} {f : D [ F ⟅ c ⟆ , F ⟅ c' ⟆ ]}
    {P : GenElt.ob[ nerve F ⟅ F ⟅ c ⟆ ⟆ ]}
    → GenElt.Hom[ nerve F ⟪ f ⟫ ][ P , ImageOb c' ]
    → fiber (P .snd .N-ob c) D.id
    → fiber (F .F-hom {c} {c'}) f
  imagePreimage {c} φ seed .fst = φ .fst .N-ob c (seed .fst)
  imagePreimage {c} {f = f} φ seed .snd =
    (λ i → φ .snd i .N-ob c (seed .fst))
    ∙ cong (λ h → h D.⋆ f) (seed .snd)
    ∙ D.⋆IdL f
