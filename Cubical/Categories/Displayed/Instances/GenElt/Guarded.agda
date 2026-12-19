{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.GenElt.Guarded where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Limits.Pullback.Alt
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Functor.More using (Idᴰ)
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.FixedPoint
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Limits
open import Cubical.Categories.Displayed.Instances.GenElt.Fibration

private
  variable
    ℓC ℓC' : Level

open Functor
open Functorᴰ
open NatTrans
open NatTransᴰ

module _ {C : Category ℓC ℓC'} (pb : Pullbacks C) (▷ : Functor C C)
  (next : NatTrans Id ▷) where
  private
    module C = Category C
    module GenElt = Fibers (GENELT C)
    module L {A B : C.ob} (p : C [ A , B ]) =
      PullbackNotation (pb (▷ ⟪ p ⟫) (next .N-ob B))

  ▷GENELT : ∀ {B} → GenElt.ob[ B ] → GenElt.ob[ B ]
  ▷GENELT a = L.vert (a .snd) , L.pbπ₂ (a .snd)

  module _ {B B'} {g : C [ B , B' ]} {a : GenElt.ob[ B ]} {a' : GenElt.ob[ B' ]}
    (φ : GenElt.Hom[ g ][ a , a' ]) where
    private
      ▷square : (L.pbπ₁ (a .snd) C.⋆ ▷ ⟪ φ .fst ⟫) C.⋆ ▷ ⟪ a' .snd ⟫
        ≡ (L.pbπ₂ (a .snd) C.⋆ g) C.⋆ next .N-ob B'
      ▷square = C.⋆Assoc _ _ _
        ∙ cong (L.pbπ₁ (a .snd) C.⋆_)
            (sym (▷ .F-seq _ _) ∙ cong (▷ ⟪_⟫) (φ .snd) ∙ ▷ .F-seq _ _)
        ∙ sym (C.⋆Assoc _ _ _)
        ∙ cong (C._⋆ ▷ ⟪ g ⟫) (L.pbCommutes (a .snd))
        ∙ C.⋆Assoc _ _ _
        ∙ cong (L.pbπ₂ (a .snd) C.⋆_) (sym (next .N-hom g))
        ∙ sym (C.⋆Assoc _ _ _)

    ▷GENELTHom : GenElt.Hom[ g ][ ▷GENELT a , ▷GENELT a' ]
    ▷GENELTHom .fst = L.pbIntro (a' .snd)
      (L.pbπ₁ (a .snd) C.⋆ ▷ ⟪ φ .fst ⟫) (L.pbπ₂ (a .snd) C.⋆ g) ▷square
    ▷GENELTHom .snd = L.pbβ₂ (a' .snd)

  ▷ⱽGENELT : Functorⱽ (GENELT C) (GENELT C)
  ▷ⱽGENELT .F-obᴰ = ▷GENELT
  ▷ⱽGENELT .F-homᴰ = ▷GENELTHom
  ▷ⱽGENELT .F-idᴰ {xᴰ = a} = GENELT≡ C refl (L.pbIntro≡ (a .snd)
    ( cong (L.pbπ₁ (a .snd) C.⋆_) (▷ .F-id) ∙ C.⋆IdR _ ∙ sym (C.⋆IdL _))
    ( C.⋆IdR _ ∙ sym (C.⋆IdL _)))
  ▷ⱽGENELT .F-seqᴰ {xᴰ = a} {yᴰ = b} {zᴰ = c} φ ψ =
    GENELT≡ C refl (L.pbIntro≡ (c .snd)
      ( cong (L.pbπ₁ (a .snd) C.⋆_) (▷ .F-seq _ _)
      ∙ sym (C.⋆Assoc _ _ _)
      ∙ cong (C._⋆ ▷ ⟪ ψ .fst ⟫) (sym (L.pbβ₁ (b .snd)))
      ∙ C.⋆Assoc _ _ _
      ∙ cong (▷GENELTHom φ .fst C.⋆_) (sym (L.pbβ₁ (c .snd)))
      ∙ sym (C.⋆Assoc _ _ _))
      ( sym (C.⋆Assoc _ _ _)
      ∙ cong (C._⋆ _) (sym (L.pbβ₂ (b .snd)))
      ∙ C.⋆Assoc _ _ _
      ∙ cong (▷GENELTHom φ .fst C.⋆_) (sym (L.pbβ₂ (c .snd)))
      ∙ sym (C.⋆Assoc _ _ _)))

  nextGENELTHom : ∀ {B} (a : GenElt.ob[ B ])
    → GenElt.Hom[ C.id ][ a , ▷GENELT a ]
  nextGENELTHom a .fst = L.pbIntro (a .snd)
    (next .N-ob _) (a .snd) (sym (next .N-hom (a .snd)))
  nextGENELTHom a .snd = L.pbβ₂ (a .snd) ∙ sym (C.⋆IdR _)

  nextGENELT : NatTransᴰ (idTrans Id) Idᴰ ▷ⱽGENELT
  nextGENELT .N-obᴰ = nextGENELTHom
  nextGENELT .N-homᴰ {f = g} {xᴰ = a} {yᴰ = a'} φ =
    GENELT≡ C (idTrans (Id {C = C}) .N-hom g) (L.pbExtensionality (a' .snd)
      ( C.⋆Assoc _ _ _
      ∙ cong (φ .fst C.⋆_) (L.pbβ₁ (a' .snd))
      ∙ next .N-hom (φ .fst)
      ∙ cong (C._⋆ ▷ ⟪ φ .fst ⟫) (sym (L.pbβ₁ (a .snd)))
      ∙ C.⋆Assoc _ _ _
      ∙ cong (nextGENELTHom a .fst C.⋆_) (sym (L.pbβ₁ (a' .snd)))
      ∙ sym (C.⋆Assoc _ _ _))
      ( C.⋆Assoc _ _ _
      ∙ cong (φ .fst C.⋆_) (L.pbβ₂ (a' .snd))
      ∙ φ .snd
      ∙ cong (C._⋆ g) (sym (L.pbβ₂ (a .snd)))
      ∙ C.⋆Assoc _ _ _
      ∙ cong (nextGENELTHom a .fst C.⋆_) (sym (L.pbβ₂ (a' .snd)))
      ∙ sym (C.⋆Assoc _ _ _)))

  module _ {B} {a : GenElt.ob[ B ]} (f : GenElt.v[ B ] [ ▷GENELT a , a ])
    (s : GenElt.v[ B ] [ TerminalsⱽGENELT B .fst , a ])
    (fixed : s .fst C.⋆ (nextGENELTHom a .fst C.⋆ f .fst) ≡ s .fst) where
    fixed-pointⱽGENELT : fixed-pointⱽ (GENELT C) B
      (TerminalsⱽGENELT B .fst) (nextGENELTHom a GenElt.⋆ⱽ f)
    fixed-pointⱽGENELT .fst = s
    fixed-pointⱽGENELT .snd = GENELT≡ C refl
      ( GENELT-reind-fst C (C.⋆IdL C.id)
          (s GenElt.⋆ᴰ (nextGENELTHom a GenElt.⋆ⱽ f))
      ∙ cong (s .fst C.⋆_)
          (GENELT-reind-fst C (C.⋆IdL C.id) (nextGENELTHom a GenElt.⋆ᴰ f))
      ∙ fixed)

  module _ (gfp : ∀ {B} {a : GenElt.ob[ B ]}
    (f : GenElt.v[ B ] [ ▷GENELT a , a ])
    → fixed-pointⱽ (GENELT C) B (TerminalsⱽGENELT B .fst)
        (nextGENELTHom a GenElt.⋆ⱽ f)) where
    GuardedLogicGENELT : GuardedLogic C (ℓ-max ℓC ℓC') (ℓ-max ℓC' ℓC')
    GuardedLogicGENELT .GuardedLogic.chosenReindCᴰ = GENELTReind C
    GuardedLogicGENELT .GuardedLogic.▷ⱽ = ▷ⱽGENELT
    GuardedLogicGENELT .GuardedLogic.next = nextGENELT
    GuardedLogicGENELT .GuardedLogic.isFibCᴰ = isFibrationGENELT pb
    GuardedLogicGENELT .GuardedLogic.termⱽ = TerminalsⱽGENELT
    GuardedLogicGENELT .GuardedLogic.gfpⱽ = gfp
