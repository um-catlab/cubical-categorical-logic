{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Guarded where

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
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Limits
open import Cubical.Categories.Displayed.Instances.Codomain.Fibration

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
    module Cod = Fibers (Codomain C)
    module L {A B : C.ob} (p : C [ A , B ]) =
      PullbackNotation (pb (▷ ⟪ p ⟫) (next .N-ob B))

  ▷Codomain : ∀ {B} → Cod.ob[ B ] → Cod.ob[ B ]
  ▷Codomain a = L.vert (a .snd) , L.pbπ₂ (a .snd)

  module _ {B B'} {g : C [ B , B' ]} {a : Cod.ob[ B ]} {a' : Cod.ob[ B' ]}
    (φ : Cod.Hom[ g ][ a , a' ]) where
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

    ▷CodomainHom : Cod.Hom[ g ][ ▷Codomain a , ▷Codomain a' ]
    ▷CodomainHom .fst = L.pbIntro (a' .snd)
      (L.pbπ₁ (a .snd) C.⋆ ▷ ⟪ φ .fst ⟫) (L.pbπ₂ (a .snd) C.⋆ g) ▷square
    ▷CodomainHom .snd = L.pbβ₂ (a' .snd)

  ▷ⱽCodomain : Functorⱽ (Codomain C) (Codomain C)
  ▷ⱽCodomain .F-obᴰ = ▷Codomain
  ▷ⱽCodomain .F-homᴰ = ▷CodomainHom
  ▷ⱽCodomain .F-idᴰ {xᴰ = a} = Codomain≡ C refl (L.pbIntro≡ (a .snd)
    ( cong (L.pbπ₁ (a .snd) C.⋆_) (▷ .F-id) ∙ C.⋆IdR _ ∙ sym (C.⋆IdL _))
    ( C.⋆IdR _ ∙ sym (C.⋆IdL _)))
  ▷ⱽCodomain .F-seqᴰ {xᴰ = a} {yᴰ = b} {zᴰ = c} φ ψ =
    Codomain≡ C refl (L.pbIntro≡ (c .snd)
      ( cong (L.pbπ₁ (a .snd) C.⋆_) (▷ .F-seq _ _)
      ∙ sym (C.⋆Assoc _ _ _)
      ∙ cong (C._⋆ ▷ ⟪ ψ .fst ⟫) (sym (L.pbβ₁ (b .snd)))
      ∙ C.⋆Assoc _ _ _
      ∙ cong (▷CodomainHom φ .fst C.⋆_) (sym (L.pbβ₁ (c .snd)))
      ∙ sym (C.⋆Assoc _ _ _))
      ( sym (C.⋆Assoc _ _ _)
      ∙ cong (C._⋆ _) (sym (L.pbβ₂ (b .snd)))
      ∙ C.⋆Assoc _ _ _
      ∙ cong (▷CodomainHom φ .fst C.⋆_) (sym (L.pbβ₂ (c .snd)))
      ∙ sym (C.⋆Assoc _ _ _)))

  nextCodomainHom : ∀ {B} (a : Cod.ob[ B ])
    → Cod.Hom[ C.id ][ a , ▷Codomain a ]
  nextCodomainHom a .fst = L.pbIntro (a .snd)
    (next .N-ob _) (a .snd) (sym (next .N-hom (a .snd)))
  nextCodomainHom a .snd = L.pbβ₂ (a .snd) ∙ sym (C.⋆IdR _)

  nextCodomain : NatTransᴰ (idTrans Id) Idᴰ ▷ⱽCodomain
  nextCodomain .N-obᴰ = nextCodomainHom
  nextCodomain .N-homᴰ {f = g} {xᴰ = a} {yᴰ = a'} φ =
    Codomain≡ C (idTrans (Id {C = C}) .N-hom g) (L.pbExtensionality (a' .snd)
      ( C.⋆Assoc _ _ _
      ∙ cong (φ .fst C.⋆_) (L.pbβ₁ (a' .snd))
      ∙ next .N-hom (φ .fst)
      ∙ cong (C._⋆ ▷ ⟪ φ .fst ⟫) (sym (L.pbβ₁ (a .snd)))
      ∙ C.⋆Assoc _ _ _
      ∙ cong (nextCodomainHom a .fst C.⋆_) (sym (L.pbβ₁ (a' .snd)))
      ∙ sym (C.⋆Assoc _ _ _))
      ( C.⋆Assoc _ _ _
      ∙ cong (φ .fst C.⋆_) (L.pbβ₂ (a' .snd))
      ∙ φ .snd
      ∙ cong (C._⋆ g) (sym (L.pbβ₂ (a .snd)))
      ∙ C.⋆Assoc _ _ _
      ∙ cong (nextCodomainHom a .fst C.⋆_) (sym (L.pbβ₂ (a' .snd)))
      ∙ sym (C.⋆Assoc _ _ _)))

  module _ {B} {a : Cod.ob[ B ]} (f : Cod.v[ B ] [ ▷Codomain a , a ])
    (s : Cod.v[ B ] [ TerminalsⱽCodomain B .fst , a ])
    (fixed : s .fst C.⋆ (nextCodomainHom a .fst C.⋆ f .fst) ≡ s .fst) where
    fixed-pointⱽCodomain : fixed-pointⱽ (Codomain C) B
      (TerminalsⱽCodomain B .fst) (nextCodomainHom a Cod.⋆ⱽ f)
    fixed-pointⱽCodomain .fst = s
    fixed-pointⱽCodomain .snd = Codomain≡ C refl
      ( Codomain-reind-fst C (C.⋆IdL C.id)
          (s Cod.⋆ᴰ (nextCodomainHom a Cod.⋆ⱽ f))
      ∙ cong (s .fst C.⋆_)
          (Codomain-reind-fst C (C.⋆IdL C.id) (nextCodomainHom a Cod.⋆ᴰ f))
      ∙ fixed)

  module _ (gfp : ∀ {B} {a : Cod.ob[ B ]}
    (f : Cod.v[ B ] [ ▷Codomain a , a ])
    → fixed-pointⱽ (Codomain C) B (TerminalsⱽCodomain B .fst)
        (nextCodomainHom a Cod.⋆ⱽ f)) where
    GuardedLogicCodomain : GuardedLogic C (ℓ-max ℓC ℓC') (ℓ-max ℓC' ℓC')
    GuardedLogicCodomain .GuardedLogic.chosenReindCᴰ = CodomainReind C
    GuardedLogicCodomain .GuardedLogic.▷ⱽ = ▷ⱽCodomain
    GuardedLogicCodomain .GuardedLogic.next = nextCodomain
    GuardedLogicCodomain .GuardedLogic.isFibCᴰ = isFibrationCodomain pb
    GuardedLogicCodomain .GuardedLogic.termⱽ = TerminalsⱽCodomain
    GuardedLogicCodomain .GuardedLogic.gfpⱽ = gfp
