{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.ChangeOfObjects.Guarded where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Functor.More using (Idᴰ)
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.FixedPoint
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects.Base

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' ℓX : Level

open Functorᴰ
open NatTrans
open NatTransᴰ
open isIsoᴰ

module _ {C : Category ℓC ℓC'} (L : GuardedLogic C ℓCᴰ ℓCᴰ')
  ⦃ cr : ChosenReind (GuardedLogic.Cᴰ L) ⦄
  {X : Category.ob C → Type ℓX}
  (F : ∀ {c} → X c → Categoryᴰ.ob[_] (GuardedLogic.Cᴰ L) c)
  (▷X : ∀ {c} → X c → X c)
  (▷iso : ∀ {c} (a : X c) → CatIsoⱽ (GuardedLogic.Cᴰ L) (F (▷X a))
    (GuardedLogic.▷ⱽ L .F-obᴰ (F a)))
  (isFib : isFibration (ChangeOfObjectsᴰ (GuardedLogic.Cᴰ L) F))
  (term : Terminalsⱽ (ChangeOfObjectsᴰ (GuardedLogic.Cᴰ L) F))
  where
  private
    module L = GuardedLogic L
    module C = Category C
    module Cᴰ = Fibers L.Cᴰ
    module CR = ChosenReindNotation L.Cᴰ
    D = ChangeOfObjectsᴰ L.Cᴰ F
    module D = Fibers D

    ▷hom : ∀ {x y} {f : C [ x , y ]} {a : X x} {b : X y}
      → Cᴰ.Hom[ f ][ F a , F b ] → Cᴰ.Hom[ f ][ F (▷X a) , F (▷X b) ]
    ▷hom {a = a} {b} φ =
      ▷iso a .fst CR.⋆ⱽᴰ (L.▷ⱽ .F-homᴰ φ CR.⋆ᴰⱽ ▷iso b .snd .invᴰ)

    ▷hom-∫ : ∀ {x y} {f : C [ x , y ]} {a : X x} {b : X y}
      (φ : Cᴰ.Hom[ f ][ F a , F b ])
      → ▷hom φ Cᴰ.∫≡
        (▷iso a .fst Cᴰ.⋆ᴰ (L.▷ⱽ .F-homᴰ φ Cᴰ.⋆ᴰ ▷iso b .snd .invᴰ))
    ▷hom-∫ φ = CR.reind-∫≡ _ _ ∙ Cᴰ.⟨ refl ⟩⋆⟨ CR.reind-∫≡ _ _ ⟩

    cancel : ∀ {x y} {f : C [ x , y ]} {a : X x} {b : Cᴰ.ob[ y ]}
      (k : Cᴰ.Hom[ f ][ L.▷ⱽ .F-obᴰ (F a) , b ])
      → (▷iso a .snd .invᴰ Cᴰ.⋆ᴰ (▷iso a .fst Cᴰ.⋆ᴰ k)) Cᴰ.∫≡ k
    cancel {a = a} k = sym (Cᴰ.⋆Assoc _ _ _)
      ∙ Cᴰ.⟨ Cᴰ.≡in (▷iso a .snd .secᴰ) ⟩⋆⟨ refl ⟩ ∙ Cᴰ.⋆IdL _

  ▷ⱽChangeOfObjects : Functorⱽ D D
  ▷ⱽChangeOfObjects .F-obᴰ = ▷X
  ▷ⱽChangeOfObjects .F-homᴰ = ▷hom
  ▷ⱽChangeOfObjects .F-idᴰ {xᴰ = a} = Cᴰ.rectifyOut
    ( ▷hom-∫ Cᴰ.idᴰ
    ∙ Cᴰ.⟨ refl ⟩⋆⟨ Cᴰ.⟨ Cᴰ.≡in (L.▷ⱽ .F-idᴰ) ⟩⋆⟨ refl ⟩ ∙ Cᴰ.⋆IdL _ ⟩
    ∙ Cᴰ.≡in (▷iso a .snd .retᴰ))
  ▷ⱽChangeOfObjects .F-seqᴰ φ ψ = Cᴰ.rectifyOut
    ( ▷hom-∫ (φ Cᴰ.⋆ᴰ ψ)
    ∙ Cᴰ.⟨ refl ⟩⋆⟨ Cᴰ.⟨ Cᴰ.≡in (L.▷ⱽ .F-seqᴰ φ ψ) ⟩⋆⟨ refl ⟩
        ∙ Cᴰ.⋆Assoc _ _ _
        ∙ Cᴰ.⟨ refl ⟩⋆⟨ sym (cancel _) ⟩
        ∙ sym (Cᴰ.⋆Assoc _ _ _) ⟩
    ∙ sym (Cᴰ.⋆Assoc _ _ _)
    ∙ sym (Cᴰ.⟨ ▷hom-∫ φ ⟩⋆⟨ ▷hom-∫ ψ ⟩))

  private
    nextHom : ∀ {x} (a : X x) → Cᴰ.Hom[ C.id ][ F a , F (▷X a) ]
    nextHom a = L.next .N-obᴰ (F a) CR.⋆ⱽ ▷iso a .snd .invᴰ

  nextChangeOfObjects : NatTransᴰ (idTrans Id) Idᴰ ▷ⱽChangeOfObjects
  nextChangeOfObjects .N-obᴰ = nextHom
  nextChangeOfObjects .N-homᴰ φ = Cᴰ.rectifyOut
    ( Cᴰ.⟨ refl ⟩⋆⟨ CR.reind-∫≡ _ _ ⟩
    ∙ sym (Cᴰ.⋆Assoc _ _ _)
    ∙ Cᴰ.⟨ Cᴰ.≡in (L.next .N-homᴰ φ) ⟩⋆⟨ refl ⟩
    ∙ Cᴰ.⋆Assoc _ _ _
    ∙ Cᴰ.⟨ refl ⟩⋆⟨ sym (cancel _) ⟩
    ∙ sym (Cᴰ.⋆Assoc _ _ _)
    ∙ Cᴰ.⟨ sym (CR.reind-∫≡ _ _) ⟩⋆⟨ sym (▷hom-∫ φ) ⟩)

  private
    module _ {A : C.ob} {a : X A} (f : Cᴰ.Hom[ C.id ][ F (▷X a) , F a ]) where
      f' : Cᴰ.Hom[ C.id ][ L.▷ⱽ .F-obᴰ (F a) , F a ]
      f' = ▷iso a .snd .invᴰ CR.⋆ⱽ f

      fp = L.gfpⱽ f'

      ! : Cᴰ.Hom[ C.id ][ F (term A .fst) , L.termⱽ A .fst ]
      ! = L.termⱽ A .snd .PshIso.nIso (A , F (term A .fst) , C.id) .fst tt

      gfp : fixed-pointⱽ D A (term A .fst) (nextHom a D.⋆ⱽ f)
      gfp .fst = ! CR.⋆ⱽ fp .fst
      gfp .snd = Cᴰ.rectifyOut
        ( Cᴰ.reind-filler⁻ _
        ∙ Cᴰ.⟨ CR.reind-∫≡ _ _ ⟩⋆⟨ Cᴰ.reind-filler⁻ _ ⟩
        ∙ Cᴰ.⋆Assoc _ _ _
        ∙ Cᴰ.⟨ refl ⟩⋆⟨ Cᴰ.⟨ refl ⟩⋆⟨ Cᴰ.⟨ CR.reind-∫≡ _ _ ⟩⋆⟨ refl ⟩
            ∙ Cᴰ.⋆Assoc _ _ _
            ∙ Cᴰ.⟨ refl ⟩⋆⟨ sym (CR.reind-∫≡ _ _) ⟩ ⟩ ⟩
        ∙ Cᴰ.⟨ refl ⟩⋆⟨ Cᴰ.⟨ refl ⟩⋆⟨ Cᴰ.reind-filler _ ⟩
            ∙ Cᴰ.reind-filler _ ∙ Cᴰ.≡in (fp .snd) ⟩
        ∙ sym (CR.reind-∫≡ _ _))

  open GuardedLogic

  GuardedLogicChangeOfObjects : GuardedLogic C ℓX ℓCᴰ'
  GuardedLogicChangeOfObjects .Cᴰ = D
  GuardedLogicChangeOfObjects .▷ⱽ = ▷ⱽChangeOfObjects
  GuardedLogicChangeOfObjects .next = nextChangeOfObjects
  GuardedLogicChangeOfObjects .isFibCᴰ = isFib
  GuardedLogicChangeOfObjects .termⱽ = term
  GuardedLogicChangeOfObjects .gfpⱽ = gfp
