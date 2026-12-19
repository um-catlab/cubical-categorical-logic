{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Graph.Colimits where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Bifunctor
open import Cubical.Categories.Profunctor.Relator
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.Graph.Base using (Graph)
open import Cubical.Categories.Displayed.Instances.Graph.Fibration
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryL

private
  variable
    ℓC ℓC' ℓD ℓD' ℓS : Level

open Iso
open PshHom
open PshIso
open UniversalElement

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (R : C o-[ ℓS ]-* D) where
  private
    module C = Category C
    module D = Category D
    module Graphsl = ChosenReindNotation (∫CᴰslGraphReind R)

    L-seq : ∀ {a b e d₀} (f : C [ a , b ]) (f' : C [ b , e ])
      (x : ⟨ R ⟅ e , d₀ ⟆b ⟩)
      → (R ⟪ f C.⋆ f' ⟫l) x ≡ (R ⟪ f ⟫l) ((R ⟪ f' ⟫l) x)
    L-seq f f' = funExt⁻ (R .Bifunctor.Bif-L-seq f' f)

    RL-commute : ∀ {a b e e'} (f : C [ a , b ]) (h : D [ e , e' ]) x
      → (R ⟪ f ⟫l) ((R ⟪ h ⟫r) x) ≡ (R ⟪ h ⟫r) ((R ⟪ f ⟫l) x)
    RL-commute f h = funExt⁻ (Bif-RL-commute R f h)

  module _ (init : Initial' C)
    (initContr : ∀ d → isContr ⟨ R ⟅ init .vertex , d ⟆b ⟩) where
    private
      module init = UniversalElementNotation init

      ¡ : ∀ Z → C [ init.vertex , Z ]
      ¡ Z = init.intro {c = Z} tt

      ¡-η : ∀ {Z} (h : C [ init.vertex , Z ]) → ¡ Z ≡ h
      ¡-η {Z} h = init.intro≡ refl

    Initialsⱽ∫CᴰslGraph : Initialsⱽ (∫CᴰslGraphReind R)
    Initialsⱽ∫CᴰslGraph x .fst = init.vertex , initContr x .fst
    Initialsⱽ∫CᴰslGraph x .snd .trans .N-ob _ _ = tt
    Initialsⱽ∫CᴰslGraph x .snd .trans .N-hom _ _ _ _ = refl
    Initialsⱽ∫CᴰslGraph x .snd .nIso (Γ , c , k) .fst _ =
      ¡ (c .fst) , isContr→isProp (initContr Γ) _ _
    Initialsⱽ∫CᴰslGraph x .snd .nIso _ .snd .fst _ = refl
    Initialsⱽ∫CᴰslGraph x .snd .nIso _ .snd .snd h =
      ∫CᴰslGraph≡ R refl (¡-η (h .fst))

  module _ {x} (a b : Graphsl.ob[ x ])
    (cpab : BinCoProduct C (a .fst , b .fst))
    (preserves : ∀ d
      → isEquiv {B = ⟨ R ⟅ a .fst , d ⟆b ⟩ × ⟨ R ⟅ b .fst , d ⟆b ⟩}
      (λ r → (R ⟪ cpab .element .fst ⟫l) r , (R ⟪ cpab .element .snd ⟫l) r))
    where
    private
      module cp = UniversalElementNotation cpab
      ι₁ = cpab .element .fst
      ι₂ = cpab .element .snd

      split : ∀ d → ⟨ R ⟅ cp.vertex , d ⟆b ⟩
        ≃ (⟨ R ⟅ a .fst , d ⟆b ⟩ × ⟨ R ⟅ b .fst , d ⟆b ⟩)
      split d = _ , preserves d

      split-inj : ∀ d {r r'}
        → equivFun (split d) r ≡ equivFun (split d) r' → r ≡ r'
      split-inj d {r} {r'} p =
        sym (retEq (split d) r) ∙ cong (invEq (split d)) p ∙ retEq (split d) r'

      vert : Graphsl.ob[ x ]
      vert = cp.vertex , invEq (split x) (a .snd , b .snd)

      vert-split : equivFun (split x) (vert .snd) ≡ (a .snd , b .snd)
      vert-split = secEq (split x) (a .snd , b .snd)

      isos : ∀ ((Γ , c , k) : ((∫Cᴰsl (Graph R) ^opᴰ) / ((D ^op) [-, x ]))
          .Category.ob)
        → Iso (Graphsl.Hom[ k ][ vert , c ])
              (Graphsl.Hom[ k ][ a , c ] × Graphsl.Hom[ k ][ b , c ])
      isos (Γ , c , k) .fun h .fst .fst = ι₁ C.⋆ h .fst
      isos (Γ , c , k) .fun h .fst .snd =
        L-seq ι₁ (h .fst) (c .snd) ∙ cong (R ⟪ ι₁ ⟫l) (h .snd)
        ∙ RL-commute ι₁ k (vert .snd)
        ∙ cong (λ z → (R ⟪ k ⟫r) (z .fst)) vert-split
      isos (Γ , c , k) .fun h .snd .fst = ι₂ C.⋆ h .fst
      isos (Γ , c , k) .fun h .snd .snd =
        L-seq ι₂ (h .fst) (c .snd) ∙ cong (R ⟪ ι₂ ⟫l) (h .snd)
        ∙ RL-commute ι₂ k (vert .snd)
        ∙ cong (λ z → (R ⟪ k ⟫r) (z .snd)) vert-split
      isos (Γ , c , k) .inv (h₁ , h₂) .fst = cp.intro (h₁ .fst , h₂ .fst)
      isos (Γ , c , k) .inv (h₁ , h₂) .snd = split-inj Γ (ΣPathP
        ( sym (L-seq ι₁ _ (c .snd))
          ∙ cong (λ m → (R ⟪ m ⟫l) (c .snd)) (cong fst cp.β) ∙ h₁ .snd
          ∙ cong (λ z → (R ⟪ k ⟫r) (z .fst)) (sym vert-split)
          ∙ sym (RL-commute ι₁ k (vert .snd))
        , sym (L-seq ι₂ _ (c .snd))
          ∙ cong (λ m → (R ⟪ m ⟫l) (c .snd)) (cong snd cp.β) ∙ h₂ .snd
          ∙ cong (λ z → (R ⟪ k ⟫r) (z .snd)) (sym vert-split)
          ∙ sym (RL-commute ι₂ k (vert .snd))))
      isos (Γ , c , k) .sec (h₁ , h₂) = ΣPathP
        ( ∫CᴰslGraph≡ R refl (cong fst cp.β)
        , ∫CᴰslGraph≡ R refl (cong snd cp.β))
      isos (Γ , c , k) .ret h = ∫CᴰslGraph≡ R refl (sym cp.η)

    BinCoProductⱽ∫CᴰslGraph : BinCoProductⱽ (∫CᴰslGraphReind R) a b
    BinCoProductⱽ∫CᴰslGraph .fst = vert
    BinCoProductⱽ∫CᴰslGraph .snd = Isos→PshIso isos λ _ _ _ h → ΣPathP
      ( ∫CᴰslGraph≡ R refl
        ( cong (ι₁ C.⋆_) refl
        ∙ sym (C.⋆Assoc _ _ _)
        ∙ sym refl)
      , ∫CᴰslGraph≡ R refl
        ( cong (ι₂ C.⋆_) refl
        ∙ sym (C.⋆Assoc _ _ _)
        ∙ sym refl))
