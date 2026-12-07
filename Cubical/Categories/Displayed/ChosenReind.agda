{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.ChosenReind where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Dependent.More

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Displayed.Base

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

record ChosenReind {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ')
  : Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓCᴰ ℓCᴰ')) where
  private
    module Cᴰ = Categoryᴰ Cᴰ
  field
    reind⟨_⟩ : ∀ {x y} {f g : C [ x , y ]} {a b} → f ≡ g
      → Cᴰ.Hom[ f ][ a , b ] → Cᴰ.Hom[ g ][ a , b ]
    reind-filler : ∀ {x y} {f g : C [ x , y ]} {a b} (e : f ≡ g)
      (fᴰ : Cᴰ.Hom[ f ][ a , b ])
      → PathP (λ i → Cᴰ.Hom[ e i ][ a , b ]) fᴰ (reind⟨ e ⟩ fᴰ)

record ChosenReindCategoryᴰ (C : Category ℓC ℓC') (ℓCᴰ ℓCᴰ' : Level)
  : Type (ℓ-suc (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓCᴰ ℓCᴰ'))) where
  no-eta-equality
  field
    Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'
    chosenReind : ChosenReind Cᴰ

module ChosenReindNotation {C : Category ℓC ℓC'}
  (CRᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module C = Category C
  open ChosenReindCategoryᴰ CRᴰ public
  module F = Fibers Cᴰ
  open Categoryᴰ Cᴰ public
  open ChosenReind chosenReind public

  infixr 9 _⋆ⱽᴰ_ _⋆ᴰⱽ_

  comp⟨_⟩ : ∀ {x y z} {f : C [ x , y ]} {g : C [ y , z ]} {h : C [ x , z ]}
    {a b c} → f C.⋆ g ≡ h → Hom[ f ][ a , b ] → Hom[ g ][ b , c ]
    → Hom[ h ][ a , c ]
  comp⟨ e ⟩ fᴰ gᴰ = reind⟨ e ⟩ (fᴰ ⋆ᴰ gᴰ)

  _⋆ⱽᴰ_ : ∀ {x y} {f : C [ x , y ]} {a b c} → Hom[ C.id ][ a , b ]
    → Hom[ f ][ b , c ] → Hom[ f ][ a , c ]
  _⋆ⱽᴰ_ {f = f} = comp⟨ C.⋆IdL f ⟩

  _⋆ᴰⱽ_ : ∀ {x y} {f : C [ x , y ]} {a b c} → Hom[ f ][ a , b ]
    → Hom[ C.id ][ b , c ] → Hom[ f ][ a , c ]
  _⋆ᴰⱽ_ {f = f} = comp⟨ C.⋆IdR f ⟩

  open F public using (_∫≡_ ; rectifyOut ; ⟨_⟩⋆⟨_⟩ ; ⋆IdL ; ⋆IdR ; ⋆Assoc)

  reind-∫≡ : ∀ {x y} {f g : C [ x , y ]} (p : f ≡ g) {a b}
    (fᴰ : Hom[ f ][ a , b ]) → reind⟨ p ⟩ fᴰ ∫≡ fᴰ
  reind-∫≡ p fᴰ = ΣPathP (sym p , symP (reind-filler p fᴰ))

  reind⟨⟩≡reind : ∀ {x y} {f g : C [ x , y ]} (e : f ≡ g) {a b}
    (fᴰ : Hom[ f ][ a , b ]) → reind⟨ e ⟩ fᴰ ≡ F.reind e fᴰ
  reind⟨⟩≡reind e fᴰ = rectifyOut (reind-∫≡ e fᴰ ∙ F.reind-filler e)

  homReindOver : ∀ {ℓX} {X : Type ℓX} {x y} {a b} (g : X → C [ x , y ])
    → ReindOver (λ t → Hom[ g t ][ a , b ])
  homReindOver g .ReindOver.reind⟨_⟩ e = reind⟨ cong g e ⟩
  homReindOver g .ReindOver.reind-filler e fᴰ =
    ΣPathP (e , reind-filler (cong g e) fᴰ)

  homPairReindOver : ∀ {ℓX} {X : Type ℓX} {x y y'} {a b b'}
    (g : X → C [ x , y ]) (h : X → C [ x , y' ])
    → ReindOver (λ t → Hom[ g t ][ a , b ] × Hom[ h t ][ a , b' ])
  homPairReindOver g h .ReindOver.reind⟨_⟩ e (gᴰ , hᴰ) =
    reind⟨ cong g e ⟩ gᴰ , reind⟨ cong h e ⟩ hᴰ
  homPairReindOver g h .ReindOver.reind-filler e (gᴰ , hᴰ) = ΣPathP (e , λ i →
    reind-filler (cong g e) gᴰ i , reind-filler (cong h e) hᴰ i)

module _ {C : Category ℓC ℓC'} where
  open ChosenReindCategoryᴰ

  ChosenReind^op : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ'
    → ChosenReindCategoryᴰ (C ^op) ℓCᴰ ℓCᴰ'
  ChosenReind^op CRᴰ .Cᴰ = CRᴰ .Cᴰ ^opᴰ
  ChosenReind^op CRᴰ .chosenReind .ChosenReind.reind⟨_⟩ =
    CRᴰ .chosenReind .ChosenReind.reind⟨_⟩
  ChosenReind^op CRᴰ .chosenReind .ChosenReind.reind-filler =
    CRᴰ .chosenReind .ChosenReind.reind-filler

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  open ChosenReind
  open ChosenReindCategoryᴰ using (chosenReind)

  private
    module F = Fibers Cᴰ

  TransportReind : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ'
  TransportReind .ChosenReindCategoryᴰ.Cᴰ = Cᴰ
  TransportReind .chosenReind .reind⟨_⟩ = F.reind
  TransportReind .chosenReind .reind-filler e fᴰ =
    F.rectifyOut {e' = e} (F.reind-filler e)
