{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.ChosenReind where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Dependent.More
open import Cubical.Foundations.Equiv.Dependent.ReindOver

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
    module C = Category C
    module Cᴰ = Categoryᴰ Cᴰ
  field
    homReind : ∀ {x y} {a : Cᴰ.ob[ x ]} {b : Cᴰ.ob[ y ]}
      → ReindOver (λ (f : C [ x , y ]) → Cᴰ.Hom[ f ][ a , b ])

  reind : ∀ {x y} {f g : C [ x , y ]} {a b} → f ≡ g
    → Cᴰ.Hom[ f ][ a , b ] → Cᴰ.Hom[ g ][ a , b ]
  reind e = homReind .ReindOver.reind e

  reind-filler : ∀ {x y} {f g : C [ x , y ]} {a b} (e : f ≡ g)
    (fᴰ : Cᴰ.Hom[ f ][ a , b ])
    → PathP (λ i → Cᴰ.Hom[ e i ][ a , b ]) fᴰ (reind e fᴰ)
  reind-filler = homReind .ReindOver.reind-filler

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

  infixr 9 _⋆ⱽᴰ_ _⋆ᴰⱽ_ _⋆ⱽ_

  comp⟨_⟩ : ∀ {x y z} {f : C [ x , y ]} {g : C [ y , z ]} {h : C [ x , z ]}
    {a b c} → f C.⋆ g ≡ h → Hom[ f ][ a , b ] → Hom[ g ][ b , c ]
    → Hom[ h ][ a , c ]
  comp⟨ e ⟩ fᴰ gᴰ = reind e (fᴰ ⋆ᴰ gᴰ)

  _⋆ⱽᴰ_ : ∀ {x y} {f : C [ x , y ]} {a b c} → Hom[ C.id ][ a , b ]
    → Hom[ f ][ b , c ] → Hom[ f ][ a , c ]
  _⋆ⱽᴰ_ {f = f} = comp⟨ C.⋆IdL f ⟩

  _⋆ᴰⱽ_ : ∀ {x y} {f : C [ x , y ]} {a b c} → Hom[ f ][ a , b ]
    → Hom[ C.id ][ b , c ] → Hom[ f ][ a , c ]
  _⋆ᴰⱽ_ {f = f} = comp⟨ C.⋆IdR f ⟩

  open F public using (_∫≡_ ; rectifyOut ; rectify ; ≡in ; ≡out ; ⟨_⟩⋆⟨_⟩
    ; ⟨⟩⋆⟨_⟩ ; ⟨_⟩⋆⟨⟩ ; ⋆IdL ; ⋆IdR ; ⋆Assoc ; Hom[_,_])

  reind-∫≡ : ∀ {x y} {f g : C [ x , y ]} (p : f ≡ g) {a b}
    (fᴰ : Hom[ f ][ a , b ]) → reind p fᴰ ∫≡ fᴰ
  reind-∫≡ p fᴰ = ΣPathP (sym p , symP (reind-filler p fᴰ))

  v[_] : C.ob → Category ℓCᴰ ℓCᴰ'
  v[ x ] .Category.ob = ob[ x ]
  v[ x ] .Category.Hom[_,_] = Hom[ C.id ][_,_]
  v[ x ] .Category.id = idᴰ
  v[ x ] .Category._⋆_ = _⋆ⱽᴰ_
  v[ x ] .Category.⋆IdL fⱽ = rectifyOut (reind-∫≡ _ _ ∙ ⋆IdL _)
  v[ x ] .Category.⋆IdR fⱽ = rectifyOut (reind-∫≡ _ _ ∙ ⋆IdR _)
  v[ x ] .Category.⋆Assoc fⱽ gⱽ hⱽ = rectifyOut
    (reind-∫≡ _ _ ∙ ⟨ reind-∫≡ _ _ ⟩⋆⟨⟩ ∙ ⋆Assoc _ _ _
    ∙ ⟨⟩⋆⟨ sym (reind-∫≡ _ _) ⟩ ∙ sym (reind-∫≡ _ _))
  v[ x ] .Category.isSetHom = isSetHomᴰ

  idⱽ : ∀ {x xᴰ} → v[ x ] [ xᴰ , xᴰ ]
  idⱽ = idᴰ

  _⋆ⱽ_ : ∀ {x xᴰ xᴰ' xᴰ''} → v[ x ] [ xᴰ , xᴰ' ] → v[ x ] [ xᴰ' , xᴰ'' ]
    → v[ x ] [ xᴰ , xᴰ'' ]
  _⋆ⱽ_ = _⋆ⱽᴰ_

  cong-reind : ∀ {x y} {f f' g g' : C [ x , y ]} {a b}
    {fᴰ : Hom[ f ][ a , b ]} {fᴰ' : Hom[ f' ][ a , b ]}
    (p : f ≡ g) (p' : f' ≡ g')
    → fᴰ ∫≡ fᴰ' → reind p fᴰ ∫≡ reind p' fᴰ'
  cong-reind p p' e = reind-∫≡ p _ ∙ e ∙ sym (reind-∫≡ p' _)

  reind≡transportReind : ∀ {x y} {f g : C [ x , y ]} (e : f ≡ g) {a b}
    (fᴰ : Hom[ f ][ a , b ]) → reind e fᴰ ≡ F.reind e fᴰ
  reind≡transportReind e fᴰ = rectifyOut (reind-∫≡ e fᴰ ∙ F.reind-filler e)

  homReindOver : ∀ {ℓX} {X : Type ℓX} {x y} {a b} (g : X → C [ x , y ])
    → ReindOver (λ t → Hom[ g t ][ a , b ])
  homReindOver g = reindexReindOver g homReind

  homPairReindOver : ∀ {ℓX} {X : Type ℓX} {x y y'} {a b b'}
    (g : X → C [ x , y ]) (h : X → C [ x , y' ])
    → ReindOver (λ t → Hom[ g t ][ a , b ] × Hom[ h t ][ a , b' ])
  homPairReindOver g h = ×ReindOver (homReindOver g) (homReindOver h)

module _ {C : Category ℓC ℓC'} where
  open ChosenReindCategoryᴰ

  ChosenReind^op : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ'
    → ChosenReindCategoryᴰ (C ^op) ℓCᴰ ℓCᴰ'
  ChosenReind^op CRᴰ .Cᴰ = CRᴰ .Cᴰ ^opᴰ
  ChosenReind^op CRᴰ .chosenReind .ChosenReind.homReind =
    CRᴰ .chosenReind .ChosenReind.homReind

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  open ChosenReind
  open ChosenReindCategoryᴰ using (chosenReind)

  private
    module F = Fibers Cᴰ

  TransportReind : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ'
  TransportReind .ChosenReindCategoryᴰ.Cᴰ = Cᴰ
  TransportReind .chosenReind .homReind .ReindOver.reind = F.reind
  TransportReind .chosenReind .homReind .ReindOver.reind-filler e fᴰ =
    F.rectifyOut {e' = e} (F.reind-filler e)
