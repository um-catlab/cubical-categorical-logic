module Cubical.Categories.Instances.Free.Connectives.Monoidal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_,_)
open import Cubical.Categories.Category.Base using
  (Category; _[_,_]; isIso; isiso)
open import Cubical.Categories.Functor.Base using (Functor)
open import Cubical.Categories.NaturalTransformation.Base using
  (NatTrans; NatIso)
open import Cubical.Categories.Monoidal.Base using
  (TensorStr; MonoidalStr; MonoidalCategory)
open import Cubical.Categories.Displayed.Base using (Categoryᴰ; isIsoᴰ)
open import Cubical.Categories.Displayed.Functor using (Functorᴰ)
open import Cubical.Categories.Displayed.NaturalTransformation using (NatTransᴰ)
open import Cubical.Categories.Displayed.NaturalTransformation.More using
  (NatIsoᴰ)
open import Cubical.Categories.Displayed.Monoidal.Base using (MonoidalStrᴰ)
open import Cubical.Categories.Instances.Free.Connectives.Category

module _ {ℓ} (Ob : Type ℓ) (Hom : Ob → Ob → Type ℓ)
  (C : CategoryOps Ob Hom) where
  open CategoryOps C

  record MonoidalOps : Type ℓ where
    infixr 18 _⊗_ _⊗ₕ_
    field
      unit : Ob
      _⊗_ : Ob → Ob → Ob
      _⊗ₕ_ : ∀ {x x' y y'} → Hom x y → Hom x' y' → Hom (x ⊗ x') (y ⊗ y')
      ⊗id : ∀ {x y} → id {x} ⊗ₕ id {y} ≡ id
      ⊗⋆ : ∀ {x x' y y' z z'} (f : Hom x y) (g : Hom y z) (f' : Hom x' y')
        (g' : Hom y' z')
        → (f ⋆ g) ⊗ₕ (f' ⋆ g') ≡ (f ⊗ₕ f') ⋆ (g ⊗ₕ g')
      α : ∀ {x y z} → Hom (x ⊗ (y ⊗ z)) ((x ⊗ y) ⊗ z)
      α⁻ : ∀ {x y z} → Hom ((x ⊗ y) ⊗ z) (x ⊗ (y ⊗ z))
      α-nat : ∀ {x x' y y' z z'} (f : Hom x x') (g : Hom y y') (h : Hom z z')
        → (f ⊗ₕ (g ⊗ₕ h)) ⋆ α ≡ α ⋆ ((f ⊗ₕ g) ⊗ₕ h)
      α⁻⋆α : ∀ {x y z} → α⁻ {x} {y} {z} ⋆ α ≡ id
      α⋆α⁻ : ∀ {x y z} → α {x} {y} {z} ⋆ α⁻ ≡ id
      λ⊗ : ∀ {x} → Hom (unit ⊗ x) x
      λ⊗⁻ : ∀ {x} → Hom x (unit ⊗ x)
      λ⊗-nat : ∀ {x y} (f : Hom x y) → (id ⊗ₕ f) ⋆ λ⊗ ≡ λ⊗ ⋆ f
      λ⊗⁻⋆λ⊗ : ∀ {x} → λ⊗⁻ {x} ⋆ λ⊗ ≡ id
      λ⊗⋆λ⊗⁻ : ∀ {x} → λ⊗ {x} ⋆ λ⊗⁻ ≡ id
      ρ⊗ : ∀ {x} → Hom (x ⊗ unit) x
      ρ⊗⁻ : ∀ {x} → Hom x (x ⊗ unit)
      ρ⊗-nat : ∀ {x y} (f : Hom x y) → (f ⊗ₕ id) ⋆ ρ⊗ ≡ ρ⊗ ⋆ f
      ρ⊗⁻⋆ρ⊗ : ∀ {x} → ρ⊗⁻ {x} ⋆ ρ⊗ ≡ id
      ρ⊗⋆ρ⊗⁻ : ∀ {x} → ρ⊗ {x} ⋆ ρ⊗⁻ ≡ id
      pentagon : ∀ {w x y z}
        → (id {w} ⊗ₕ α {x} {y} {z}) ⋆ (α ⋆ (α ⊗ₕ id)) ≡ α ⋆ α
      triangle : ∀ {x y} → α ⋆ (ρ⊗ {x} ⊗ₕ id {y}) ≡ id ⊗ₕ λ⊗

module _ {ℓ} (C : Category ℓ ℓ) (M : MonoidalOps _ _ (opsOf C)) where
  open MonoidalOps M

  tensorStr : TensorStr C
  tensorStr .TensorStr.─⊗─ .Functor.F-ob (x , y) = x ⊗ y
  tensorStr .TensorStr.─⊗─ .Functor.F-hom (f , g) = f ⊗ₕ g
  tensorStr .TensorStr.─⊗─ .Functor.F-id = ⊗id
  tensorStr .TensorStr.─⊗─ .Functor.F-seq (f , f') (g , g') = ⊗⋆ f g f' g'
  tensorStr .TensorStr.unit = unit

  monoidalStr : MonoidalStr C
  monoidalStr .MonoidalStr.tenstr = tensorStr
  monoidalStr .MonoidalStr.α .NatIso.trans .NatTrans.N-ob _ = α
  monoidalStr .MonoidalStr.α .NatIso.trans .NatTrans.N-hom (f , g , h) =
    α-nat f g h
  monoidalStr .MonoidalStr.α .NatIso.nIso _ = isiso α⁻ α⁻⋆α α⋆α⁻
  monoidalStr .MonoidalStr.η .NatIso.trans .NatTrans.N-ob _ = λ⊗
  monoidalStr .MonoidalStr.η .NatIso.trans .NatTrans.N-hom = λ⊗-nat
  monoidalStr .MonoidalStr.η .NatIso.nIso _ = isiso λ⊗⁻ λ⊗⁻⋆λ⊗ λ⊗⋆λ⊗⁻
  monoidalStr .MonoidalStr.ρ .NatIso.trans .NatTrans.N-ob _ = ρ⊗
  monoidalStr .MonoidalStr.ρ .NatIso.trans .NatTrans.N-hom = ρ⊗-nat
  monoidalStr .MonoidalStr.ρ .NatIso.nIso _ = isiso ρ⊗⁻ ρ⊗⁻⋆ρ⊗ ρ⊗⋆ρ⊗⁻
  monoidalStr .MonoidalStr.pentagon _ _ _ _ = pentagon
  monoidalStr .MonoidalStr.triangle _ _ = triangle

  monoidalCategory : MonoidalCategory ℓ ℓ
  monoidalCategory .MonoidalCategory.C = C
  monoidalCategory .MonoidalCategory.monstr = monoidalStr

  module MonoidalMethods {ℓᴰ ℓᴰ'} (Cᴰ : Categoryᴰ C ℓᴰ ℓᴰ')
    (Mᴰ : MonoidalStrᴰ monoidalCategory Cᴰ) where
    private
      module Cᴰ = Categoryᴰ Cᴰ
      module Mᴰ = MonoidalStrᴰ Mᴰ
      module ⊗ᴰ = Functorᴰ Mᴰ.─⊗ᴰ─

    unitᴰ : Cᴰ.ob[ unit ]
    unitᴰ = Mᴰ.unitᴰ

    _⊗ᴰ_ : ∀ {x y} → Cᴰ.ob[ x ] → Cᴰ.ob[ y ] → Cᴰ.ob[ x ⊗ y ]
    _⊗ᴰ_ = Mᴰ._⊗ᴰ_

    ⊗ₕᴰ : ∀ {x x' y y' xᴰ x'ᴰ yᴰ y'ᴰ} (f : C [ x , y ]) → Cᴰ.Hom[ f ][ xᴰ , yᴰ ]
      → (g : C [ x' , y' ]) → Cᴰ.Hom[ g ][ x'ᴰ , y'ᴰ ]
      → Cᴰ.Hom[ f ⊗ₕ g ][ xᴰ ⊗ᴰ x'ᴰ , yᴰ ⊗ᴰ y'ᴰ ]
    ⊗ₕᴰ _ fᴰ _ gᴰ = fᴰ Mᴰ.⊗ₕᴰ gᴰ

    ⊗idᴰ : ∀ {x y xᴰ yᴰ}
      → Cᴰ.idᴰ {p = xᴰ} Mᴰ.⊗ₕᴰ Cᴰ.idᴰ {p = yᴰ} Cᴰ.≡[ ⊗id {x} {y} ] Cᴰ.idᴰ
    ⊗idᴰ = ⊗ᴰ.F-idᴰ

    ⊗⋆ᴰ : ∀ {x x' y y' z z' xᴰ x'ᴰ yᴰ y'ᴰ zᴰ z'ᴰ}
      (f : C [ x , y ]) (fᴰ : Cᴰ.Hom[ f ][ xᴰ , yᴰ ]) (g : C [ y , z ])
        (gᴰ : Cᴰ.Hom[ g ][ yᴰ , zᴰ ])
      (f' : C [ x' , y' ]) (f'ᴰ : Cᴰ.Hom[ f' ][ x'ᴰ , y'ᴰ ])
      (g' : C [ y' , z' ]) (g'ᴰ : Cᴰ.Hom[ g' ][ y'ᴰ , z'ᴰ ])
      → (fᴰ Cᴰ.⋆ᴰ gᴰ) Mᴰ.⊗ₕᴰ (f'ᴰ Cᴰ.⋆ᴰ g'ᴰ)
        Cᴰ.≡[ ⊗⋆ f g f' g' ] (fᴰ Mᴰ.⊗ₕᴰ f'ᴰ) Cᴰ.⋆ᴰ (gᴰ Mᴰ.⊗ₕᴰ g'ᴰ)
    ⊗⋆ᴰ _ fᴰ _ gᴰ _ f'ᴰ _ g'ᴰ = ⊗ᴰ.F-seqᴰ (fᴰ , f'ᴰ) (gᴰ , g'ᴰ)

    αᴰ : ∀ {x y z xᴰ yᴰ zᴰ}
      → Cᴰ.Hom[ α {x} {y} {z} ][ xᴰ ⊗ᴰ (yᴰ ⊗ᴰ zᴰ) , (xᴰ ⊗ᴰ yᴰ) ⊗ᴰ zᴰ ]
    αᴰ = Mᴰ.αᴰ⟨ _ , _ , _ ⟩

    α⁻ᴰ : ∀ {x y z xᴰ yᴰ zᴰ}
      → Cᴰ.Hom[ α⁻ {x} {y} {z} ][ (xᴰ ⊗ᴰ yᴰ) ⊗ᴰ zᴰ , xᴰ ⊗ᴰ (yᴰ ⊗ᴰ zᴰ) ]
    α⁻ᴰ = Mᴰ.α⁻¹ᴰ⟨ _ , _ , _ ⟩

    α-natᴰ : ∀ {x x' y y' z z' xᴰ x'ᴰ yᴰ y'ᴰ zᴰ z'ᴰ}
      (f : C [ x , x' ]) (fᴰ : Cᴰ.Hom[ f ][ xᴰ , x'ᴰ ]) (g : C [ y , y' ])
        (gᴰ : Cᴰ.Hom[ g ][ yᴰ , y'ᴰ ])
      (h : C [ z , z' ]) (hᴰ : Cᴰ.Hom[ h ][ zᴰ , z'ᴰ ])
      → (fᴰ Mᴰ.⊗ₕᴰ (gᴰ Mᴰ.⊗ₕᴰ hᴰ)) Cᴰ.⋆ᴰ αᴰ
        Cᴰ.≡[ α-nat f g h ] αᴰ Cᴰ.⋆ᴰ ((fᴰ Mᴰ.⊗ₕᴰ gᴰ) Mᴰ.⊗ₕᴰ hᴰ)
    α-natᴰ _ fᴰ _ gᴰ _ hᴰ =
      Mᴰ.αᴰ .NatIsoᴰ.transᴰ .NatTransᴰ.N-homᴰ (fᴰ , gᴰ , hᴰ)

    α⁻⋆αᴰ : ∀ {x y z xᴰ yᴰ zᴰ}
      → α⁻ᴰ {xᴰ = xᴰ} {yᴰ} {zᴰ} Cᴰ.⋆ᴰ αᴰ Cᴰ.≡[ α⁻⋆α {x} {y} {z} ] Cᴰ.idᴰ
    α⁻⋆αᴰ = Mᴰ.αᴰ .NatIsoᴰ.nIsoᴰ _ .isIsoᴰ.secᴰ

    α⋆α⁻ᴰ : ∀ {x y z xᴰ yᴰ zᴰ}
      → αᴰ {xᴰ = xᴰ} {yᴰ} {zᴰ} Cᴰ.⋆ᴰ α⁻ᴰ Cᴰ.≡[ α⋆α⁻ {x} {y} {z} ] Cᴰ.idᴰ
    α⋆α⁻ᴰ = Mᴰ.αᴰ .NatIsoᴰ.nIsoᴰ _ .isIsoᴰ.retᴰ

    λ⊗ᴰ : ∀ {x xᴰ} → Cᴰ.Hom[ λ⊗ {x} ][ unitᴰ ⊗ᴰ xᴰ , xᴰ ]
    λ⊗ᴰ = Mᴰ.ηᴰ⟨ _ ⟩

    λ⊗⁻ᴰ : ∀ {x xᴰ} → Cᴰ.Hom[ λ⊗⁻ {x} ][ xᴰ , unitᴰ ⊗ᴰ xᴰ ]
    λ⊗⁻ᴰ = Mᴰ.η⁻¹ᴰ⟨ _ ⟩

    λ⊗-natᴰ : ∀ {x y xᴰ yᴰ} (f : C [ x , y ]) (fᴰ : Cᴰ.Hom[ f ][ xᴰ , yᴰ ])
      → (Cᴰ.idᴰ Mᴰ.⊗ₕᴰ fᴰ) Cᴰ.⋆ᴰ λ⊗ᴰ Cᴰ.≡[ λ⊗-nat f ] λ⊗ᴰ Cᴰ.⋆ᴰ fᴰ
    λ⊗-natᴰ _ fᴰ = Mᴰ.ηᴰ .NatIsoᴰ.transᴰ .NatTransᴰ.N-homᴰ fᴰ

    λ⊗⁻⋆λ⊗ᴰ : ∀ {x xᴰ} → λ⊗⁻ᴰ {xᴰ = xᴰ} Cᴰ.⋆ᴰ λ⊗ᴰ Cᴰ.≡[ λ⊗⁻⋆λ⊗ {x} ] Cᴰ.idᴰ
    λ⊗⁻⋆λ⊗ᴰ = Mᴰ.ηᴰ .NatIsoᴰ.nIsoᴰ _ .isIsoᴰ.secᴰ

    λ⊗⋆λ⊗⁻ᴰ : ∀ {x xᴰ} → λ⊗ᴰ {xᴰ = xᴰ} Cᴰ.⋆ᴰ λ⊗⁻ᴰ Cᴰ.≡[ λ⊗⋆λ⊗⁻ {x} ] Cᴰ.idᴰ
    λ⊗⋆λ⊗⁻ᴰ = Mᴰ.ηᴰ .NatIsoᴰ.nIsoᴰ _ .isIsoᴰ.retᴰ

    ρ⊗ᴰ : ∀ {x xᴰ} → Cᴰ.Hom[ ρ⊗ {x} ][ xᴰ ⊗ᴰ unitᴰ , xᴰ ]
    ρ⊗ᴰ = Mᴰ.ρᴰ⟨ _ ⟩

    ρ⊗⁻ᴰ : ∀ {x xᴰ} → Cᴰ.Hom[ ρ⊗⁻ {x} ][ xᴰ , xᴰ ⊗ᴰ unitᴰ ]
    ρ⊗⁻ᴰ = Mᴰ.ρ⁻¹ᴰ⟨ _ ⟩

    ρ⊗-natᴰ : ∀ {x y xᴰ yᴰ} (f : C [ x , y ]) (fᴰ : Cᴰ.Hom[ f ][ xᴰ , yᴰ ])
      → (fᴰ Mᴰ.⊗ₕᴰ Cᴰ.idᴰ) Cᴰ.⋆ᴰ ρ⊗ᴰ Cᴰ.≡[ ρ⊗-nat f ] ρ⊗ᴰ Cᴰ.⋆ᴰ fᴰ
    ρ⊗-natᴰ _ fᴰ = Mᴰ.ρᴰ .NatIsoᴰ.transᴰ .NatTransᴰ.N-homᴰ fᴰ

    ρ⊗⁻⋆ρ⊗ᴰ : ∀ {x xᴰ} → ρ⊗⁻ᴰ {xᴰ = xᴰ} Cᴰ.⋆ᴰ ρ⊗ᴰ Cᴰ.≡[ ρ⊗⁻⋆ρ⊗ {x} ] Cᴰ.idᴰ
    ρ⊗⁻⋆ρ⊗ᴰ = Mᴰ.ρᴰ .NatIsoᴰ.nIsoᴰ _ .isIsoᴰ.secᴰ

    ρ⊗⋆ρ⊗⁻ᴰ : ∀ {x xᴰ} → ρ⊗ᴰ {xᴰ = xᴰ} Cᴰ.⋆ᴰ ρ⊗⁻ᴰ Cᴰ.≡[ ρ⊗⋆ρ⊗⁻ {x} ] Cᴰ.idᴰ
    ρ⊗⋆ρ⊗⁻ᴰ = Mᴰ.ρᴰ .NatIsoᴰ.nIsoᴰ _ .isIsoᴰ.retᴰ

    pentagonᴰ : ∀ {w x y z wᴰ xᴰ yᴰ zᴰ}
      → (Cᴰ.idᴰ {p = wᴰ} Mᴰ.⊗ₕᴰ αᴰ {xᴰ = xᴰ} {yᴰ} {zᴰ}) Cᴰ.⋆ᴰ
        (αᴰ Cᴰ.⋆ᴰ (αᴰ Mᴰ.⊗ₕᴰ Cᴰ.idᴰ))
        Cᴰ.≡[ pentagon {w} {x} {y} {z} ] αᴰ Cᴰ.⋆ᴰ αᴰ
    pentagonᴰ = Mᴰ.pentagonᴰ _ _ _ _

    triangleᴰ : ∀ {x y xᴰ yᴰ}
      → αᴰ Cᴰ.⋆ᴰ (ρ⊗ᴰ {xᴰ = xᴰ} Mᴰ.⊗ₕᴰ Cᴰ.idᴰ {p = yᴰ})
        Cᴰ.≡[ triangle {x} {y} ] Cᴰ.idᴰ Mᴰ.⊗ₕᴰ λ⊗ᴰ
    triangleᴰ = Mᴰ.triangleᴰ _ _
