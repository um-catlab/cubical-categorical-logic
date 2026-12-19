{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Limits.LocallyCartesianClosed where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Exponentials.Small
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Pullback.Alt
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import
  Cubical.Categories.Presheaf.Constructions.BinProduct.LocalRepresentability
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Instances.Sets

open UniversalElement

private
  variable
    ℓ ℓ' : Level

module _ (C : Category ℓ ℓ') (pb : Pullbacks C) where
  SliceBinProducts : ∀ m → BinProducts (C / m)
  SliceBinProducts m (a , b) = pb (a .snd) (b .snd)

  SliceExponentials : Type _
  SliceExponentials = ∀ m → AllExponentiable (C / m) (SliceBinProducts m)

  module _ {X m : C .Category.ob} (p : C [ X , m ]) where
    private
      module C = Category C
      module Pb (z : (C / m) .Category.ob) = PullbackNotation (pb (z .snd) p)

    pullbackSlice : (C / m) .Category.ob → (C / X) .Category.ob
    pullbackSlice z = Pb.vert z , Pb.pbπ₂ z

    pullbackSliceHom : ∀ {z' z} → (C / m) [ z' , z ]
      → (C / X) [ pullbackSlice z' , pullbackSlice z ]
    pullbackSliceHom {z'} {z} f .fst = Pb.pbIntro z (Pb.pbπ₁ z' C.⋆ f .fst)
      (Pb.pbπ₂ z')
      (C.⋆Assoc _ _ _ ∙ cong (Pb.pbπ₁ z' C.⋆_) (f .snd) ∙ Pb.pbCommutes z')
    pullbackSliceHom {z'} {z} f .snd = Pb.pbβ₂ z

    PullbackSlicePsh : (A : (C / X) .Category.ob) → Presheaf (C / m) ℓ'
    PullbackSlicePsh A .Functor.F-ob z =
      (C / X) [ pullbackSlice z , A ] , (C / X) .Category.isSetHom
    PullbackSlicePsh A .Functor.F-hom f h = pullbackSliceHom f ⋆⟨ C / X ⟩ h
    PullbackSlicePsh A .Functor.F-id {z} = funExt λ h → Slice≡ C
      ( cong (C._⋆ h .fst) (Pb.pbIntro≡ z
          (C.⋆IdR _ ∙ sym (C.⋆IdL _)) (sym (C.⋆IdL _)))
      ∙ C.⋆IdL _)
    PullbackSlicePsh A .Functor.F-seq {x} {y} {z} f g = funExt λ h → Slice≡ C
      ( cong (C._⋆ h .fst) (Pb.pbIntro≡ x
          ( sym (C.⋆Assoc _ _ _)
          ∙ cong (C._⋆ f .fst) (sym (Pb.pbβ₁ y))
          ∙ C.⋆Assoc _ _ _
          ∙ cong (pullbackSliceHom g .fst C.⋆_) (sym (Pb.pbβ₁ x))
          ∙ sym (C.⋆Assoc _ _ _))
          ( sym (Pb.pbβ₂ y)
          ∙ cong (pullbackSliceHom g .fst C.⋆_) (sym (Pb.pbβ₂ x))
          ∙ sym (C.⋆Assoc _ _ _)))
      ∙ C.⋆Assoc _ _ _)

  DependentProducts : Type _
  DependentProducts = ∀ {X m} (p : C [ X , m ]) (A : (C / X) .Category.ob)
    → UniversalElement (C / m) (PullbackSlicePsh p A)

  module _ (exps : SliceExponentials) where
    private
      module C = Category C

    module _ {X Γ : C.ob} (p : C [ X , Γ ]) (Aᴰ : (C / X) .Category.ob) where
      private
        S = Slice C Γ
        module S = Category S
        bpS = SliceBinProducts Γ

        P : S.ob
        P = X , p

        Σ' : S.ob
        Σ' = Aᴰ .fst , Aᴰ .snd C.⋆ p

        p̂ : S [ Σ' , P ]
        p̂ = Aᴰ .snd , refl

        𝟙 : S.ob
        𝟙 = Γ , C.id

        module E₁ = UniversalElementNotation (exps Γ P Σ')
        module E₂ = UniversalElementNotation (exps Γ P P)

        ×P : Functor S S
        ×P = LRPsh→Functor ((S [-, P ]) , λ Z → bpS (Z , P))

        module ×P (Z : S.ob) = BinProductNotation (bpS (Z , P))

        X₁ = E₁.vertex
        X₂ = E₂.vertex

        module X₁P = PullbackNotation (bpS (X₁ , P))

        ⟪_⟫×P : ∀ {Z Y} → S [ Z , Y ] → S [ ×P.vert Z , ×P.vert Y ]
        ⟪ u ⟫×P = ×P .Functor.F-hom u

        post : S [ X₁ , X₂ ]
        post = E₂.intro (E₁.element S.⋆ p̂)

        name : S [ 𝟙 , X₂ ]
        name = E₂.intro (×P.π₂ 𝟙)

        ! : ∀ Z → S [ Z , 𝟙 ]
        ! Z = Z .snd , C.⋆IdR _

        tr : ∀ {Z} (u : S [ Z , X₁ ])
          → ⟪ u S.⋆ post ⟫×P S.⋆ E₂.element
            ≡ (⟪ u ⟫×P S.⋆ E₁.element) S.⋆ p̂
        tr u = cong (S._⋆ E₂.element) (×P .Functor.F-seq _ _)
          ∙ S.⋆Assoc _ _ _
          ∙ cong (⟪ u ⟫×P S.⋆_) E₂.β
          ∙ sym (S.⋆Assoc _ _ _)

        trn : ∀ Z → ⟪ ! Z S.⋆ name ⟫×P S.⋆ E₂.element ≡ ×P.π₂ Z
        trn Z = cong (S._⋆ E₂.element) (×P .Functor.F-seq _ _)
          ∙ S.⋆Assoc _ _ _
          ∙ cong (⟪ ! Z ⟫×P S.⋆_) E₂.β
          ∙ ×P.×β₂ 𝟙

        fib : ∀ {Z} (v : S [ ×P.vert Z , Σ' ]) → v S.⋆ p̂ ≡ ×P.π₂ Z
          → E₁.intro v S.⋆ post ≡ ! Z S.⋆ name
        fib {Z} v e = E₂.extensionality
          (tr (E₁.intro v) ∙ cong (S._⋆ p̂) E₁.β ∙ e ∙ sym (trn Z))

        fib⁻ : ∀ {Z} (u : S [ Z , X₁ ]) → u S.⋆ post ≡ ! Z S.⋆ name
          → (⟪ u ⟫×P S.⋆ E₁.element) S.⋆ p̂ ≡ ×P.π₂ Z
        fib⁻ {Z} u e =
          sym (tr u) ∙ cong (λ w → ⟪ w ⟫×P S.⋆ E₂.element) e ∙ trn Z

        module Π = PullbackNotation (pb (post .fst) (name .fst))

        Πtri : Π.pbπ₁ C.⋆ X₁ .snd ≡ Π.pbπ₂
        Πtri = cong (Π.pbπ₁ C.⋆_) (sym (post .snd))
          ∙ sym (C.⋆Assoc _ _ _)
          ∙ cong (C._⋆ X₂ .snd) Π.pbCommutes
          ∙ C.⋆Assoc _ _ _
          ∙ cong (Π.pbπ₂ C.⋆_) (name .snd)
          ∙ C.⋆IdR _

      ΠSlice : (C / Γ) .Category.ob
      ΠSlice = Π.vert , Π.pbπ₂


      private

        module _ (Z : S.ob) where
          module Q = PullbackNotation (bpS (Z , P))

          module _ (g : (C / X)
              [ pullbackSlice p Z , Aᴰ ]) where
            v : S [ ×P.vert Z , Σ' ]
            v = g .fst
              , sym (C.⋆Assoc _ _ _)
                ∙ cong (C._⋆ p) (g .snd)
                ∙ ×P.π₂ Z .snd

            gen : S [ Z , ΠSlice ]
            gen .fst = Π.pbIntro (E₁.intro v .fst) (Z .snd)
              (cong fst (fib v (Slice≡ C (g .snd))))
            gen .snd = Π.pbβ₂

          module _ (h : S [ Z , ΠSlice ]) where
            uh : S [ Z , X₁ ]
            uh .fst = h .fst C.⋆ Π.pbπ₁
            uh .snd = C.⋆Assoc _ _ _ ∙ cong (h .fst C.⋆_) Πtri ∙ h .snd

            uh-fib : uh S.⋆ post ≡ ! Z S.⋆ name
            uh-fib = Slice≡ C
              ( C.⋆Assoc _ _ _
              ∙ cong (h .fst C.⋆_) Π.pbCommutes
              ∙ sym (C.⋆Assoc _ _ _)
              ∙ cong (C._⋆ name .fst) (h .snd))

            inst : (C / X)
              [ pullbackSlice p Z , Aᴰ ]
            inst .fst = (⟪ uh ⟫×P S.⋆ E₁.element) .fst
            inst .snd = cong fst (fib⁻ uh uh-fib)

            instπ₁ : ⟪ uh ⟫×P .fst C.⋆ X₁P.pbπ₁ ≡ Q.pbπ₁ C.⋆ uh .fst
            instπ₁ = cong fst (×P.×β₁ X₁)

            instπ₂ : ⟪ uh ⟫×P .fst C.⋆ X₁P.pbπ₂ ≡ Q.pbπ₂
            instπ₂ = cong fst (×P.×β₂ X₁)

          inst-gen : ∀ g → inst (gen g) ≡ g
          inst-gen g = Slice≡ C
            ( cong (λ w → (⟪ w ⟫×P S.⋆ E₁.element) .fst) (Slice≡ C Π.pbβ₁)
            ∙ cong fst E₁.β)

          gen-inst : ∀ h → gen (inst h) ≡ h
          gen-inst h = Slice≡ C (Π.pbExtensionality
            ( Π.pbβ₁ ∙ cong fst (E₁.intro≡ (Slice≡ C refl)))
            (Π.pbβ₂ ∙ sym (h .snd)))

        unit : (C / X)
          [ pullbackSlice p ΠSlice , Aᴰ ]
        unit = inst ΠSlice S.id

        weaken-inst : ∀ {Z} (m : S [ Z , ΠSlice ])
          → pullbackSliceHom p m
              ⋆⟨ (C / X) ⟩ unit
            ≡ inst Z m
        weaken-inst {Z} m = Slice≡ C
          ( sym (C.⋆Assoc _ _ _)
          ∙ cong (C._⋆ E₁.element .fst) (X₁P.pbExtensionality
            ( C.⋆Assoc _ _ _
            ∙ cong (wk C.⋆_) (instπ₁ ΠSlice S.id)
            ∙ sym (C.⋆Assoc _ _ _)
            ∙ cong (C._⋆ uh ΠSlice S.id .fst) (Q∀.pbβ₁)
            ∙ C.⋆Assoc _ _ _
            ∙ cong (Q.pbπ₁ Z C.⋆_)
                (sym (C.⋆Assoc _ _ _) ∙ cong (C._⋆ Π.pbπ₁) (C.⋆IdR _))
            ∙ sym (instπ₁ Z m))
            ( C.⋆Assoc _ _ _
            ∙ cong (wk C.⋆_) (instπ₂ ΠSlice S.id)
            ∙ Q∀.pbβ₂
            ∙ sym (instπ₂ Z m))))
          where
          module Q∀ = PullbackNotation (bpS (ΠSlice , P))
          wk = pullbackSliceHom p m .fst

      dependentProduct : UniversalElement
        ((C / Γ))
        (PullbackSlicePsh p Aᴰ)
      dependentProduct .vertex = ΠSlice
      dependentProduct .element = unit
      dependentProduct .universal Z = isoToIsEquiv (iso _ (gen Z)
        (λ g → weaken-inst (gen Z g) ∙ inst-gen Z g)
        (λ m → cong (gen Z) (weaken-inst m) ∙ gen-inst Z m))

  SliceExponentials→DependentProducts : SliceExponentials → DependentProducts
  SliceExponentials→DependentProducts exps p A = dependentProduct exps p A
