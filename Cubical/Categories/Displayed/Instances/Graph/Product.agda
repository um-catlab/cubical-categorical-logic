{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Graph.Product where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Bifunctor
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Profunctor.Relator
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.BinProduct
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.Graph.Base using (Graph)
open import Cubical.Categories.Displayed.Instances.Graph.Fibration
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryL

private
  variable
    ℓC ℓC' ℓE ℓE' ℓD ℓD' ℓS : Level

open BifunctorSep
open Functorᴰ
open UniversalElement

module _ {C : Category ℓC ℓC'} {E : Category ℓE ℓE'} {D : Category ℓD ℓD'}
  (R₁ : C o-[ ℓS ]-* D) (R₂ : E o-[ ℓS ]-* D) where
  private
    module R₁ = Bifunctor R₁
    module R₂ = Bifunctor R₂

    ProductRelatorSep : BifunctorSep ((C ×C E) ^op) D (SET ℓS)
    ProductRelatorSep .Bif-ob (c , e) d =
      (⟨ R₁ ⟅ c , d ⟆b ⟩ × ⟨ R₂ ⟅ e , d ⟆b ⟩)
      , isSet× (str (R₁ ⟅ c , d ⟆b)) (str (R₂ ⟅ e , d ⟆b))
    ProductRelatorSep .Bif-homL (f , h) d (r , s) =
      (R₁ ⟪ f ⟫l) r , (R₂ ⟪ h ⟫l) s
    ProductRelatorSep .Bif-L-id = funExt λ (r , s) →
      ΣPathP (funExt⁻ R₁.Bif-L-id r , funExt⁻ R₂.Bif-L-id s)
    ProductRelatorSep .Bif-L-seq (f , h) (f' , h') = funExt λ (r , s) →
      ΣPathP (funExt⁻ (R₁.Bif-L-seq f f') r , funExt⁻ (R₂.Bif-L-seq h h') s)
    ProductRelatorSep .Bif-homR c g (r , s) = (R₁ ⟪ g ⟫r) r , (R₂ ⟪ g ⟫r) s
    ProductRelatorSep .Bif-R-id = funExt λ (r , s) →
      ΣPathP (funExt⁻ R₁.Bif-R-id r , funExt⁻ R₂.Bif-R-id s)
    ProductRelatorSep .Bif-R-seq g g' = funExt λ (r , s) →
      ΣPathP (funExt⁻ (R₁.Bif-R-seq g g') r , funExt⁻ (R₂.Bif-R-seq g g') s)
    ProductRelatorSep .SepBif-RL-commute (f , h) g = funExt λ (r , s) →
      ΣPathP ( funExt⁻ (Bif-RL-commute R₁ f g) r
             , funExt⁻ (Bif-RL-commute R₂ h g) s)

  ProductRelator : (C ×C E) o-[ ℓS ]-* D
  ProductRelator = mkBifunctorSep ProductRelatorSep

  private
    module Graph₁ = Categoryᴰ (∫Cᴰsl (Graph R₁))
    module Graph₂ = Categoryᴰ (∫Cᴰsl (Graph R₂))
    module Graph× = Categoryᴰ (∫Cᴰsl (Graph ProductRelator))

  ProductComma→CommaProduct :
    Functorⱽ (∫Cᴰsl (Graph R₁) ×ᴰ ∫Cᴰsl (Graph R₂))
      (∫Cᴰsl (Graph ProductRelator))
  ProductComma→CommaProduct .F-obᴰ (a , b) =
    (a .fst , b .fst) , (a .snd , b .snd)
  ProductComma→CommaProduct .F-homᴰ (φ , ψ) =
    (φ .fst , ψ .fst) , λ i → φ .snd i , ψ .snd i
  ProductComma→CommaProduct .F-idᴰ = ∫CᴰslGraph≡ ProductRelator refl refl
  ProductComma→CommaProduct .F-seqᴰ _ _ = ∫CᴰslGraph≡ ProductRelator refl refl

  CommaProduct→ProductComma :
    Functorⱽ (∫Cᴰsl (Graph ProductRelator))
      (∫Cᴰsl (Graph R₁) ×ᴰ ∫Cᴰsl (Graph R₂))
  CommaProduct→ProductComma .F-obᴰ x =
    (x .fst .fst , x .snd .fst) , (x .fst .snd , x .snd .snd)
  CommaProduct→ProductComma .F-homᴰ φ =
    (φ .fst .fst , cong fst (φ .snd)) , (φ .fst .snd , cong snd (φ .snd))
  CommaProduct→ProductComma .F-idᴰ =
    ΣPathP (∫CᴰslGraph≡ R₁ refl refl , ∫CᴰslGraph≡ R₂ refl refl)
  CommaProduct→ProductComma .F-seqᴰ _ _ =
    ΣPathP (∫CᴰslGraph≡ R₁ refl refl , ∫CᴰslGraph≡ R₂ refl refl)

  private
    module _ {d} where
      ob-roundtrip₁ : ∀ (x : Graph×.ob[ d ])
        → ProductComma→CommaProduct .F-obᴰ
            (CommaProduct→ProductComma .F-obᴰ x) ≡ x
      ob-roundtrip₁ x = refl

      ob-roundtrip₂ : ∀ (x : Graph₁.ob[ d ] × Graph₂.ob[ d ])
        → CommaProduct→ProductComma .F-obᴰ
            (ProductComma→CommaProduct .F-obᴰ x) ≡ x
      ob-roundtrip₂ x = refl

    module _ {d d'} {g : D [ d , d' ]} {x y} where
      hom-roundtrip₁ : ∀ (φ : Graph×.Hom[ g ][ x , y ])
        → ProductComma→CommaProduct .F-homᴰ
            (CommaProduct→ProductComma .F-homᴰ φ) ≡ φ
      hom-roundtrip₁ φ = refl

    module _ {d d'} {g : D [ d , d' ]} {x y} where
      hom-roundtrip₂ : ∀ (φ : (∫Cᴰsl (Graph R₁) ×ᴰ ∫Cᴰsl (Graph R₂))
          .Categoryᴰ.Hom[_][_,_] g x y)
        → CommaProduct→ProductComma .F-homᴰ
            (ProductComma→CommaProduct .F-homᴰ φ) ≡ φ
      hom-roundtrip₂ φ = refl

  module _ (ue₁ : ∀ d → UniversalElement C (appR R₁ d))
    (ue₂ : ∀ d → UniversalElement E (appR R₂ d)) where
    private
      module ue₁ d = UniversalElementNotation (ue₁ d)
      module ue₂ d = UniversalElementNotation (ue₂ d)

    ProductRightAdjoint : ∀ d
      → UniversalElement (C ×C E) (appR ProductRelator d)
    ProductRightAdjoint d .vertex = ue₁.vertex d , ue₂.vertex d
    ProductRightAdjoint d .element = ue₁.element d , ue₂.element d
    ProductRightAdjoint d .universal _ = isoToIsEquiv (iso _
      (λ (r , s) → ue₁.intro d r , ue₂.intro d s)
      (λ (r , s) → ΣPathP (ue₁.β d , ue₂.β d))
      (λ (f , h) → ΣPathP (sym (ue₁.η d) , sym (ue₂.η d))))

    _ : ∀ d → Terminalsⱽ∫CᴰslGraph ProductRelator ProductRightAdjoint d .fst
      ≡ ProductComma→CommaProduct .F-obᴰ
        ( Terminalsⱽ∫CᴰslGraph R₁ ue₁ d .fst
        , Terminalsⱽ∫CᴰslGraph R₂ ue₂ d .fst)
    _ = λ d → refl

  module _ (pbs₁ : ∀ {c d d'} (r : ⟨ R₁ ⟅ c , d ⟆b ⟩) (g : D [ d' , d ])
      → UniversalElement C (GraphPullbackPsh R₁ r g))
    (pbs₂ : ∀ {e d d'} (s : ⟨ R₂ ⟅ e , d ⟆b ⟩) (g : D [ d' , d ])
      → UniversalElement E (GraphPullbackPsh R₂ s g)) where
    private
      module pbs₁ {c d d'} r g =
        UniversalElementNotation (pbs₁ {c} {d} {d'} r g)
      module pbs₂ {e d d'} s g =
        UniversalElementNotation (pbs₂ {e} {d} {d'} s g)

    ProductPullback : ∀ {c d d'} (rs : ⟨ ProductRelator ⟅ c , d ⟆b ⟩)
      (g : D [ d' , d ])
      → UniversalElement (C ×C E) (GraphPullbackPsh ProductRelator rs g)
    ProductPullback (r , s) g .vertex = pbs₁.vertex r g , pbs₂.vertex s g
    ProductPullback (r , s) g .element =
      (pbs₁.element r g .fst , pbs₂.element s g .fst)
      , (pbs₁.element r g .snd .fst , pbs₂.element s g .snd .fst)
      , λ i → pbs₁.element r g .snd .snd i , pbs₂.element s g .snd .snd i
    ProductPullback (r , s) g .universal _ = isoToIsEquiv (iso _
      (λ ((k₁ , k₂) , (s₁ , s₂) , sq) →
        pbs₁.intro r g (k₁ , s₁ , cong fst sq)
        , pbs₂.intro s g (k₂ , s₂ , cong snd sq))
      (λ _ → ΣPathP
        ( ΣPathP (cong fst (pbs₁.β r g) , cong fst (pbs₂.β s g))
        , ΣPathPProp
          (λ _ → isSet× (str (R₁ ⟅ _ , _ ⟆b)) (str (R₂ ⟅ _ , _ ⟆b)) _ _)
          (ΣPathP (cong (λ z → z .snd .fst) (pbs₁.β r g)
                  , cong (λ z → z .snd .fst) (pbs₂.β s g)))))
      (λ (f , h) → ΣPathP
        ( pbs₁.intro≡ r g (ΣPathP (refl ,
            ΣPathPProp (λ _ → str (R₁ ⟅ _ , _ ⟆b) _ _) refl))
        , pbs₂.intro≡ s g (ΣPathP (refl ,
            ΣPathPProp (λ _ → str (R₂ ⟅ _ , _ ⟆b) _ _) refl)))))

    _ : ∀ {d d'} (x₁ : Graph₁.ob[ d ]) (x₂ : Graph₂.ob[ d ]) (g : D [ d' , d ])
      → isFibration∫CᴰslGraph ProductRelator ProductPullback
          (ProductComma→CommaProduct .F-obᴰ (x₁ , x₂)) d' g .fst
        ≡ ProductComma→CommaProduct .F-obᴰ
          ( isFibration∫CᴰslGraph R₁ pbs₁ x₁ d' g .fst
          , isFibration∫CᴰslGraph R₂ pbs₂ x₂ d' g .fst)
    _ = λ _ _ _ → refl

