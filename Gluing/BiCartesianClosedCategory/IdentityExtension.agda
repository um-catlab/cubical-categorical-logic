{-# OPTIONS --lossy-unification #-}
module Gluing.BiCartesianClosedCategory.IdentityExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Sigma hiding (_×_)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Sum
open import Cubical.Data.Sum.Properties
open import Cubical.Data.Sum.More
open import Cubical.Data.Unit

open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Limits.BiCartesianClosed.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Limits.BiCartesianClosedV
import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties as UUP
open import Cubical.Categories.Displayed.Instances.GenElt.Sets
open import Cubical.Data.Quiver.Base using (QuiverOver)
import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Base as
  FreeBiCCC
open FreeBiCCC using (↑_; ⊤; ⊥; _×_; _+_; _⇒_)
open import Gluing.BiCartesianClosedCategory.BinaryLogicalRelation

open Functor
open Section

private
  variable
    ℓ ℓQ : Level

module _
  (Base : Type ℓQ) (Q : QuiverOver (FreeBiCCC.Ob Base) ℓQ)
  (I J : Interpretation Base Q (SETBiCCC {ℓ}) (SETGenEltBCCCⱽ {ℓ}))
  (generators :
    LogicalRelationGenerators Base Q (SETBiCCC {ℓ}) (SETGenEltBCCCⱽ {ℓ}) I J)
  where

  private
    Left = interpretation Base Q (SETBiCCC {ℓ}) (SETGenEltBCCCⱽ {ℓ}) I
    Right = interpretation Base Q (SETBiCCC {ℓ}) (SETGenEltBCCCⱽ {ℓ}) J
    LR =
      logicalRelation Base Q (SETBiCCC {ℓ}) (SETGenEltBCCCⱽ {ℓ})
        I J generators

    inlPath : ∀ {ℓa ℓb} {X X' : Type ℓa} {Y Y' : Type ℓb} {a x b y}
      → Path (Σ (X ⊎ Y) λ _ → X' ⊎ Y') (inl a , inl b) (inl x , inl y)
      → (a , b) ≡ (x , y)
    inlPath e = ΣPathP
      ( lower (⊎Path.encode _ _ (cong fst e))
      , lower (⊎Path.encode _ _ (cong snd e)))

    inrPath : ∀ {ℓa ℓb} {X X' : Type ℓa} {Y Y' : Type ℓb} {a x b y}
      → Path (Σ (X ⊎ Y) λ _ → X' ⊎ Y') (inr a , inr b) (inr x , inr y)
      → (a , b) ≡ (x , y)
    inrPath e = ΣPathP
      ( lower (⊎Path.encode _ _ (cong fst e))
      , lower (⊎Path.encode _ _ (cong snd e)))

    Pw = pointwise Base Q (SETBiCCC {ℓ}) (SETGenEltBCCCⱽ {ℓ}) I J .fst

    LRMotive =
      FreeBiCCC.elimLocalMotive Base Q
        (pointwise Base Q (SETBiCCC {ℓ}) (SETGenEltBCCCⱽ {ℓ}) I J)
        (SETGenEltBCCCⱽ {ℓ})

    module LRMotive = BiCartesianClosedCategoryᴰ LRMotive
    module Syntax = BiCartesianClosedCategory
      (FreeBiCCC.FreeBiCartesianClosedCategory Base Q)

  private
    embedClosed : FreeBiCCC.Ob Empty.⊥ → FreeBiCCC.Ob Base
    embedClosed = FreeBiCCC.mapOb λ ()

  closedInterpretation≡ :
    (A : FreeBiCCC.Ob Empty.⊥) →
    ⟨ Left .fst .F-ob (embedClosed A) ⟩ ≡
    ⟨ Right .fst .F-ob (embedClosed A) ⟩
  closedInterpretation≡ (↑ ())
  closedInterpretation≡ (A × B) i =
    Σ (closedInterpretation≡ A i)
      (λ _ → closedInterpretation≡ B i)
  closedInterpretation≡ (A + B) i =
    closedInterpretation≡ A i ⊎ closedInterpretation≡ B i
  closedInterpretation≡ (A ⇒ B) i =
    closedInterpretation≡ A i → closedInterpretation≡ B i
  closedInterpretation≡ ⊥ = refl
  closedInterpretation≡ ⊤ = refl

  identityExtension :
    (A : FreeBiCCC.Ob Empty.⊥) →
    (x : ⟨ Left .fst .F-ob (embedClosed A) ⟩)
    (y : ⟨ Right .fst .F-ob (embedClosed A) ⟩) →
    fiber (LR .F-obᴰ (embedClosed A) .snd) (x , y) →
    PathP (λ i → closedInterpretation≡ A i) x y

  identityExtension⁻ :
    (A : FreeBiCCC.Ob Empty.⊥) →
    (x : ⟨ Left .fst .F-ob (embedClosed A) ⟩)
    (y : ⟨ Right .fst .F-ob (embedClosed A) ⟩) →
    PathP (λ i → closedInterpretation≡ A i) x y →
    fiber (LR .F-obᴰ (embedClosed A) .snd) (x , y)

  identityExtension (↑ ())
  identityExtension ⊤ tt* tt* _ = refl
  identityExtension ⊥ ()
  identityExtension (A × B) _ _ ((((r₁ , e₁) , (r₂ , e₂)) , e) , p) =
    ΣPathP
      ( identityExtension A _ _
          (r₁ .fst , e₁ ∙ cong (λ q → q .fst .fst , q .snd .fst) p)
      , identityExtension B _ _
          (r₂ .fst , e₂ ∙ cong (λ q → q .fst .snd , q .snd .snd) (sym e ∙ p)))
  identityExtension (A + B) (inl x) (inl y) (inl r , p) i =
    inl (identityExtension A x y (r , inlPath p) i)
  identityExtension (A + B) (inr x) (inr y) (inr r , p) i =
    inr (identityExtension B x y (r , inrPath p) i)
  identityExtension (A + B) (inl x) (inl y) (inr r , p) =
    Empty.rec (lower (⊎Path.encode _ _ (cong fst p)))
  identityExtension (A + B) (inr x) (inr y) (inl r , p) =
    Empty.rec (lower (⊎Path.encode _ _ (cong fst p)))
  identityExtension (A + B) (inl x) (inr y) (inl r , p) =
    Empty.rec (lower (⊎Path.encode _ _ (cong snd p)))
  identityExtension (A + B) (inl x) (inr y) (inr r , p) =
    Empty.rec (lower (⊎Path.encode _ _ (cong fst p)))
  identityExtension (A + B) (inr x) (inl y) (inl r , p) =
    Empty.rec (lower (⊎Path.encode _ _ (cong fst p)))
  identityExtension (A + B) (inr x) (inl y) (inr r , p) =
    Empty.rec (lower (⊎Path.encode _ _ (cong snd p)))
  identityExtension (A ⇒ B) f g (w , p) =
    funExtDep λ {x}{y} q →
      identityExtension B _ _
        (mapFiber (LR .F-homᴰ (FreeBiCCC.eval))
          (((((w , (f , x) , (g , y)) , p)
            , (identityExtension⁻ A x y q .fst , (f , x) , (g , y))
            , identityExtension⁻ A x y q .snd)
          , refl) , refl))

  identityExtension⁻ (↑ ())
  identityExtension⁻ ⊤ tt* tt* _ = _ , refl
  identityExtension⁻ ⊥ ()
  identityExtension⁻ (A × B) (x , y) (x' , y') r =
    (( ((identityExtension⁻ A x x' (PathPΣ.fst r) .fst , (x , y) , (x' , y'))
        , identityExtension⁻ A x x' (PathPΣ.fst r) .snd)
     , ((identityExtension⁻ B y y' (λ i → r i .snd) .fst , (x , y) , (x' , y'))
        , identityExtension⁻ B y y' (λ i → r i .snd) .snd))
     , refl)
    , refl
  identityExtension⁻ (A + B) (inl x) (inl y) r =
    mapFiber (LR .F-homᴰ (FreeBiCCC.ι₁))
      (identityExtension⁻ A x y (PathP-inl-inj r))
  identityExtension⁻ (A + B) (inr x) (inr y) r =
    mapFiber (LR .F-homᴰ (FreeBiCCC.ι₂))
      (identityExtension⁻ B x y (PathP-inr-inj r))
  identityExtension⁻ (A + B) (inl x) (inr y) r =
    Empty.rec (PathP-inl≢inr r)
  identityExtension⁻ (A + B) (inr x) (inl y) r =
    Empty.rec (PathP-inr≢inl r)
  identityExtension⁻ (A ⇒ B) f g r =
    mapFiber (LRMotive.λᴰ {f = FreeBiCCC.eval} body) (tt* , refl)
    where
    Point : LRMotive.Cᴰ.ob[ embedClosed (A ⇒ B) ]
    Point = (Unit* , isSetUnit*) , λ _ → (f , g)

    body : Categoryᴰ.Hom[_][_,_] LRMotive.Cᴰ (FreeBiCCC.eval)
      (LRMotive.bpᴰ Point (LR .F-obᴰ (embedClosed A)) .fst)
      (LR .F-obᴰ (embedClosed B))
    body = (λ z → bodyFiber z .fst) , funExt λ z → bodyFiber z .snd
      where
      bodyFiber : ∀ z → fiber (LR .F-obᴰ (embedClosed B) .snd)
        (Pw .F-hom (FreeBiCCC.eval)
          (LRMotive.bpᴰ Point (LR .F-obᴰ (embedClosed A)) .fst .snd z))
      bodyFiber ((((_ , ((h , x) , (k , y))) , e₁) , ((rA , _) , e₂)) , e) =
        ie .fst , ie .snd ∙ cong (λ hk → hk .fst x , hk .snd y) e₁
        where
        ie = identityExtension⁻ B (f x) (g y)
          (invEq funExtDepEquiv r
            (identityExtension A _ _
              (rA , e₂ ∙ cong (λ q → q .fst .snd , q .snd .snd) (sym e))))

  identityExtensionHom :
    (A B : FreeBiCCC.Ob Empty.⊥)
      (e : FreeBiCCC.Hom Base Q (embedClosed A) (embedClosed B))
      (x : ⟨ Left .fst .F-ob (embedClosed A) ⟩)
      (y : ⟨ Right .fst .F-ob (embedClosed A) ⟩) →
    PathP (λ i → closedInterpretation≡ A i) x y →
    PathP (λ i → closedInterpretation≡ B i)
      (Left .fst .F-hom e x) (Right .fst .F-hom e y)
  identityExtensionHom A B e x y p =
    identityExtension B _ _
      (mapFiber (LR .F-homᴰ e) (identityExtension⁻ A x y p))
