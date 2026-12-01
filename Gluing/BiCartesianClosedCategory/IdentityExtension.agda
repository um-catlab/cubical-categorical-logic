{-# OPTIONS --lossy-unification #-}
module Gluing.BiCartesianClosedCategory.IdentityExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Sigma hiding (_×_)
open import Cubical.Data.Sigma using () renaming (_×_ to _Σ×_)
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
open import Cubical.Categories.Displayed.Instances.Codomain.Sets
open import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Forded
  as FreeBiCCC
open import Gluing.BiCartesianClosedCategory.BinaryLogicalRelation

open Functor
open Section

private
  variable
    ℓ ℓQ ℓQ' : Level

module _
  (Q : +×⇒Quiver ℓQ ℓQ')
  (I J : Interpretation Q (SETBiCCC {ℓ}) (SETCodBCCCⱽ {ℓ}))
  (generators :
    LogicalRelationGenerators Q (SETBiCCC {ℓ}) (SETCodBCCCⱽ {ℓ}) I J)
  where

  private
    Left = interpretation Q (SETBiCCC {ℓ}) (SETCodBCCCⱽ {ℓ}) I
    Right = interpretation Q (SETBiCCC {ℓ}) (SETCodBCCCⱽ {ℓ}) J
    LR =
      logicalRelation Q (SETBiCCC {ℓ}) (SETCodBCCCⱽ {ℓ})
        I J generators

    adjust : ∀ {Y : hSet ℓ} {R} {y y' : ⟨ Y ⟩}
      → Fib ℓ {Y = Y} R y → y ≡ y' → Fib ℓ R y'
    adjust (u , p) q = u , p ∙ q

    inlPath : ∀ {ℓa ℓb} {X X' : Type ℓa} {Y Y' : Type ℓb} {a x b y}
      → Path ((X ⊎ Y) Σ× (X' ⊎ Y')) (inl a , inl b) (inl x , inl y)
      → (a , b) ≡ (x , y)
    inlPath e = ΣPathP
      ( lower (⊎Path.encode _ _ (cong fst e))
      , lower (⊎Path.encode _ _ (cong snd e)))

    inrPath : ∀ {ℓa ℓb} {X X' : Type ℓa} {Y Y' : Type ℓb} {a x b y}
      → Path ((X ⊎ Y) Σ× (X' ⊎ Y')) (inr a , inr b) (inr x , inr y)
      → (a , b) ≡ (x , y)
    inrPath e = ΣPathP
      ( lower (⊎Path.encode _ _ (cong fst e))
      , lower (⊎Path.encode _ _ (cong snd e)))

    Pw = pointwise Q (SETBiCCC {ℓ}) (SETCodBCCCⱽ {ℓ}) I J .fst

    LRMotive =
      FreeBiCCC.elimLocalMotive Q
        (pointwise Q (SETBiCCC {ℓ}) (SETCodBCCCⱽ {ℓ}) I J)
        (SETCodBCCCⱽ {ℓ})

    module LRMotive = BiCartesianClosedCategoryᴰ LRMotive
    module Syntax = BiCartesianClosedCategory
      (FreeBiCCC.FreeBiCartesianClosedCategory Q)

  private
    embedClosed : BiCCCExpr Empty.⊥ → BiCCCExpr (Q .+×⇒Quiver.ob)
    embedClosed = recBiCCCExpr λ ()

  closedInterpretation≡ :
    (A : BiCCCExpr Empty.⊥) →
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

  σ₁-act : (A B : BiCCCExpr Empty.⊥)
    (m : ⟨ Pw .F-ob (embedClosed A) ⟩)
    → Pw .F-hom (FreeBiCCC.σ₁' {Q = Q} {Γ = embedClosed A}
        {Δ = embedClosed B}) m
      ≡ (inl (m .fst) , inl (m .snd))
  σ₁-act A B m = refl

  σ₂-act : (A B : BiCCCExpr Empty.⊥)
    (m : ⟨ Pw .F-ob (embedClosed B) ⟩)
    → Pw .F-hom (FreeBiCCC.σ₂' {Q = Q} {Γ = embedClosed A}
        {Δ = embedClosed B}) m
      ≡ (inr (m .fst) , inr (m .snd))
  σ₂-act A B m = refl

  identityExtensionFib :
    (A : BiCCCExpr Empty.⊥) →
    {x : ⟨ Left .fst .F-ob (embedClosed A) ⟩}
    {y : ⟨ Right .fst .F-ob (embedClosed A) ⟩} →
    Fib ℓ (LR .F-obᴰ (embedClosed A)) (x , y) →
    PathP (λ i → closedInterpretation≡ A i) x y

  identityExtension⁻ :
    (A : BiCCCExpr Empty.⊥) →
    (x : ⟨ Left .fst .F-ob (embedClosed A) ⟩)
    (y : ⟨ Right .fst .F-ob (embedClosed A) ⟩) →
    PathP (λ i → closedInterpretation≡ A i) x y →
    Fib ℓ (LR .F-obᴰ (embedClosed A)) (x , y)

  identityExtensionFib (↑ ())
  identityExtensionFib ⊤ {tt*} {tt*} _ = refl
  identityExtensionFib ⊥ {()}
  identityExtensionFib (A × B) ((((r₁ , e₁) , (r₂ , e₂)) , e) , p) =
    ΣPathP
      ( identityExtensionFib A
          (r₁ .fst , e₁ ∙ cong (λ q → q .fst .fst , q .snd .fst) p)
      , identityExtensionFib B
          (r₂ .fst , e₂ ∙ cong (λ q → q .fst .snd , q .snd .snd) (sym e ∙ p)))
  identityExtensionFib (A + B) {inl x} {inl y} (inl r , p) i =
    inl (identityExtensionFib A (r , inlPath (sym (σ₁-act A B _) ∙ p)) i)
  identityExtensionFib (A + B) {inr x} {inr y} (inr r , p) i =
    inr (identityExtensionFib B (r , inrPath (sym (σ₂-act A B _) ∙ p)) i)
  identityExtensionFib (A + B) {inl x} {inl y} (inr r , p) =
    Empty.rec (lower (⊎Path.encode _ _ (cong fst (sym (σ₂-act A B _) ∙ p))))
  identityExtensionFib (A + B) {inr x} {inr y} (inl r , p) =
    Empty.rec (lower (⊎Path.encode _ _ (cong fst (sym (σ₁-act A B _) ∙ p))))
  identityExtensionFib (A + B) {inl x} {inr y} (inl r , p) =
    Empty.rec (lower (⊎Path.encode _ _ (cong snd (sym (σ₁-act A B _) ∙ p))))
  identityExtensionFib (A + B) {inl x} {inr y} (inr r , p) =
    Empty.rec (lower (⊎Path.encode _ _ (cong fst (sym (σ₂-act A B _) ∙ p))))
  identityExtensionFib (A + B) {inr x} {inl y} (inl r , p) =
    Empty.rec (lower (⊎Path.encode _ _ (cong fst (sym (σ₁-act A B _) ∙ p))))
  identityExtensionFib (A + B) {inr x} {inl y} (inr r , p) =
    Empty.rec (lower (⊎Path.encode _ _ (cong snd (sym (σ₂-act A B _) ∙ p))))
  identityExtensionFib (A ⇒ B) {f} {g} (w , p) =
    funExtDep λ {x}{y} q →
      identityExtensionFib B
        (pt ℓ (LR .F-homᴰ (FreeBiCCC.eval' {Q = Q}))
          ((((w , (f , x) , (g , y)) , p)
            , (identityExtension⁻ A x y q .fst , (f , x) , (g , y))
            , identityExtension⁻ A x y q .snd)
          , refl))

  identityExtension :
    (A : BiCCCExpr Empty.⊥) →
    (x : ⟨ Left .fst .F-ob (embedClosed A) ⟩)
    (y : ⟨ Right .fst .F-ob (embedClosed A) ⟩) →
    Fib ℓ (LR .F-obᴰ (embedClosed A)) (x , y) →
    PathP (λ i → closedInterpretation≡ A i) x y
  identityExtension A x y r = identityExtensionFib A r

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
    adjust {Y = Pw .F-ob (embedClosed (A + B))}
      {R = LR .F-obᴰ (embedClosed (A + B))}
      (pt ℓ {X = Pw .F-ob (embedClosed A)}
        {Y = Pw .F-ob (embedClosed (A + B))}
        {h = Pw .F-hom (FreeBiCCC.σ₁' {Q = Q})}
        {P = LR .F-obᴰ (embedClosed A)}
        {Q = LR .F-obᴰ (embedClosed (A + B))}
        (LR .F-homᴰ (FreeBiCCC.σ₁' {Q = Q}))
        (identityExtension⁻ A x y (PathP-inl-inj r) .fst))
      (cong (Pw .F-hom (FreeBiCCC.σ₁' {Q = Q} {Γ = embedClosed A}
          {Δ = embedClosed B}))
        (identityExtension⁻ A x y (PathP-inl-inj r) .snd))
  identityExtension⁻ (A + B) (inr x) (inr y) r =
    adjust {Y = Pw .F-ob (embedClosed (A + B))}
      {R = LR .F-obᴰ (embedClosed (A + B))}
      (pt ℓ {X = Pw .F-ob (embedClosed B)}
        {Y = Pw .F-ob (embedClosed (A + B))}
        {h = Pw .F-hom (FreeBiCCC.σ₂' {Q = Q})}
        {P = LR .F-obᴰ (embedClosed B)}
        {Q = LR .F-obᴰ (embedClosed (A + B))}
        (LR .F-homᴰ (FreeBiCCC.σ₂' {Q = Q}))
        (identityExtension⁻ B x y (PathP-inr-inj r) .fst))
      (cong (Pw .F-hom (FreeBiCCC.σ₂' {Q = Q} {Γ = embedClosed A}
          {Δ = embedClosed B}))
        (identityExtension⁻ B x y (PathP-inr-inj r) .snd))
  identityExtension⁻ (A + B) (inl x) (inr y) r =
    Empty.rec (PathP-inl≢inr r)
  identityExtension⁻ (A + B) (inr x) (inl y) r =
    Empty.rec (PathP-inr≢inl r)
  identityExtension⁻ (A ⇒ B) f g r = lamPt
    where
    Point : LRMotive.Cᴰ.ob[ embedClosed (A ⇒ B) ]
    Point = Σcmp ℓ λ hk → (hk ≡ (f , g)) ,
      isProp→isSet (pointwise Q (SETBiCCC {ℓ}) (SETCodBCCCⱽ {ℓ}) I J
        .fst .F-ob (embedClosed (A ⇒ B)) .snd hk (f , g))

    body : Categoryᴰ.Hom[_][_,_] LRMotive.Cᴰ (FreeBiCCC.eval' {Q = Q})
      (LRMotive.bpᴰ Point (LR .F-obᴰ (embedClosed A)) .fst)
      (LR .F-obᴰ (embedClosed B))
    body = mk ℓ λ ((((pe , ((h , x) , (k , y))) , e₁) , ((rA , _) , e₂)) , e) →
      adjust
        (identityExtension⁻ B (f x) (g y)
          (invEq funExtDepEquiv r
            (identityExtensionFib A
              (rA , e₂ ∙ cong (λ q → q .fst .snd , q .snd .snd) (sym e)))))
        (cong (λ hk → hk .fst x , hk .snd y) (sym (pe .snd) ∙ e₁))

    lamPt = pt ℓ (LRMotive.λᴰ {f = FreeBiCCC.eval' {Q = Q}} body)
      ((f , g) , refl)

  identityExtensionHom :
    (A B : BiCCCExpr Empty.⊥)
      (e : FreeBiCCC.Expr Q (embedClosed A) (embedClosed B))
      (x : ⟨ Left .fst .F-ob (embedClosed A) ⟩)
      (y : ⟨ Right .fst .F-ob (embedClosed A) ⟩) →
    PathP (λ i → closedInterpretation≡ A i) x y →
    PathP (λ i → closedInterpretation≡ B i)
      (Left .fst .F-hom e x) (Right .fst .F-hom e y)
  identityExtensionHom A B e x y p =
    identityExtensionFib B
      (pt ℓ (LR .F-homᴰ e) (identityExtension⁻ A x y p .fst)
        .fst
      , pt ℓ (LR .F-homᴰ e) (identityExtension⁻ A x y p .fst) .snd
        ∙ cong (pointwise Q (SETBiCCC {ℓ}) (SETCodBCCCⱽ {ℓ}) I J .fst .F-hom e)
            (identityExtension⁻ A x y p .snd))
