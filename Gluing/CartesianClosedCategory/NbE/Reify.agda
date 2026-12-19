{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.NbE.Reify where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Data.Sigma hiding (_×_)
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation.Base hiding (_⇒_)
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.GenElt.Presheaves
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Cubical.Categories.Instances.Free.CartesianCategory.ProductQuiver
  using (_×_; ↑_)
open import
  Cubical.Categories.Instances.Free.CartesianClosedCategory.UncurriedElim

open import Gluing.Conservativity using (nerve)
open import Gluing.CartesianClosedCategory.Renamings
open import Gluing.CartesianClosedCategory.NormalForms
open import Gluing.CartesianClosedCategory.NbE.Base
open import Gluing.CartesianClosedCategory.NbE.Neutral

private
  variable ℓQ ℓQ' : Level

open Functor
open NatTrans

module _ (Q : ×⇒Quiver ℓQ ℓQ') where
  open NfPresheaf Q
  open NePresheaf Q

  private
    module Q = ×⇒Quiver Q
    ℓ = ℓ-max ℓQ ℓQ'
    R = REN Q
    N = nerve (RenamingTerm Q)
    module Motive = CartesianClosedCategoryᴰ (NbEMotive Q)
    module GL = ChosenReindNotation
      (reindexChosenReind (GENELTReind (PresheafCategory R ℓ)) N)
    module GenElt = Categoryᴰ (GENELT (PresheafCategory R ℓ))

  Gl : ∀ A → GenElt.ob[ N ⟅ A ⟆ ]
  Gl = elimOb Q (NbEMotive Q) (λ o → Nf[ ↑ o ])

  module _ {A B} (f : Expr Q A B) (P : GenElt.ob[ N ⟅ A ⟆ ])
    (P' : GenElt.ob[ N ⟅ B ⟆ ]) (φ : GL.Hom[ f ][ P , P' ]) {Γ}
    (z : fst (P .fst .F-ob Γ)) where
    quoteSquare : P' .snd .N-ob Γ (φ .fst .N-ob Γ z) ≡ P .snd .N-ob Γ z ⋆ₑ f
    quoteSquare i = φ .snd i .N-ob Γ z

    homNatural : ∀ {Δ} (ρ : R [ Δ , Γ ])
      → φ .fst .N-ob Δ (P .fst .F-hom ρ z)
        ≡ P' .fst .F-hom ρ (φ .fst .N-ob Γ z)
    homNatural ρ = funExt⁻ (φ .fst .N-hom ρ) z

  module _ (A : Q.obExpr) (φ : GL.Hom[ idₑ ][ Gl A , Nf[ A ] ]) {Γ}
    (z : fst (Gl A .fst .F-ob Γ)) where
    quoteNf≡ : ⌈_⌉ Q (φ .fst .N-ob Γ z) ≡ Gl A .snd .N-ob Γ z
    quoteNf≡ = quoteSquare idₑ (Gl A) Nf[ A ] φ z ∙ ⋆ₑIdR _

  module _ (A B : Q.obExpr) (X : GenElt.ob[ N ⟅ A ⟆ ])
    (Y : GenElt.ob[ N ⟅ B ⟆ ]) {Γ} where
    private
      XY = Motive.bpᴰ X Y .fst

    pairElt : (x : fst (X .fst .F-ob Γ)) (y : fst (Y .fst .F-ob Γ))
      → fst (XY .fst .F-ob Γ)
    pairElt x y =
      ( ((x , ⟨ X .snd .N-ob Γ x , Y .snd .N-ob Γ y ⟩) , sym ×β₁)
      , ((y , ⟨ X .snd .N-ob Γ x , Y .snd .N-ob Γ y ⟩) , sym ×β₂))
      , refl

    pairElt-η : (z : fst (XY .fst .F-ob Γ)) {x : fst (X .fst .F-ob Γ)}
      {y : fst (Y .fst .F-ob Γ)}
      → cX Q A B X Y z ≡ x → cY Q A B X Y z ≡ y → z ≡ pairElt x y
    pairElt-η z {x} {y} p q = ΣPathPProp (λ _ → isSetExpr _ _)
      (ΣPathP
        ( ΣPathPProp (λ _ → isSetExpr _ _) (ΣPathP (p , b))
        , ΣPathPProp (λ _ → isSetExpr _ _) (ΣPathP (q , sym (z .snd) ∙ b))))
      where
      b : pairBase Q A B X Y z ≡ ⟨ X .snd .N-ob Γ x , Y .snd .N-ob Γ y ⟩
      b = ×η
        ∙ cong₂ ⟨_,_⟩ (sym (eX Q A B X Y z) ∙ cong (X .snd .N-ob Γ) p)
            (sym (eY Q A B X Y z) ∙ cong (Y .snd .N-ob Γ) q)

  module _ (A B : Q.obExpr)
    (reflectA : GL.Hom[ idₑ ][ Ne[ A ] , Gl A ])
    (reifyB : GL.Hom[ idₑ ][ Gl B , Nf[ B ] ]) where
    private
      GlAB = Gl (A ⇒ B)
      AppDom = Motive.bpᴰ GlAB (Gl A) .fst

      appGl : GL.Hom[ eval ][ AppDom , Gl B ]
      appGl = Motive.appᴰ {A} {B} {Gl A} {Gl B}

      argElt : ∀ {Γ} → fst (GlAB .fst .F-ob Γ)
        → fst (AppDom .fst .F-ob (Γ × (↑ A)))
      argElt z = pairElt (A ⇒ B) A GlAB (Gl A)
        (GlAB .fst .F-hom (wkRen Q A) z)
        (reflectA .fst .N-ob _ (var (vz Q)))

      body : ∀ {Γ} → fst (GlAB .fst .F-ob Γ) → Nf Q (Γ × (↑ A)) B
      body z = reifyB .fst .N-ob _ (appGl .fst .N-ob _ (argElt z))

      body≡ : ∀ {Γ} (z : fst (GlAB .fst .F-ob Γ))
        → λ- (⌈_⌉ Q (body z)) ≡ GlAB .snd .N-ob Γ z
      body≡ z = cong λ-_
          ( quoteNf≡ B reifyB (appGl .fst .N-ob _ (argElt z))
          ∙ quoteSquare eval AppDom (Gl B) appGl (argElt z)
          ∙ cong (_⋆ₑ eval) (cong₂ ⟨_,_⟩
              (funExt⁻ (GlAB .snd .N-hom (wkRen Q A)) z)
              (quoteSquare idₑ Ne[ A ] (Gl A) reflectA (var (vz Q))
                ∙ ⋆ₑIdR _)))
        ∙ sym (λη (GlAB .snd .N-ob _ z))

      module _ {Δ Γ} (ρ : R [ Δ , Γ ]) (z : fst (GlAB .fst .F-ob Γ)) where
        ρ⁺ = extendRenaming Q A ρ

        wkEq : GlAB .fst .F-hom ρ⁺ (GlAB .fst .F-hom (wkRen Q A) z)
          ≡ GlAB .fst .F-hom (wkRen Q A) (GlAB .fst .F-hom ρ z)
        wkEq = sym (funExt⁻ (GlAB .fst .F-seq _ _) z)
          ∙ cong (λ σ → GlAB .fst .F-hom σ z) (weakening-natural Q A ρ)
          ∙ funExt⁻ (GlAB .fst .F-seq _ _) z

        argEq : argElt (GlAB .fst .F-hom ρ z)
          ≡ AppDom .fst .F-hom ρ⁺ (argElt z)
        argEq = sym (pairElt-η (A ⇒ B) A GlAB (Gl A)
          (AppDom .fst .F-hom ρ⁺ (argElt z)) wkEq
          (sym (homNatural idₑ Ne[ A ] (Gl A) reflectA (var (vz Q)) ρ⁺)))

        body-nat : body (GlAB .fst .F-hom ρ z) ≡ renNf Q ρ⁺ (body z)
        body-nat =
          cong (reifyB .fst .N-ob _)
            (cong (appGl .fst .N-ob _) argEq
            ∙ homNatural eval AppDom (Gl B) appGl (argElt z) ρ⁺)
          ∙ homNatural idₑ (Gl B) Nf[ B ] reifyB
              (appGl .fst .N-ob _ (argElt z)) ρ⁺

    reifyArrow : GL.Hom[ idₑ ][ Gl (A ⇒ B) , Nf[ A ⇒ B ] ]
    reifyArrow .fst .N-ob _ z = lam (body z)
    reifyArrow .fst .N-hom ρ = funExt λ z → cong lam (body-nat ρ z)
    reifyArrow .snd = makeNatTransPath (funExt λ _ → funExt λ z →
      body≡ z ∙ sym (⋆ₑIdR _))

  reflect : ∀ A → GL.Hom[ idₑ ][ Ne[ A ] , Gl A ]
  reify : ∀ A → GL.Hom[ idₑ ][ Gl A , Nf[ A ] ]

  reflect (↑ o) .fst .N-ob _ = ne
  reflect (↑ o) .fst .N-hom ρ = refl
  reflect (↑ o) .snd =
    makeNatTransPath (funExt λ _ → funExt λ n → sym (⋆ₑIdR _))
  reflect ⊤ = GL.reind⟨ sym (⊤η idₑ) ⟩ (Motive.termᴰ.introᴰ tt)
  reflect (A × B) = GL.reind⟨ cong₂ ⟨_,_⟩ (⋆ₑIdR _ ∙ sym (⋆ₑIdL _))
      (⋆ₑIdR _ ∙ sym (⋆ₑIdL _)) ∙ sym ×η ⟩
    (Motive.bpᴰ.introᴰ
      (fstNe Q GL.⋆ᴰ reflect A , sndNe Q GL.⋆ᴰ reflect B))
  reflect (A ⇒ B) = GL.reind⟨ cong λ-_ (⋆ₑIdR _
      ∙ cong (_⋆ₑ eval) (cong₂ ⟨_,_⟩ (sym (⋆ₑIdR π₁)) (⋆ₑIdR π₂)))
      ∙ sym (λη idₑ) ⟩
    (Motive.λᴰ ((Motive.bpᴰ.introᴰ
      (Motive.bpᴰ.πᴰ₁ , Motive.bpᴰ.πᴰ₂ GL.⋆ᴰ reify A)
      GL.⋆ᴰ appNe Q) GL.⋆ᴰ reflect B))

  reify (↑ o) .fst .N-ob _ n = n
  reify (↑ o) .fst .N-hom ρ = refl
  reify (↑ o) .snd =
    makeNatTransPath (funExt λ _ → funExt λ n → sym (⋆ₑIdR _))
  reify ⊤ .fst .N-ob _ _ = unit
  reify ⊤ .fst .N-hom ρ = refl
  reify ⊤ .snd = makeNatTransPath (funExt λ _ → funExt λ z →
    sym (⊤η z) ∙ sym (⋆ₑIdR z))
  reify (A × B) .fst .N-ob _ z =
    pair (reify A .fst .N-ob _ (cX Q A B (Gl A) (Gl B) z))
      (reify B .fst .N-ob _ (cY Q A B (Gl A) (Gl B) z))
  reify (A × B) .fst .N-hom ρ = funExt λ z → cong₂ pair
    (funExt⁻ (reify A .fst .N-hom ρ) (cX Q A B (Gl A) (Gl B) z))
    (funExt⁻ (reify B .fst .N-hom ρ) (cY Q A B (Gl A) (Gl B) z))
  reify (A × B) .snd = makeNatTransPath (funExt λ _ → funExt λ z →
    cong₂ ⟨_,_⟩
      (quoteNf≡ A (reify A) (cX Q A B (Gl A) (Gl B) z)
        ∙ eX Q A B (Gl A) (Gl B) z)
      (quoteNf≡ B (reify B) (cY Q A B (Gl A) (Gl B) z)
        ∙ eY Q A B (Gl A) (Gl B) z)
    ∙ sym ×η
    ∙ sym (⋆ₑIdR _))
  reify (A ⇒ B) = reifyArrow A B (reflect A) (reify B)
