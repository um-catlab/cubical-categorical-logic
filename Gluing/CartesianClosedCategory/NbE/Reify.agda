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
open import Cubical.Categories.Displayed.Instances.Terminal.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.Codomain.Presheaves
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Cubical.Categories.Instances.Free.CartesianCategory.ProductQuiver
  using (_×_; ↑_)
open import
  Cubical.Categories.Instances.Free.CartesianClosedCategory.UncurriedElim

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
    N = nerve Q
    Motive = NbEMotive Q
    module Motive = CartesianClosedCategoryᴰ Motive
    module GL = ChosenReindNotation
      (reindexChosenReind (CodomainReind (PresheafCategory R ℓ)) N)

  private
    module Cod = Categoryᴰ (Codomain (PresheafCategory R ℓ))

  Gl : ∀ A → Cod.ob[ N ⟅ A ⟆ ]
  Gl = elimOb Q Motive (λ o → Nf[ ↑ o ])

  module _ {A} {P : Cod.ob[ N ⟅ A ⟆ ]}
    (φ : GL.Hom[ idₑ ][ P , Nf[ A ] ]) where
    module _ {Γ} (z : fst (P .fst .F-ob Γ)) where
      nfOf : Nf Q Γ A
      nfOf = φ .fst .N-ob Γ z .snd .fst

      nfOf≡ : ⌈_⌉ Q nfOf ≡ P .snd .N-ob Γ z
      nfOf≡ = φ .fst .N-ob Γ z .snd .snd ∙ ptPsh ℓ φ .fst Γ z .snd
        ∙ ⋆ₑIdR (P .snd .N-ob Γ z)

    nfOf-nat : ∀ {Δ Γ} (ρ : R [ Δ , Γ ]) (z : fst (P .fst .F-ob Γ))
      → nfOf (P .fst .F-hom ρ z) ≡ renNf Q ρ (nfOf z)
    nfOf-nat ρ z = cong (λ w → w .snd .fst) (funExt⁻ (φ .fst .N-hom ρ) z)

  module _ {A B} {f : Expr Q A B} {P : Cod.ob[ N ⟅ A ⟆ ]}
    {P' : Cod.ob[ N ⟅ B ⟆ ]} (φ : GL.Hom[ f ][ P , P' ]) {Γ}
    (z : fst (P .fst .F-ob Γ)) where
    tri≡ : P' .snd .N-ob Γ (φ .fst .N-ob Γ z) ≡ P .snd .N-ob Γ z ⋆ₑ f
    tri≡ = ptPsh ℓ φ .fst Γ z .snd

    hom-nat : ∀ {Δ} (ρ : R [ Δ , Γ ])
      → φ .fst .N-ob Δ (P .fst .F-hom ρ z)
        ≡ P' .fst .F-hom ρ (φ .fst .N-ob Γ z)
    hom-nat ρ = funExt⁻ (φ .fst .N-hom ρ) z

  module _ {A B} (X : Cod.ob[ N ⟅ A ⟆ ]) (Y : Cod.ob[ N ⟅ B ⟆ ]) {Γ} where
    private
      XY = Motive.bpᴰ X Y .fst
    module _ (z : fst (XY .fst .F-ob Γ)) where
      pairBase = z .fst .fst .fst .snd
      cX : fst (X .fst .F-ob Γ)
      cX = z .fst .fst .fst .fst
      cY : fst (Y .fst .F-ob Γ)
      cY = z .fst .snd .fst .fst
      eX : X .snd .N-ob Γ cX ≡ pairBase ⋆ₑ π₁
      eX = z .fst .fst .snd
      eY : Y .snd .N-ob Γ cY ≡ pairBase ⋆ₑ π₂
      eY = z .fst .snd .snd ∙ cong (_⋆ₑ π₂) (sym (z .snd))

    pairElt : (x : fst (X .fst .F-ob Γ)) (y : fst (Y .fst .F-ob Γ))
      → fst (XY .fst .F-ob Γ)
    pairElt x y =
      ( ((x , ⟨ X .snd .N-ob Γ x , Y .snd .N-ob Γ y ⟩) , sym ×β₁)
      , ((y , ⟨ X .snd .N-ob Γ x , Y .snd .N-ob Γ y ⟩) , sym ×β₂))
      , refl

    pairElt-η : (z : fst (XY .fst .F-ob Γ)) {x : fst (X .fst .F-ob Γ)}
      {y : fst (Y .fst .F-ob Γ)} → cX z ≡ x → cY z ≡ y → z ≡ pairElt x y
    pairElt-η z {x} {y} p q = ΣPathPProp (λ _ → isSetExpr _ _)
      (ΣPathP
        ( ΣPathPProp (λ _ → isSetExpr _ _) (ΣPathP (p , b))
        , ΣPathPProp (λ _ → isSetExpr _ _) (ΣPathP (q , sym (z .snd) ∙ b))))
      where
      b : pairBase z ≡ ⟨ X .snd .N-ob Γ x , Y .snd .N-ob Γ y ⟩
      b = ×η
        ∙ cong₂ ⟨_,_⟩ (sym (eX z) ∙ cong (X .snd .N-ob Γ) p)
            (sym (eY z) ∙ cong (Y .snd .N-ob Γ) q)

  module _ {A B} (X : Cod.ob[ N ⟅ A ⟆ ]) (Y : Cod.ob[ N ⟅ B ⟆ ]) {Δ Γ}
    (ρ : R [ Δ , Γ ]) (z : fst (Motive.bpᴰ X Y .fst .fst .F-ob Γ)) where
    cX-nat : cX X Y (Motive.bpᴰ X Y .fst .fst .F-hom ρ z)
      ≡ X .fst .F-hom ρ (cX X Y z)
    cX-nat = refl

    cY-nat : cY X Y (Motive.bpᴰ X Y .fst .fst .F-hom ρ z)
      ≡ Y .fst .F-hom ρ (cY X Y z)
    cY-nat = refl

  reflect : ∀ A → GL.Hom[ idₑ ][ Ne[ A ] , Gl A ]
  reify : ∀ A → GL.Hom[ idₑ ][ Gl A , Nf[ A ] ]

  reflect (↑ o) = mkPsh ℓ {h = N ⟪ idₑ ⟫} {P = Ne[ ↑ o ]}
    {Q = Gl (↑ o)}
    ( (λ Γ z → (z .fst , ne (z .snd .fst) , z .snd .snd)
        , sym (⋆ₑIdR (z .fst)))
    , λ ρ → funExt λ z → ΣPathP (refl
        , ΣPathPProp (λ _ → isSetExpr _ _) refl))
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

  reify (↑ o) = mkPsh ℓ {h = N ⟪ idₑ ⟫} {P = Gl (↑ o)}
    {Q = Nf[ ↑ o ]}
    ( (λ Γ z → (z .fst , z .snd .fst , z .snd .snd) , sym (⋆ₑIdR (z .fst)))
    , λ ρ → funExt λ z → ΣPathP (refl
        , ΣPathPProp (λ _ → isSetExpr _ _) refl))
  reify ⊤ = mkPsh ℓ {h = N ⟪ idₑ ⟫} {P = Gl ⊤}
    {Q = Nf[ ⊤ ]}
    ( (λ Γ z → (z , unit , sym (⊤η _)) , sym (⋆ₑIdR z))
    , λ ρ → funExt λ z → ΣPathP (refl
        , ΣPathPProp (λ _ → isSetExpr _ _) refl))
  reify (A × B) = mkPsh ℓ {h = N ⟪ idₑ ⟫} {P = Gl (A × B)}
    {Q = Nf[ A × B ]}
    ( (λ Γ z → (pairBase {A} {B} (Gl A) (Gl B) z
        , pair (nfOf {A} {Gl A} (reify A) (cX {A} {B} (Gl A) (Gl B) z))
            (nfOf {B} {Gl B} (reify B) (cY {A} {B} (Gl A) (Gl B) z))
        , cong₂ ⟨_,_⟩
            (nfOf≡ {A} {Gl A} (reify A) (cX {A} {B} (Gl A) (Gl B) z)
              ∙ eX {A} {B} (Gl A) (Gl B) z)
            (nfOf≡ {B} {Gl B} (reify B) (cY {A} {B} (Gl A) (Gl B) z)
              ∙ eY {A} {B} (Gl A) (Gl B) z)
          ∙ sym ×η)
        , sym (⋆ₑIdR (pairBase {A} {B} (Gl A) (Gl B) z)))
    , λ ρ → funExt λ z → ΣPathP (funExt⁻ (Gl (A × B) .snd .N-hom ρ) z
        , ΣPathPProp (λ _ → isSetExpr _ _)
            (cong₂ pair
              ( cong (nfOf {A} {Gl A} (reify A))
                  (cX-nat {A} {B} (Gl A) (Gl B) ρ z)
              ∙ nfOf-nat {A} {Gl A} (reify A) ρ (cX {A} {B} (Gl A) (Gl B) z))
              ( cong (nfOf {B} {Gl B} (reify B))
                  (cY-nat {A} {B} (Gl A) (Gl B) ρ z)
              ∙ nfOf-nat {B} {Gl B} (reify B) ρ
                  (cY {A} {B} (Gl A) (Gl B) z)))))
  reify (A ⇒ B) = mkPsh ℓ {h = N ⟪ idₑ ⟫} {P = Gl (A ⇒ B)}
    {Q = Nf[ A ⇒ B ]}
    ( (λ Γ z → (GlAB .snd .N-ob Γ z
        , lam (nfOf {B} {Gl B} (reify B)
            (appGl .fst .N-ob (Γ × (↑ A)) (argElt z)))
        , body≡ z)
        , sym (⋆ₑIdR (GlAB .snd .N-ob Γ z)))
    , λ ρ → funExt λ z → ΣPathP (refl
        , ΣPathPProp (λ _ → isSetExpr _ _) (cong lam (nat ρ z))))
    where
    GlAB = Gl (A ⇒ B)
    AppDom = Motive.bpᴰ GlAB (Gl A) .fst
    appGl : GL.Hom[ eval ][ AppDom , Gl B ]
    appGl = Motive.appᴰ {A} {B} {Gl A} {Gl B}
    module _ {Γ} where
      varElt : fst (Ne[ A ] .fst .F-ob (Γ × (↑ A)))
      varElt = π₂ , var (vz Q) , refl
      varGl : fst (Gl A .fst .F-ob (Γ × (↑ A)))
      varGl = reflect A .fst .N-ob (Γ × (↑ A)) varElt
      module _ (z : fst (GlAB .fst .F-ob Γ)) where
        wkElt : fst (GlAB .fst .F-ob (Γ × (↑ A)))
        wkElt = GlAB .fst .F-hom (wkRen Q A) z
        argElt : fst (AppDom .fst .F-ob (Γ × (↑ A)))
        argElt = pairElt {A ⇒ B} {A} GlAB (Gl A) wkElt varGl
        body≡ : λ- (⌈_⌉ Q
          (nfOf {B} {Gl B} (reify B) (appGl .fst .N-ob (Γ × (↑ A)) argElt)))
          ≡ GlAB .snd .N-ob Γ z
        body≡ = cong λ-_
            ( nfOf≡ {B} {Gl B} (reify B) (appGl .fst .N-ob (Γ × (↑ A)) argElt)
            ∙ tri≡ {f = eval} {P = AppDom} {P' = Gl B} appGl argElt
            ∙ cong (_⋆ₑ eval) (cong₂ ⟨_,_⟩
                (funExt⁻ (GlAB .snd .N-hom (wkRen Q A)) z)
                (tri≡ {f = idₑ} {P = Ne[ A ]} {P' = Gl A}
                  (reflect A) varElt
                  ∙ ⋆ₑIdR _)))
          ∙ sym (λη (GlAB .snd .N-ob Γ z))
    module _ {Δ Γ} (ρ : R [ Δ , Γ ]) where
      private
        ρ⁺ = extendRenaming Q A ρ
      varEq : Ne[ A ] .fst .F-hom ρ⁺ (varElt {Γ}) ≡ varElt {Δ}
      varEq = ΣPathP (×β₂ , ΣPathPProp (λ _ → isSetExpr _ _)
        (cong var (ren-extend-vz Q A ρ)))
      varGlEq : Gl A .fst .F-hom ρ⁺ (varGl {Γ}) ≡ varGl {Δ}
      varGlEq = sym (hom-nat {f = idₑ} {P = Ne[ A ]} {P' = Gl A}
          (reflect A) (varElt {Γ}) ρ⁺)
        ∙ cong (reflect A .fst .N-ob (Δ × (↑ A))) varEq
      module _ (z : fst (GlAB .fst .F-ob Γ)) where
        wkEq : GlAB .fst .F-hom ρ⁺ (wkElt z) ≡ wkElt (GlAB .fst .F-hom ρ z)
        wkEq = sym (funExt⁻ (GlAB .fst .F-seq _ _) z)
          ∙ cong (λ σ → GlAB .fst .F-hom σ z) (weakening-natural Q A ρ)
          ∙ funExt⁻ (GlAB .fst .F-seq _ _) z
        argEq : argElt (GlAB .fst .F-hom ρ z)
          ≡ AppDom .fst .F-hom ρ⁺ (argElt z)
        argEq = sym (pairElt-η {A ⇒ B} {A} GlAB (Gl A)
          (AppDom .fst .F-hom ρ⁺ (argElt z)) wkEq varGlEq)
        bnat₁ : appGl .fst .N-ob (Δ × (↑ A)) (AppDom .fst .F-hom ρ⁺ (argElt z))
          ≡ Gl B .fst .F-hom ρ⁺ (appGl .fst .N-ob (Γ × (↑ A)) (argElt z))
        bnat₁ = hom-nat {f = eval} {P = AppDom} {P' = Gl B}
          appGl (argElt z) ρ⁺
        nat : nfOf {B} {Gl B} (reify B)
            (appGl .fst .N-ob (Δ × (↑ A)) (argElt (GlAB .fst .F-hom ρ z)))
          ≡ renNf Q ρ⁺
            (nfOf {B} {Gl B} (reify B)
              (appGl .fst .N-ob (Γ × (↑ A)) (argElt z)))
        nat = cong (nfOf {B} {Gl B} (reify B))
            (cong (appGl .fst .N-ob (Δ × (↑ A))) argEq ∙ bnat₁)
          ∙ nfOf-nat {B} {Gl B} (reify B) ρ⁺
              (appGl .fst .N-ob (Γ × (↑ A)) (argElt z))
