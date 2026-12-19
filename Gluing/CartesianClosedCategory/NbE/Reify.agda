{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.NbE.Reify where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma hiding (_×_)
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation.Base hiding (_⇒_)
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Constructions.Unit
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.CartesianClosed.Base
open import Cubical.Categories.Exponentials.Preservation
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Instances.GenElt.Presheaves
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Quiver
open import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base
open import Cubical.Categories.Instances.Free.CartesianCategory.ProductQuiver
  using (_×_; ↑_; ⊤)
open import
  Cubical.Categories.Instances.Free.CartesianClosedCategory.UncurriedElim

open import Gluing.CartesianClosedCategory.Renamings
open import Gluing.CartesianClosedCategory.NormalForms
open import Gluing.CartesianClosedCategory.NbE.Base
open import Gluing.CartesianClosedCategory.NbE.Neutral

private
  variable ℓQ ℓQ' ℓD : Level

open Functor
open NatTrans

module NerveReify (Q : ×⇒Quiver ℓQ ℓQ')
  (D : CartesianCategory ℓD (ℓ-max ℓQ ℓQ'))
  (F : CartesianFunctor
    (FreeCartesianClosedCategory Q .CartesianClosedCategory.CC)
    (D .CartesianCategory.C))
  (F-⊤ : preservesTerminal' (F .fst)
    (FreeCartesianClosedCategory Q .CartesianClosedCategory.term))
  (F-⇒ : preservesExponentials (FreeCartesianClosedCategory Q) D F)
  where
  open NerveGlue Q D F
  open NerveNeutral Q D F

  private
    module Q = ×⇒Quiver Q
    module FREECCC = CartesianClosedCategory (FreeCartesianClosedCategory Q)
    module D = CartesianCategory D
    ℓ = ℓ-max ℓQ ℓQ'
    R = REN Q
    G = NerveFunctor .fst
    F' = F .fst
    module Motive = CartesianClosedCategoryᴰ NerveMotive
    module GenElt = Categoryᴰ (GENELT (PresheafCategory R ℓ))
    F⊤UE : UniversalElement D.C UnitPsh
    F⊤UE .UniversalElement.vertex = F' ⟅ ⊤ ⟆
    F⊤UE .UniversalElement.element = tt
    F⊤UE .UniversalElement.universal = F-⊤
    module F⊤ = UniversalElementNotation F⊤UE

    ⋆F-id : ∀ {X Y} (f : D.C [ X , F' ⟅ Y ⟆ ]) → f D.⋆ F' ⟪ idₑ ⟫ ≡ f
    ⋆F-id f = cong (f D.⋆_) (F' .F-id) ∙ D.⋆IdR f

  Gl : ∀ A → GenElt.ob[ G ⟅ A ⟆ ]
  Gl = elimOb Q NerveMotive (λ o → Nf[ ↑ o ])

  module _ (A B : Q.obExpr)
    (reflectA : GL.Hom[ idₑ {Γ = A} ][ Ne[ A ] , Gl A ])
    (reifyB : GL.Hom[ idₑ {Γ = B} ][ Gl B , Nf[ B ] ]) where
    private
      GlAB = Gl (A ⇒ B)
      AppDom : Motive.Cᴰ.ob[ (A ⇒ B) × A ]
      AppDom = Motive.bpᴰ GlAB (Gl A) .fst

      appGl : GL.Hom[ eval {Δ = A} {Θ = B} ][ AppDom , Gl B ]
      appGl = Motive.appᴰ {A} {B} {Gl A} {Gl B}

      argElt : ∀ {Γ} → ⟨ GlAB .fst .F-ob Γ ⟩
        → ⟨ AppDom .fst .F-ob (Γ × (↑ A)) ⟩
      argElt {Γ} z = pairElt (A ⇒ B) A GlAB (Gl A) {Γ = Γ × (↑ A)}
        (GlAB .fst .F-hom (wkRen Q {Γ = Γ} A) z)
        (reflectA .fst .N-ob (Γ × (↑ A)) (var (vz Q {Γ = Γ} {A = A})))

      body : ∀ {Γ} → ⟨ GlAB .fst .F-ob Γ ⟩ → Nf Q (Γ × (↑ A)) B
      body {Γ} z = reifyB .fst .N-ob (Γ × (↑ A))
        (appGl .fst .N-ob (Γ × (↑ A)) (argElt z))

      body≡ : ∀ {Γ} (z : ⟨ GlAB .fst .F-ob Γ ⟩)
        → F' ⟪ λ- (⌈_⌉ Q (body z)) ⟫ ≡ GlAB .snd .N-ob Γ z
      body≡ {Γ} z = curryInjective F'
        (λ Γ' → FREECCC.bp (Γ' , A)) (λ X → D.bp (X , F' ⟅ A ⟆))
        (λ Γ' → F .snd Γ' A) (FREECCC.exps A B) (F-⇒ A B)
        {h = F' ⟪ ⟨_,_⟩ (π₁ ⋆ₑ (λ- t)) π₂ ⟫}
        {h' = pairBase (A ⇒ B) A GlAB (Gl A) arg}
        (sym (F' .F-seq _ _) ∙ cong (F' ⟪_⟫) ×β₁ ∙ F' .F-seq _ _)
        (sym (F' .F-seq _ _) ∙ cong (F' ⟪_⟫) ×β₂)
        (sym (eX (A ⇒ B) A GlAB (Gl A) arg)
          ∙ funExt⁻ (GlAB .snd .N-hom (wkRen Q {Γ = Γ} A)) z)
        (sym (eY (A ⇒ B) A GlAB (Gl A) arg)
          ∙ quoteSquare (idₑ {Γ = A}) Ne[ A ] (Gl A) reflectA
              {Γ × (↑ A)} (var (vz Q {Γ = Γ} {A = A}))
          ∙ ⋆F-id _)
        (sym (F' .F-seq _ _) ∙ cong (F' ⟪_⟫) (λβ t)
          ∙ quoteNf≡ B (Gl B) reifyB {Γ × (↑ A)}
              (appGl .fst .N-ob (Γ × (↑ A)) arg)
          ∙ quoteSquare (eval {Δ = A} {Θ = B}) AppDom (Gl B) appGl
              {Γ × (↑ A)} arg)
        where
        t = ⌈_⌉ Q (body z)
        arg = argElt z

      module _ {Δ Γ} (ρ : R [ Δ , Γ ]) (z : ⟨ GlAB .fst .F-ob Γ ⟩) where
        ρ⁺ = extendRenaming Q A ρ

        wkEq : GlAB .fst .F-hom ρ⁺ (GlAB .fst .F-hom (wkRen Q A) z)
          ≡ GlAB .fst .F-hom (wkRen Q A) (GlAB .fst .F-hom ρ z)
        wkEq = sym (funExt⁻ (GlAB .fst .F-seq _ _) z)
          ∙ cong (λ σ → GlAB .fst .F-hom σ z) (weakening-natural Q A ρ)
          ∙ funExt⁻ (GlAB .fst .F-seq _ _) z

        argEq : argElt (GlAB .fst .F-hom ρ z)
          ≡ AppDom .fst .F-hom ρ⁺ (argElt z)
        argEq = sym (pairElt-η (A ⇒ B) A GlAB (Gl A) {Γ = Δ × (↑ A)}
          (AppDom .fst .F-hom ρ⁺ (argElt z))
          {x = GlAB .fst .F-hom (wkRen Q {Γ = Δ} A) (GlAB .fst .F-hom ρ z)}
          {y = reflectA .fst .N-ob (Δ × (↑ A)) (var (vz Q {Γ = Δ} {A = A}))}
          wkEq
          (sym (homNatural (idₑ {Γ = A}) Ne[ A ] (Gl A) reflectA
            {Γ × (↑ A)} (var (vz Q {Γ = Γ} {A = A})) ρ⁺)))

        body-nat : body (GlAB .fst .F-hom ρ z) ≡ renNf Q ρ⁺ (body z)
        body-nat =
          cong (reifyB .fst .N-ob _)
            (cong (appGl .fst .N-ob _) argEq
            ∙ homNatural (eval {Δ = A} {Θ = B}) AppDom (Gl B) appGl
                {Γ × (↑ A)} (argElt z) ρ⁺)
          ∙ homNatural (idₑ {Γ = B}) (Gl B) Nf[ B ] reifyB
              {Γ × (↑ A)} (appGl .fst .N-ob (Γ × (↑ A)) (argElt z)) ρ⁺

    reifyArrow : GL.Hom[ idₑ {Γ = A ⇒ B} ][ Gl (A ⇒ B) , Nf[ A ⇒ B ] ]
    reifyArrow .fst .N-ob _ z = lam (body z)
    reifyArrow .fst .N-hom ρ = funExt λ z → cong lam (body-nat ρ z)
    reifyArrow .snd = makeNatTransPath (funExt λ _ → funExt λ z →
      body≡ z ∙ sym (⋆F-id _))

  reflect : ∀ A → GL.Hom[ idₑ {Γ = A} ][ Ne[ A ] , Gl A ]
  reify : ∀ A → GL.Hom[ idₑ {Γ = A} ][ Gl A , Nf[ A ] ]

  reflect (↑ o) .fst .N-ob _ = ne
  reflect (↑ o) .fst .N-hom ρ = refl
  reflect (↑ o) .snd = makeNatTransPath (funExt λ _ → funExt λ _ →
    sym (⋆F-id _))
  reflect ⊤ = GL.reind (sym (⊤η (idₑ {Γ = ⊤}))) (Motive.termᴰ.introᴰ tt)
  reflect (A × B) = GL.reind (
      cong₂ ⟨_,_⟩
        (⋆ₑIdR (π₁ {Γ = A} {Δ = B}) ∙ sym (⋆ₑIdL π₁))
        (⋆ₑIdR (π₂ {Γ = A} {Δ = B}) ∙ sym (⋆ₑIdL π₂))
      ∙ sym (×η {t = idₑ {Γ = A × B}}))
    (Motive.bpᴰ.introᴰ
      ( fstNe {A} {B} GL.⋆ᴰ reflect A
      , sndNe {A} {B} GL.⋆ᴰ reflect B))
  reflect (A ⇒ B) = GL.reind (cong λ-_ (⋆ₑIdR _
      ∙ cong (_⋆ₑ eval) (cong₂ ⟨_,_⟩
          (sym (⋆ₑIdR (π₁ {Γ = A ⇒ B} {Δ = A}))) (⋆ₑIdR π₂)))
      ∙ sym (λη (idₑ {Γ = A ⇒ B})))
    (Motive.λᴰ {f = (pairArg ⋆ₑ eval) ⋆ₑ idₑ}
      ((arguments GL.⋆ᴰ appNe {A} {B}) GL.⋆ᴰ reflect B))
    where
    pairArg : Expr Q ((A ⇒ B) × A) ((A ⇒ B) × A)
    pairArg = ⟨_,_⟩ (π₁ {Γ = A ⇒ B} {Δ = A}) (π₂ ⋆ₑ idₑ {Γ = A})

    arguments : GL.Hom[ pairArg ][
      (Motive.bpᴰ Ne[ A ⇒ B ] (Gl A) .fst) ,
      (Motive.bpᴰ Ne[ A ⇒ B ] Nf[ A ] .fst) ]
    arguments = Motive.bpᴰ.introᴰ
      (Motive.bpᴰ.πᴰ₁ , Motive.bpᴰ.πᴰ₂ GL.⋆ᴰ reify A)

  reify (↑ o) .fst .N-ob _ n = n
  reify (↑ o) .fst .N-hom ρ = refl
  reify (↑ o) .snd = makeNatTransPath (funExt λ _ → funExt λ _ →
    sym (⋆F-id _))
  reify ⊤ .fst .N-ob _ _ = unit
  reify ⊤ .fst .N-hom ρ = refl
  reify ⊤ .snd = makeNatTransPath (funExt λ _ → funExt λ _ →
    F⊤.extensionality refl)
  reify (A × B) .fst .N-ob Γ z =
    pair (reify A .fst .N-ob Γ (cX A B (Gl A) (Gl B) {Γ} z))
      (reify B .fst .N-ob Γ (cY A B (Gl A) (Gl B) {Γ} z))
  reify (A × B) .fst .N-hom {Γ} ρ = funExt λ z → cong₂ pair
    (funExt⁻ (reify A .fst .N-hom ρ) (cX A B (Gl A) (Gl B) {Γ} z))
    (funExt⁻ (reify B .fst .N-hom ρ) (cY A B (Gl A) (Gl B) {Γ} z))
  reify (A × B) .snd = makeNatTransPath (funExt λ Γ → funExt λ z →
    F⟨×⟩.,p-extensionality A B
      (sym (F' .F-seq _ _) ∙ cong (F' ⟪_⟫) ×β₁
        ∙ quoteNf≡ A (Gl A) (reify A) {Γ} (cX A B (Gl A) (Gl B) {Γ} z)
        ∙ eX A B (Gl A) (Gl B) {Γ} z)
      (sym (F' .F-seq _ _) ∙ cong (F' ⟪_⟫) ×β₂
        ∙ quoteNf≡ B (Gl B) (reify B) {Γ} (cY A B (Gl A) (Gl B) {Γ} z)
        ∙ eY A B (Gl A) (Gl B) {Γ} z)
    ∙ sym (⋆F-id _))
  reify (A ⇒ B) = reifyArrow A B (reflect A) (reify B)

  normalFormInterpretation : Interpᴰ Q NerveMotive
  normalFormInterpretation = interpᴰ (λ o → Nf[ ↑ o ]) λ e →
    GL.reind (⋆ₑIdR _ ∙ ⋆ₑIdL _)
      ((reify (Q.dom e) GL.⋆ᴰ genNe e) GL.⋆ᴰ reflect (Q.cod e))
