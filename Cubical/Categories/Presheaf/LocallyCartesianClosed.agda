{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Presheaf.LocallyCartesianClosed where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Exponentials.Small
open import Cubical.Categories.Presheaf.Constructions.Exponential
open import Cubical.Categories.Limits.Pullback.Alt
  using (Pullback; Pullbacks; Slice)
open import Cubical.Categories.Limits.LocallyCartesianClosed.Base
open import Cubical.Categories.Displayed.Instances.Terminal.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base

private
  variable
    ℓC ℓC' : Level

open Functor
open NatTrans
open UniversalElement

module _ {C : Category ℓC ℓC'} (ℓ : Level) where
  module _ {P : Presheaf C ℓ} (Pᴰ : Presheafᴰ P (Unitᴰ C) ℓ) where
    private
      module P = PresheafNotation P
      module Pᴰ = PresheafᴰNotation (Unitᴰ C) P Pᴰ

    ∫ᴾ : Presheaf C ℓ
    ∫ᴾ .F-ob x .fst = Σ[ p ∈ P.p[ x ] ] Pᴰ.p[ p ][ tt ]
    ∫ᴾ .F-ob x .snd = isSetΣ P.isSetPsh (λ _ → Pᴰ.isSetPshᴰ)
    ∫ᴾ .F-hom f (p , pᴰ) = (f P.⋆ p) , (tt Pᴰ.⋆ᴰ pᴰ)
    ∫ᴾ .F-id = funExt λ _ → Pᴰ.⋆IdLᴰ _
    ∫ᴾ .F-seq _ _ = funExt λ _ → Pᴰ.⋆Assocᴰ tt tt _

    πᴾ : NatTrans ∫ᴾ P
    πᴾ .N-ob x = fst
    πᴾ .N-hom f = refl

module _ (C : Category ℓC ℓC') (ℓS : Level) where
  private
    module PSH = Category (PresheafCategory C ℓS)

  module _ {L M R : Presheaf C ℓS} (f : PSH.Hom[ L , M ])
    (g : PSH.Hom[ R , M ]) where
    private
      module L = PresheafNotation L
      module M = PresheafNotation M
      module R = PresheafNotation R

    PullbackPsh : Presheaf C ℓS
    PullbackPsh .F-ob Γ .fst =
      Σ[ (x , y) ∈ L.p[ Γ ] × R.p[ Γ ] ] f .N-ob Γ x ≡ g .N-ob Γ y
    PullbackPsh .F-ob Γ .snd =
      isSetΣ (isSet× L.isSetPsh R.isSetPsh) λ _ →
        isProp→isSet (M.isSetPsh _ _)
    PullbackPsh .F-hom ρ ((x , y) , e) .fst = ρ L.⋆ x , ρ R.⋆ y
    PullbackPsh .F-hom ρ ((x , y) , e) .snd =
      funExt⁻ (f .N-hom ρ) x ∙ cong (ρ M.⋆_) e
      ∙ sym (funExt⁻ (g .N-hom ρ) y)
    PullbackPsh .F-id = funExt λ _ → ΣPathPProp (λ _ → M.isSetPsh _ _)
      (≡-× (L.⋆IdL _) (R.⋆IdL _))
    PullbackPsh .F-seq _ _ = funExt λ _ → ΣPathPProp (λ _ → M.isSetPsh _ _)
      (≡-× (L.⋆Assoc _ _ _) (R.⋆Assoc _ _ _))

    PullbackPshEq : ∀ {Γ} {w w' : ⟨ PullbackPsh .F-ob Γ ⟩}
      → w .fst .fst ≡ w' .fst .fst → w .fst .snd ≡ w' .fst .snd → w ≡ w'
    PullbackPshEq p q = ΣPathPProp (λ _ → M.isSetPsh _ _) (≡-× p q)

    PullbackPshUE : Pullback (PresheafCategory C ℓS) f g
    PullbackPshUE .vertex .fst = PullbackPsh
    PullbackPshUE .vertex .snd =
      natTrans (λ Γ w → f .N-ob Γ (w .fst .fst))
        (λ ρ → funExt λ w → funExt⁻ (f .N-hom ρ) (w .fst .fst))
    PullbackPshUE .element .fst =
      natTrans (λ Γ w → w .fst .fst) (λ ρ → refl) , makeNatTransPath refl
    PullbackPshUE .element .snd =
      natTrans (λ Γ w → w .fst .snd) (λ ρ → refl)
      , makeNatTransPath (funExt λ Γ → funExt λ w → sym (w .snd))
    PullbackPshUE .universal (U , u) = isIsoToIsEquiv
      ( (λ (p₁ , p₂) →
          natTrans
            (λ Γ z → (p₁ .fst .N-ob Γ z , p₂ .fst .N-ob Γ z)
              , funExt⁻ (funExt⁻ (cong N-ob (p₁ .snd ∙ sym (p₂ .snd))) Γ) z)
            (λ ρ → funExt λ z → PullbackPshEq
              (funExt⁻ (p₁ .fst .N-hom ρ) z) (funExt⁻ (p₂ .fst .N-hom ρ) z))
          , makeNatTransPath (cong N-ob (p₁ .snd)))
      , (λ _ → ΣPathP
          ( Σ≡Prop (λ _ → PSH.isSetHom _ _) (makeNatTransPath refl)
          , Σ≡Prop (λ _ → PSH.isSetHom _ _) (makeNatTransPath refl)))
      , λ _ → Σ≡Prop (λ _ → PSH.isSetHom _ _)
          (makeNatTransPath (funExt λ _ → funExt λ _ →
            PullbackPshEq refl refl)))

  Pullbacks𝓟 : Pullbacks (PresheafCategory C ℓS)
  Pullbacks𝓟 = PullbackPshUE

module _ (C : Category ℓC ℓC') (ℓ₀ : Level) where
  private
    ℓ = ℓ-max (ℓ-max ℓC ℓC') ℓ₀
    module C = Category C
    module PSH = Category (PresheafCategory C ℓ)

  module _ {X : Presheaf C ℓ} where
    private
      module X = PresheafNotation X
      module E = Category (Unitᴰ C / X)

    module _ (P Q : Presheafᴰ X (Unitᴰ C) ℓ) where
      KripkeFun : E.ob → Type ℓ
      KripkeFun Γx = ∀ {Δx} → E.Hom[ Δx , Γx ]
        → ⟨ P .F-ob Δx ⟩ → ⟨ Q .F-ob Δx ⟩

      KripkeNat : ∀ {Γx} → KripkeFun Γx → Type ℓ
      KripkeNat {Γx} G = ∀ {Δx Δx'} (n : E.Hom[ Δx' , Δx ])
        (m : E.Hom[ Δx , Γx ]) u
        → G (n E.⋆ m) (P .F-hom n u) ≡ Q .F-hom n (G m u)

      isPropKripkeNat : ∀ {Γx} (G : KripkeFun Γx) → isProp (KripkeNat G)
      isPropKripkeNat G = isPropImplicitΠ2 λ _ Δx' → isPropΠ3 λ _ _ _ →
        Q .F-ob Δx' .snd _ _

      KripkePsh : Presheafᴰ X (Unitᴰ C) ℓ
      KripkePsh .F-ob Γx = Σ (KripkeFun Γx) KripkeNat
        , isSetΣ
            (isSetImplicitΠ λ Δx → isSetΠ2 λ _ _ → Q .F-ob Δx .snd)
            (λ G → isProp→isSet (isPropKripkeNat G))
      KripkePsh .F-hom f G .fst n = G .fst (n E.⋆ f)
      KripkePsh .F-hom f G .snd n m u =
        cong (λ m' → G .fst m' (P .F-hom n u)) (E.⋆Assoc n m f)
        ∙ G .snd n (m E.⋆ f) u
      KripkePsh .F-id = funExt λ G →
        ΣPathPProp isPropKripkeNat
          (implicitFunExt λ {Δx} → funExt λ n →
            cong (λ m → G .fst {Δx} m) (E.⋆IdR n))
      KripkePsh .F-seq f g = funExt λ G →
        ΣPathPProp isPropKripkeNat
          (implicitFunExt λ {Δx} → funExt λ n →
            cong (λ m → G .fst {Δx} m) (sym (E.⋆Assoc n g f)))

  module _ {M : Presheaf C ℓ} where
    private
      module M = PresheafNotation M
      module E = Category (Unitᴰ C / M)
      SliceOb = Category.ob (Slice (PresheafCategory C ℓ) M)

    SliceFiber : SliceOb → Presheafᴰ M (Unitᴰ C) ℓ
    SliceFiber (A , α) .F-ob (Γ , _ , x) =
      fiber (α .N-ob Γ) x
      , isSetΣ (A .F-ob Γ .snd) λ _ → isProp→isSet (M.isSetPsh _ _)
    SliceFiber (A , α) .F-hom (ρ , _ , e) (u , p) =
      A .F-hom ρ u , funExt⁻ (α .N-hom ρ) u ∙ cong (ρ M.⋆_) p ∙ e
    SliceFiber (A , α) .F-id = funExt λ w →
      ΣPathPProp (λ _ → M.isSetPsh _ _) (funExt⁻ (A .F-id) (w .fst))
    SliceFiber (A , α) .F-seq f g = funExt λ w →
      ΣPathPProp (λ _ → M.isSetPsh _ _)
        (funExt⁻ (A .F-seq (f .fst) (g .fst)) (w .fst))

    SliceFiberPathP : (a : SliceOb) {Δ : C.ob} {x x' : M.p[ Δ ]} (r : x ≡ x')
      {u : fiber (a .snd .N-ob Δ) x} {u' : fiber (a .snd .N-ob Δ) x'}
      → u .fst ≡ u' .fst
      → PathP (λ i → fiber (a .snd .N-ob Δ) (r i)) u u'
    SliceFiberPathP a r {u} {u'} p i .fst = p i
    SliceFiberPathP a r {u} {u'} p i .snd =
      isProp→PathP (λ i → M.isSetPsh (a .snd .N-ob _ (p i)) (r i))
        (u .snd) (u' .snd) i

    module _ (a b : SliceOb) where
      private
        module A = PresheafNotation (a .fst)
        module B = PresheafNotation (b .fst)
        α = a .snd
        β = b .snd

      SliceExpPsh : Presheafᴰ M (Unitᴰ C) ℓ
      SliceExpPsh = KripkePsh (SliceFiber a) (SliceFiber b)

      private
        Exp = ∫ᴾ ℓ SliceExpPsh
        isPropNat = isPropKripkeNat (SliceFiber a) (SliceFiber b)

      SliceExpCong : ∀ {Γ} {t t' : ⟨ Exp .F-ob Γ ⟩} (s : t ≡ t')
        {Δ} {x x' : M.p[ Δ ]} (r : x ≡ x')
        {m : E.Hom[ (Δ , tt , x) , (Γ , tt , t .fst) ]}
        {m' : E.Hom[ (Δ , tt , x') , (Γ , tt , t' .fst) ]}
        {u : fiber (α .N-ob Δ) x} {u' : fiber (α .N-ob Δ) x'}
        → m .fst ≡ m' .fst → u .fst ≡ u' .fst
        → t .snd .fst m u .fst ≡ t' .snd .fst m' u' .fst
      SliceExpCong s {Δ} r {m} {m'} {u} {u'} p q i =
        s i .snd .fst {Δ , tt , r i}
          ( p i , tt
          , isProp→PathP (λ i → M.isSetPsh (p i M.⋆ s i .fst) (r i))
              (m .snd .snd) (m' .snd .snd) i)
          (SliceFiberPathP a r {u = u} {u' = u'} q i) .fst

      private
        AppDom = PullbackPsh C ℓ (πᴾ ℓ SliceExpPsh) α
        module AppDom = PresheafNotation AppDom

        appMor : ∀ {Γ} (w : AppDom.p[ Γ ])
          → E.Hom[ (Γ , tt , α .N-ob Γ (w .fst .snd))
                 , (Γ , tt , w .fst .fst .fst) ]
        appMor w = C.id , tt , M.⋆IdL _ ∙ w .snd

        appFun : ∀ Γ (w : AppDom.p[ Γ ])
          → fiber (β .N-ob Γ) (α .N-ob Γ (w .fst .snd))
        appFun Γ w = w .fst .fst .snd .fst (appMor w) (w .fst .snd , refl)

      SliceExpApp : PSH.Hom[ AppDom , b .fst ]
      SliceExpApp .N-ob Γ w = appFun Γ w .fst
      SliceExpApp .N-hom {Γ} {Δ} ρ = funExt λ w →
        SliceExpCong {t = w .fst .fst} refl
          (funExt⁻ (α .N-hom ρ) (w .fst .snd))
          {m = appMor (ρ AppDom.⋆ w) E.⋆ (ρ , tt , refl)}
          {m' = (ρ , tt , refl) E.⋆ appMor w}
          (C.⋆IdL ρ ∙ sym (C.⋆IdR ρ)) refl
        ∙ cong fst
            (w .fst .fst .snd .snd (ρ , tt , refl) (appMor w)
              (w .fst .snd , refl))

      module _ {Z : Presheaf C ℓ} {ζ : PSH.Hom[ Z , M ]} where
        private
          module Z = PresheafNotation Z

        module _ (g : PSH.Hom[ PullbackPsh C ℓ ζ α , b .fst ])
          (g≡ : g PSH.⋆ β ≡ natTrans (λ Γ w → ζ .N-ob Γ (w .fst .fst))
            (λ ρ → funExt λ w → funExt⁻ (ζ .N-hom ρ) (w .fst .fst))) where
          private
            ldaIn : ∀ {Γ} (z : Z.p[ Γ ]) {Δ x'}
              (m : E.Hom[ (Δ , tt , x') , (Γ , tt , ζ .N-ob Γ z) ])
              (u : fiber (α .N-ob Δ) x')
              → ⟨ PullbackPsh C ℓ ζ α .F-ob Δ ⟩
            ldaIn z m u =
              (m .fst Z.⋆ z , u .fst)
              , funExt⁻ (ζ .N-hom (m .fst)) z ∙ m .snd .snd ∙ sym (u .snd)

            ldaG : ∀ {Γ} (z : Z.p[ Γ ])
              → KripkeFun (SliceFiber a) (SliceFiber b)
                  (Γ , tt , ζ .N-ob Γ z)
            ldaG z {Δ , _ , x'} m u =
              g .N-ob Δ (ldaIn z m u)
              , funExt⁻ (funExt⁻ (cong N-ob g≡) Δ) (ldaIn z m u)
                ∙ funExt⁻ (ζ .N-hom (m .fst)) z ∙ m .snd .snd

            ldaNat : ∀ {Γ} (z : Z.p[ Γ ])
              → KripkeNat (SliceFiber a) (SliceFiber b) (ldaG z)
            ldaNat z n m u = SliceFiberPathP b refl
              ( cong (g .N-ob _)
                  (PullbackPshEq C ℓ ζ α (Z.⋆Assoc _ _ _) refl)
              ∙ funExt⁻ (g .N-hom (n .fst)) (ldaIn z m u))

          SliceExpLda : PSH.Hom[ Z , Exp ]
          SliceExpLda .N-ob Γ z = ζ .N-ob Γ z , ldaG z , ldaNat z
          SliceExpLda .N-hom {Γ} {Δ} ρ = funExt λ z → ΣPathP
            ( funExt⁻ (ζ .N-hom ρ) z
            , ΣPathPProp isPropNat λ i {Δx} →
                funExtDep
                  {A = λ i → E.Hom[ Δx
                    , (Δ , tt , funExt⁻ (ζ .N-hom ρ) z i) ]}
                  {B = λ _ _ → ⟨ SliceFiber a .F-ob Δx ⟩
                    → ⟨ SliceFiber b .F-ob Δx ⟩}
                  {f = ldaG (ρ Z.⋆ z)}
                  {g = λ m → ldaG z (m E.⋆ (ρ , tt , refl))}
                  (λ {m₀} {m₁} mp → funExt λ u → SliceFiberPathP b refl
                    (cong (g .N-ob (Δx .fst))
                      (PullbackPshEq C ℓ ζ α
                        ( cong (Z._⋆ (ρ Z.⋆ z)) (λ j → mp j .fst)
                        ∙ sym (Z.⋆Assoc _ _ _))
                        refl)))
                  i)

      private
        SliceExpElt : Slice (PresheafCategory C ℓ) M
          [ (AppDom , natTrans (λ Γ w → w .fst .fst .fst) λ ρ → refl) , b ]
        SliceExpElt = SliceExpApp
          , makeNatTransPath (funExt λ Γ → funExt λ w →
              appFun Γ w .snd ∙ sym (w .snd))

        module ExpP = PresheafNotation
          (((Slice (PresheafCategory C ℓ) M [-, a ])
            , λ c → Pullbacks𝓟 C ℓ (c .snd) α)
          ⇒PshSmall (Slice (PresheafCategory C ℓ) M [-, b ]))

      module _ {Z : Presheaf C ℓ} {ζ : PSH.Hom[ Z , M ]}
        (h : Slice (PresheafCategory C ℓ) M [ (Z , ζ) , (Exp , πᴾ ℓ _) ])
        where
        private
          module Z = PresheafNotation Z
          fwd = h ExpP.⋆ SliceExpElt

        SliceExpη : ∀ {Γ} (z : Z.p[ Γ ])
          → SliceExpLda (fwd .fst) (fwd .snd) .N-ob Γ z ≡ h .fst .N-ob Γ z
        SliceExpη {Γ} z = ΣPathP
          ( base
          , ΣPathPProp isPropNat λ i {Δx} →
              funExtDep
                {A = λ i → E.Hom[ Δx , (Γ , tt , base i) ]}
                {B = λ _ _ → ⟨ SliceFiber a .F-ob Δx ⟩
                  → ⟨ SliceFiber b .F-ob Δx ⟩}
                {f = SliceExpLda (fwd .fst) (fwd .snd) .N-ob Γ z .snd .fst}
                {g = h .fst .N-ob Γ z .snd .fst}
                (λ {m₀} {m₁} mp → funExt λ u → SliceFiberPathP b refl
                  (ηpt m₀ m₁ (λ j → mp j .fst) u))
                i)
          where
          base : ζ .N-ob Γ z ≡ h .fst .N-ob Γ z .fst
          base = sym (funExt⁻ (funExt⁻ (cong N-ob (h .snd)) Γ) z)

          ηpt : ∀ {Δ x'}
            (m₀ : E.Hom[ (Δ , tt , x') , (Γ , tt , ζ .N-ob Γ z) ])
            (m₁ : E.Hom[ (Δ , tt , x') , (Γ , tt , h .fst .N-ob Γ z .fst) ])
            → m₀ .fst ≡ m₁ .fst → (u : fiber (α .N-ob Δ) x')
            → SliceExpLda (fwd .fst) (fwd .snd) .N-ob Γ z .snd .fst m₀ u .fst
              ≡ h .fst .N-ob Γ z .snd .fst m₁ u .fst
          ηpt {Δ} m₀ m₁ mp u =
            SliceExpCong s refl {m' = C.id , tt , q}
              {u = u .fst , refl} {u' = u .fst , refl} refl refl
            ∙ SliceExpCong {t = h .fst .N-ob Γ z} refl (u .snd)
                {m = (C.id , tt , q) E.⋆ (m₀ .fst , tt , refl)} {m' = m₁}
                {u = u .fst , refl} {u' = u}
                (C.⋆IdL _ ∙ mp) refl
            where
            s = funExt⁻ (h .fst .N-hom (m₀ .fst)) z
            q : C.id M.⋆ (m₀ .fst M.⋆ h .fst .N-ob Γ z .fst)
              ≡ α .N-ob Δ (u .fst)
            q = cong (λ t → C.id M.⋆ t .fst) (sym s)
              ∙ M.⋆IdL _
              ∙ funExt⁻ (funExt⁻ (cong N-ob (h .snd)) Δ) (m₀ .fst Z.⋆ z)
              ∙ funExt⁻ (ζ .N-hom (m₀ .fst)) z ∙ m₀ .snd .snd
              ∙ sym (u .snd)

      SliceExponential𝓟 : Exponential (Slice (PresheafCategory C ℓ) M) a b
        (λ c → Pullbacks𝓟 C ℓ (c .snd) α)
      SliceExponential𝓟 .vertex = Exp , πᴾ ℓ SliceExpPsh
      SliceExponential𝓟 .element = SliceExpElt
      SliceExponential𝓟 .universal (Z , ζ) = isIsoToIsEquiv
        ( (λ g → SliceExpLda (g .fst) (g .snd) , makeNatTransPath refl)
        , (λ g → Σ≡Prop (λ _ → PSH.isSetHom _ _)
            (makeNatTransPath (funExt λ Γ → funExt λ w →
              cong (g .fst .N-ob Γ)
                (PullbackPshEq C ℓ ζ α (PresheafNotation.⋆IdL Z _) refl))))
        , λ h → Σ≡Prop (λ _ → PSH.isSetHom _ _)
            (makeNatTransPath (funExt λ Γ → funExt λ z → SliceExpη h z)))

  SliceExponentials𝓟 : SliceExponentials (PresheafCategory C ℓ)
    (Pullbacks𝓟 C ℓ)
  SliceExponentials𝓟 M a b = SliceExponential𝓟 a b
