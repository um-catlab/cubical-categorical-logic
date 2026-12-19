{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Graph.RightAdjoint where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Bifunctor
open import Cubical.Categories.Profunctor.Relator
open import Cubical.Categories.Instances.Slice
open import Cubical.Categories.Instances.TotalCategory using (∫C)
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Pullback.Alt
open import Cubical.Categories.Limits.LocallyCartesianClosed
open import Cubical.Categories.Exponentials.Small
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import
  Cubical.Categories.Presheaf.Constructions.BinProduct.LocalRepresentability
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Displayed.Instances.Graph.Presheaf
  using (Element)
open import Cubical.Categories.Displayed.Instances.Graph.Fibration
open import Cubical.Categories.Displayed.Instances.Graph.Quantifier

private
  variable
    ℓC ℓC' ℓD ℓD' ℓS : Level

open UniversalElement

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (R : C o-[ ℓS ]-* D)
  (ue : ∀ d → UniversalElement C (appR R d)) (pb : Pullbacks C)
  (intro⋆ : ∀ {c c' d} (k : C [ c' , c ]) (r : ⟨ R ⟅ c , d ⟆b ⟩)
    → k ⋆⟨ C ⟩ UniversalElementNotation.intro (ue d) r
      ≡ UniversalElementNotation.intro (ue d) ((R ⟪ k ⟫l) r))
  (elt : ∀ {c d} → C [ c , ue d .vertex ] → ⟨ R ⟅ c , d ⟆b ⟩)
  (elt≡ : ∀ {c d} (k : C [ c , ue d .vertex ])
    → elt k ≡ (R ⟪ k ⟫l) (ue d .element))
  (introElt : ∀ {c d} (k : C [ c , ue d .vertex ])
    → UniversalElementNotation.intro (ue d) (elt k) ≡ k)
  (exps : SliceExponentials C pb) where
  private
    module C = Category C
    module ue d = UniversalElementNotation (ue d)
    ε : ∀ d → ⟨ R ⟅ ue.vertex d , d ⟆b ⟩
    ε d = ue.element d
    bps = RightAdjointBinProducts R ue pb intro⋆ elt elt≡

    L-seq : ∀ {a b e d₀} (f : C [ a , b ]) (f' : C [ b , e ])
      (x : ⟨ R ⟅ e , d₀ ⟆b ⟩)
      → (R ⟪ f C.⋆ f' ⟫l) x ≡ (R ⟪ f ⟫l) ((R ⟪ f' ⟫l) x)
    L-seq f f' = funExt⁻ (R .Bifunctor.Bif-L-seq f' f)

    module _ {d} where
      R≡ : ∀ {c} {x y : ⟨ R ⟅ c , d ⟆b ⟩}
        → ue.intro d x ≡ ue.intro d y → x ≡ y
      R≡ p = sym (ue.β d) ∙ cong (λ m → (R ⟪ m ⟫l) (ε d)) p ∙ ue.β d

      intro-R : ∀ {c c'} (f : C [ c' , c ]) (x : ⟨ R ⟅ c , d ⟆b ⟩)
        → ue.intro d ((R ⟪ f ⟫l) x) ≡ f C.⋆ ue.intro d x
      intro-R f x = sym (intro⋆ f x)

      intro-elt : ∀ {c} (k : C [ c , ue.vertex d ]) → ue.intro d (elt k) ≡ k
      intro-elt = introElt

  RightAdjointExponentials : ∀ d
    → AllExponentiable (∫C (Element (appR R d))) (bps d)
  RightAdjointExponentials d a b = goal where
    sa = a .fst , ue.intro d (a .snd)
    sb = b .fst , ue.intro d (b .snd)
    X = exps (ue.vertex d) sa sb
    module X = UniversalElementNotation X
    Xv = X.vertex .fst
    Xk = X.vertex .snd

    ηX : ue.intro d (elt Xk) ≡ Xk
    ηX = introElt Xk

    module P' = PullbackNotation
      (pb (ue.intro d (elt Xk)) (ue.intro d (a .snd)))
    module P = PullbackNotation (pb Xk (ue.intro d (a .snd)))

    π₁Xk : P.pbπ₁ C.⋆ Xk ≡ P.pbπ
    π₁Xk = BinProductNotation.π₁ (pb Xk (ue.intro d (a .snd))) .snd

    conv : C [ P'.vert , P.vert ]
    conv = P.pbIntro P'.pbπ₁ P'.pbπ₂
      (cong (P'.pbπ₁ C.⋆_) (sym ηX) ∙ P'.pbCommutes)

    goal : Exponential (∫C (Element (appR R d))) a b (λ c → bps d (c , a))
    goal .vertex = Xv , elt Xk
    goal .element .fst = conv C.⋆ X.element .fst
    goal .element .snd = R≡
      ( intro-R _ _
      ∙ C.⋆Assoc _ _ _
      ∙ cong (conv C.⋆_) (X.element .snd ∙ sym π₁Xk)
      ∙ sym (C.⋆Assoc _ _ _)
      ∙ cong (C._⋆ Xk) P.pbβ₁
      ∙ sym (cong (P'.pbπ₁ C.⋆_) ηX)
      ∙ BinProductNotation.π₁
          (pb (ue.intro d (elt Xk)) (ue.intro d (a .snd))) .snd
      ∙ sym (intro-elt P'.pbπ))
    goal .universal W = isoToIsEquiv (iso _ inv sec ret)
      where
      module Q = PullbackNotation
        (pb (ue.intro d (W .snd)) (ue.intro d (a .snd)))

      toSlice : (h : ∫C (Element (appR R d)) [ bps d (W , a) .vertex , b ])
        → (C / ue.vertex d) [ (Q.vert , Q.pbπ) , sb ]
      toSlice h .fst = h .fst
      toSlice h .snd = sym (intro-R (h .fst) (b .snd))
        ∙ cong (ue.intro d) (h .snd) ∙ intro-elt Q.pbπ

      inv : _
      inv h .fst = X.intro (toSlice h) .fst
      inv h .snd = R≡ (intro-R _ _
        ∙ cong (X.intro (toSlice h) .fst C.⋆_) ηX ∙ X.intro (toSlice h) .snd)

      El = ∫C (Element (appR R d))
      Sl = C / ue.vertex d
      LREl = LRPsh→Functor ((El [-, a ]) , λ c → bps d (c , a))
      LRSl = LRPsh→Functor
        ((Sl [-, sa ]) , λ c → SliceBinProducts C pb _ (c , sa))

      module _ (φ : El [ W , goal .vertex ])
        (φ' : Sl [ (W .fst , ue.intro d (W .snd)) , X.vertex ])
        (e : φ .fst ≡ φ' .fst) where
        LRconv : (LREl ⟪ φ ⟫) .fst C.⋆ conv ≡ (LRSl ⟪ φ' ⟫) .fst
        LRconv = P.pbExtensionality
          ( C.⋆Assoc _ _ _
          ∙ cong ((LREl ⟪ φ ⟫) .fst C.⋆_) P.pbβ₁
          ∙ cong fst
              (πLRF ((El [-, a ]) , λ c → bps d (c , a)) .NatTrans.N-hom φ)
          ∙ cong (Q.pbπ₁ C.⋆_) e
          ∙ sym (cong fst (πLRF
              ((Sl [-, sa ]) , λ c → SliceBinProducts C pb _ (c , sa))
              .NatTrans.N-hom φ')))
          ( C.⋆Assoc _ _ _
          ∙ cong ((LREl ⟪ φ ⟫) .fst C.⋆_) P.pbβ₂
          ∙ cong fst (PathPΣ
              (UniversalElementNotation.β (bps d (goal .vertex , a))) .snd)
          ∙ sym (cong fst (PathPΣ (UniversalElementNotation.β
              (SliceBinProducts C pb _ (X.vertex , sa))) .snd)))

      toSliceHom : (φ : El [ W , goal .vertex ])
        → Sl [ (W .fst , ue.intro d (W .snd)) , X.vertex ]
      toSliceHom φ .fst = φ .fst
      toSliceHom φ .snd = sym (cong (φ .fst C.⋆_) ηX) ∙ sym (intro-R _ _)
        ∙ cong (ue.intro d) (φ .snd)

      sec : _
      sec h = ΣPathPProp (λ _ → str (R ⟅ _ , d ⟆b) _ _)
        ( sym (C.⋆Assoc _ _ _)
        ∙ cong (C._⋆ X.element .fst) (LRconv (inv h) (X.intro (toSlice h)) refl)
        ∙ cong fst X.β)

      ret : _
      ret φ = ΣPathPProp (λ _ → str (R ⟅ _ , d ⟆b) _ _)
        (cong fst (X.intro≡ (ΣPathPProp (λ _ → C.isSetHom _ _)
          ( sym (C.⋆Assoc _ _ _)
          ∙ cong (C._⋆ X.element .fst) (LRconv φ (toSliceHom φ) refl)))))

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (R : C o-[ ℓS ]-* D)
  (ue : ∀ d → UniversalElement C (appR R d)) (pb : Pullbacks C)
  (intro⋆ : ∀ {c c' d} (k : C [ c' , c ]) (r : ⟨ R ⟅ c , d ⟆b ⟩)
    → k ⋆⟨ C ⟩ UniversalElementNotation.intro (ue d) r
      ≡ UniversalElementNotation.intro (ue d) ((R ⟪ k ⟫l) r))
  (Uhom : ∀ {d d'} → D [ d' , d ] → C [ ue d' .vertex , ue d .vertex ])
  (Uhom≡ : ∀ {d d'} (g : D [ d' , d ])
    → Uhom g ≡ UniversalElementNotation.intro (ue d)
      ((R ⟪ g ⟫r) (ue d' .element)))
  (Uhom⋆ : ∀ {c d d'} (g : D [ d' , d ]) (s : ⟨ R ⟅ c , d' ⟆b ⟩)
    → UniversalElementNotation.intro (ue d') s ⋆⟨ C ⟩ Uhom g
      ≡ UniversalElementNotation.intro (ue d) ((R ⟪ g ⟫r) s))
  (elt : ∀ {c d} → C [ c , ue d .vertex ] → ⟨ R ⟅ c , d ⟆b ⟩)
  (elt≡ : ∀ {c d} (k : C [ c , ue d .vertex ])
    → elt k ≡ (R ⟪ k ⟫l) (ue d .element))
  (introElt : ∀ {c d} (k : C [ c , ue d .vertex ])
    → UniversalElementNotation.intro (ue d) (elt k) ≡ k)
  (Π : DependentProducts C pb) where
  private
    module C = Category C
    module ue d = UniversalElementNotation (ue d)
    ε : ∀ d → ⟨ R ⟅ ue.vertex d , d ⟆b ⟩
    ε d = ue.element d
    pbs = RightAdjointPullback R ue pb intro⋆ Uhom Uhom≡ Uhom⋆ elt elt≡

    module _ {d} where
      R≡ : ∀ {c} {x y : ⟨ R ⟅ c , d ⟆b ⟩}
        → ue.intro d x ≡ ue.intro d y → x ≡ y
      R≡ p = sym (ue.β d) ∙ cong (λ m → (R ⟪ m ⟫l) (ε d)) p ∙ ue.β d

      intro-R : ∀ {c c'} (f : C [ c' , c ]) (x : ⟨ R ⟅ c , d ⟆b ⟩)
        → ue.intro d ((R ⟪ f ⟫l) x) ≡ f C.⋆ ue.intro d x
      intro-R f x = sym (intro⋆ f x)

      intro-elt : ∀ {c} (k : C [ c , ue.vertex d ]) → ue.intro d (elt k) ≡ k
      intro-elt = introElt

  RightAdjointDependentProducts : ∀ {d d'} (g : D [ d' , d ])
    (Aᴰ : Category.ob (ElementFiber R d'))
    → UniversalElement (ElementFiber R d) (PullbackPsh R pbs g Aᴰ)
  RightAdjointDependentProducts {d} {d'} g Aᴰ = goal where
    sA = Aᴰ .fst , ue.intro d' (Aᴰ .snd)
    Y = Π (Uhom g) sA
    module Y = UniversalElementNotation Y
    Yk = Y.vertex .snd

    module P' = PullbackNotation (pb (ue.intro d (elt Yk)) (Uhom g))
    module P = PullbackNotation (pb Yk (Uhom g))

    conv : C [ P'.vert , P.vert ]
    conv = P.pbIntro P'.pbπ₁ P'.pbπ₂
      (cong (P'.pbπ₁ C.⋆_) (sym (intro-elt Yk)) ∙ P'.pbCommutes)

    goal : UniversalElement (ElementFiber R d) (PullbackPsh R pbs g Aᴰ)
    goal .vertex = Y.vertex .fst , elt Yk
    goal .element .fst = conv C.⋆ Y.element .fst
    goal .element .snd = R≡
      ( intro-R _ _
      ∙ C.⋆Assoc _ _ _
      ∙ cong (conv C.⋆_) (Y.element .snd)
      ∙ P.pbβ₂
      ∙ sym (intro-elt P'.pbπ₂))
    goal .universal W = isoToIsEquiv (iso _ inv sec ret)
      where
      El = ElementFiber R d
      El' = ElementFiber R d'
      Sl = C / ue.vertex d
      sW = W .fst , ue.intro d (W .snd)
      module Q = PullbackNotation (pb (ue.intro d (W .snd)) (Uhom g))

      toSlice : El' [ PullbackFiber R pbs g W , Aᴰ ]
        → (C / ue.vertex d') [ pullbackSlice C pb (Uhom g) sW , sA ]
      toSlice h .fst = h .fst
      toSlice h .snd = sym (intro-R (h .fst) (Aᴰ .snd))
        ∙ cong (ue.intro d') (h .snd) ∙ intro-elt Q.pbπ₂

      inv : _
      inv h .fst = Y.intro (toSlice h) .fst
      inv h .snd = R≡ (intro-R _ _
        ∙ cong (Y.intro (toSlice h) .fst C.⋆_) (intro-elt Yk)
        ∙ Y.intro (toSlice h) .snd)

      toSliceHom : El [ W , goal .vertex ] → Sl [ sW , Y.vertex ]
      toSliceHom φ .fst = φ .fst
      toSliceHom φ .snd = sym (cong (φ .fst C.⋆_) (intro-elt Yk))
        ∙ sym (intro-R _ _) ∙ cong (ue.intro d) (φ .snd)

      pullback-conv : (φ : El [ W , goal .vertex ]) (φ' : Sl [ sW , Y.vertex ])
        → φ .fst ≡ φ' .fst
        → PullbackFiberHom R pbs g φ .fst C.⋆ conv
          ≡ pullbackSliceHom C pb (Uhom g) φ' .fst
      pullback-conv φ φ' e = P.pbExtensionality
        ( C.⋆Assoc _ _ _
        ∙ cong (PullbackFiberHom R pbs g φ .fst C.⋆_) P.pbβ₁
        ∙ P'.pbβ₁
        ∙ cong (Q.pbπ₁ C.⋆_) e
        ∙ sym P.pbβ₁)
        ( C.⋆Assoc _ _ _
        ∙ cong (PullbackFiberHom R pbs g φ .fst C.⋆_) P.pbβ₂
        ∙ P'.pbβ₂
        ∙ intro-elt Q.pbπ₂
        ∙ sym P.pbβ₂)

      sec : _
      sec h = ΣPathPProp (λ _ → str (R ⟅ _ , d' ⟆b) _ _)
        ( sym (C.⋆Assoc _ _ _)
        ∙ cong (C._⋆ Y.element .fst)
            (pullback-conv (inv h) (Y.intro (toSlice h)) refl)
        ∙ cong fst Y.β)

      ret : _
      ret φ = ΣPathPProp (λ _ → str (R ⟅ _ , d ⟆b) _ _)
        (cong fst (Y.intro≡ (Slice≡ C
          ( sym (C.⋆Assoc _ _ _)
          ∙ cong (C._⋆ Y.element .fst) (pullback-conv φ (toSliceHom φ) refl)))))
