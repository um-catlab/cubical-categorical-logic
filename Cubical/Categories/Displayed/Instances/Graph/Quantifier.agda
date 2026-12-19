{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Graph.Quantifier where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism hiding (isIso)
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Morphism
open import Cubical.Categories.Bifunctor
open import Cubical.Categories.Profunctor.Relator
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.TotalCategory using (∫C)
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.UniversalQuantifier
open import Cubical.Categories.Displayed.Instances.Graph.Base using (Graph)
open import Cubical.Categories.Displayed.Instances.Graph.Presheaf
  using (Element)
open import Cubical.Categories.Displayed.Instances.Graph.Fibration
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryL

private
  variable
    ℓC ℓC' ℓD ℓD' ℓS : Level

open UniversalElement
open Functor

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (R : C o-[ ℓS ]-* D)
  where
  private
    module C = Category C
    module D = Category D

  ElementFiber : D.ob → Category _ _
  ElementFiber d = ∫C (Element (appR R d))

  ElementFiberHom≡ : ∀ {d} {x y} {f g : ElementFiber d [ x , y ]}
    → f .fst ≡ g .fst → f ≡ g
  ElementFiberHom≡ {d} {x = x} =
    ΣPathPProp (λ _ → str (R ⟅ x .fst , d ⟆b) _ _)

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (R : C o-[ ℓS ]-* D)
  (pbs : ∀ {c d d'} (r : ⟨ R ⟅ c , d ⟆b ⟩) (g : D [ d' , d ])
    → UniversalElement C (GraphPullbackPsh R r g))
  where
  private
    module C = Category C
    module D = Category D
    module Graphsl = ChosenReindNotation (∫CᴰslGraphReind R)
    module pbs {c d d'} (r : ⟨ R ⟅ c , d ⟆b ⟩) (g : D [ d' , d ]) =
      UniversalElementNotation (pbs r g)

    L-seq : ∀ {a b e d₀} (f : C [ a , b ]) (f' : C [ b , e ])
      (x : ⟨ R ⟅ e , d₀ ⟆b ⟩)
      → (R ⟪ f C.⋆ f' ⟫l) x ≡ (R ⟪ f ⟫l) ((R ⟪ f' ⟫l) x)
    L-seq f f' = funExt⁻ (R .Bifunctor.Bif-L-seq f' f)

    R-seq : ∀ {c d₀ d₁ d₂} (g : D [ d₀ , d₁ ]) (g' : D [ d₁ , d₂ ])
      (x : ⟨ R ⟅ c , d₀ ⟆b ⟩)
      → (R ⟪ g D.⋆ g' ⟫r) x ≡ (R ⟪ g' ⟫r) ((R ⟪ g ⟫r) x)
    R-seq g g' = funExt⁻ (R .Bifunctor.Bif-R-seq g g')

    RL-commute : ∀ {a b e e'} (f : C [ a , b ]) (h : D [ e , e' ]) x
      → (R ⟪ f ⟫l) ((R ⟪ h ⟫r) x) ≡ (R ⟪ h ⟫r) ((R ⟪ f ⟫l) x)
    RL-commute f h = funExt⁻ (Bif-RL-commute R f h)

  PullbackFiber : ∀ {d d'} (g : D [ d' , d ])
    → Graphsl.ob[ d ] → Graphsl.ob[ d' ]
  PullbackFiber g Z = isFibration∫CᴰslGraph R pbs Z _ g .fst

  PullbackFiberHom : ∀ {d d'} (g : D [ d' , d ]) {Z' Z : Graphsl.ob[ d ]}
    → ElementFiber R d [ Z' , Z ]
    → ElementFiber R d' [ PullbackFiber g Z' , PullbackFiber g Z ]
  PullbackFiberHom g {Z'} {Z} m .fst = pbs.intro (Z .snd) g
    ( pbs.element (Z' .snd) g .fst C.⋆ m .fst
    , pbs.element (Z' .snd) g .snd .fst
    , L-seq _ (m .fst) (Z .snd)
      ∙ cong (R ⟪ pbs.element (Z' .snd) g .fst ⟫l) (m .snd)
      ∙ pbs.element (Z' .snd) g .snd .snd)
  PullbackFiberHom g {Z'} {Z} m .snd =
    cong (λ z → z .snd .fst) (pbs.β (Z .snd) g)

  PullbackFiberHom-unique : ∀ {d d'} (g : D [ d' , d ]) {Z' Z : Graphsl.ob[ d ]}
    (m : ElementFiber R d [ Z' , Z ])
    (k : C [ PullbackFiber g Z' .fst , PullbackFiber g Z .fst ])
    → k C.⋆ pbs.element (Z .snd) g .fst
      ≡ pbs.element (Z' .snd) g .fst C.⋆ m .fst
    → (R ⟪ k ⟫l) (PullbackFiber g Z .snd) ≡ PullbackFiber g Z' .snd
    → PullbackFiberHom g m .fst ≡ k
  PullbackFiberHom-unique g {Z'} {Z} m k e₁ e₂ = pbs.intro≡ (Z .snd) g
    (ΣPathP (sym e₁ , ΣPathPProp (λ _ → str (R ⟅ _ , _ ⟆b) _ _) (sym e₂)))

  PullbackPsh : ∀ {d d'} (g : D [ d' , d ]) (Aᴰ : Graphsl.ob[ d' ])
    → Presheaf (ElementFiber R d) _
  PullbackPsh {d' = d'} g Aᴰ .F-ob Z =
    ElementFiber R d' [ PullbackFiber g Z , Aᴰ ]
    , ElementFiber R d' .Category.isSetHom
  PullbackPsh {d' = d'} g Aᴰ .F-hom m h =
    PullbackFiberHom g m ⋆⟨ ElementFiber R d' ⟩ h
  PullbackPsh {d' = d'} g Aᴰ .F-id = funExt λ h →
    cong (λ k → k ⋆⟨ ElementFiber R d' ⟩ h)
      (ElementFiberHom≡ R (PullbackFiberHom-unique g _ C.id
        (C.⋆IdL _ ∙ sym (C.⋆IdR _))
        (funExt⁻ (R .Bifunctor.Bif-L-id) _)))
    ∙ ElementFiber R d' .Category.⋆IdL h
  PullbackPsh {d' = d'} g Aᴰ .F-seq {x} {y} m m' = funExt λ h →
    cong (λ k → k ⋆⟨ ElementFiber R d' ⟩ h)
      (ElementFiberHom≡ R (PullbackFiberHom-unique g _ _
        ( C.⋆Assoc _ _ _
        ∙ cong (PullbackFiberHom g m' .fst C.⋆_)
            (cong fst (pbs.β (x .snd) g))
        ∙ sym (C.⋆Assoc _ _ _)
        ∙ cong (C._⋆ m .fst) (cong fst (pbs.β (y .snd) g))
        ∙ C.⋆Assoc _ _ _)
        ((PullbackFiberHom g m' ⋆⟨ ElementFiber R d' ⟩ PullbackFiberHom g m)
          .snd)))
    ∙ ElementFiber R d' .Category.⋆Assoc _ _ h

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (R : C o-[ ℓS ]-* D)
  (pbs : ∀ {c d d'} (r : ⟨ R ⟅ c , d ⟆b ⟩) (g : D [ d' , d ])
    → UniversalElement C (GraphPullbackPsh R r g))
  {A : D .Category.ob} (-×A : BinProductsWith D A)
  where
  private
    module C = Category C
    module D = Category D
    module bp = BinProductsWithNotation -×A
    module Graphsl = ChosenReindNotation (∫CᴰslGraphReind R)
    module pbs {c d d'} (r : ⟨ R ⟅ c , d ⟆b ⟩) (g : D [ d' , d ]) =
      UniversalElementNotation (pbs r g)
    L-seq : ∀ {a b e d₀} (f : C [ a , b ]) (f' : C [ b , e ])
      (x : ⟨ R ⟅ e , d₀ ⟆b ⟩)
      → (R ⟪ f C.⋆ f' ⟫l) x ≡ (R ⟪ f ⟫l) ((R ⟪ f' ⟫l) x)
    L-seq f f' = funExt⁻ (R .Bifunctor.Bif-L-seq f' f)

    R-seq : ∀ {c d₀ d₁ d₂} (g : D [ d₀ , d₁ ]) (g' : D [ d₁ , d₂ ])
      (x : ⟨ R ⟅ c , d₀ ⟆b ⟩)
      → (R ⟪ g D.⋆ g' ⟫r) x ≡ (R ⟪ g' ⟫r) ((R ⟪ g ⟫r) x)
    R-seq g g' = funExt⁻ (R .Bifunctor.Bif-R-seq g g')

    RL-commute : ∀ {a b e e'} (f : C [ a , b ]) (h : D [ e , e' ]) x
      → (R ⟪ f ⟫l) ((R ⟪ h ⟫r) x) ≡ (R ⟪ h ⟫r) ((R ⟪ f ⟫l) x)
    RL-commute f h = funExt⁻ (Bif-RL-commute R f h)


  weakenFiber : ∀ {Γ} → Graphsl.ob[ Γ ] → Graphsl.ob[ Γ bp.×a ]
  weakenFiber = PullbackFiber R pbs bp.π₁

  weakenFiberHom : ∀ {Γ} {Z' Z : Graphsl.ob[ Γ ]} → ElementFiber R Γ [ Z' , Z ]
    → ElementFiber R (Γ bp.×a) [ weakenFiber Z' , weakenFiber Z ]
  weakenFiberHom = PullbackFiberHom R pbs bp.π₁

  WeakeningPsh : ∀ {Γ} (Aᴰ : Graphsl.ob[ Γ bp.×a ])
    → Presheaf (ElementFiber R Γ) _
  WeakeningPsh = PullbackPsh R pbs bp.π₁

  pushOb : ∀ {Δ Γ} → D [ Δ , Γ ] → Graphsl.ob[ Δ ] → Graphsl.ob[ Γ ]
  pushOb γ c = c .fst , (R ⟪ γ ⟫r) (c .snd)

  weakenBase : ∀ {Δ Γ} → D [ Δ , Γ ] → D [ Δ bp.×a , Γ bp.×a ]
  weakenBase γ = (bp.π₁ D.⋆ γ) bp.,p bp.π₂

  comparison : ∀ {Δ Γ} (c : Graphsl.ob[ Δ ]) (γ : D [ Δ , Γ ])
    → ElementFiber R (Γ bp.×a) [ pushOb (weakenBase γ) (weakenFiber c)
                       , weakenFiber (pushOb γ c) ]
  comparison c γ .fst = pbs.intro (pushOb γ c .snd) bp.π₁
    ( pbs.element (c .snd) bp.π₁ .fst
    , (R ⟪ weakenBase γ ⟫r) (pbs.element (c .snd) bp.π₁ .snd .fst)
    , RL-commute _ γ (c .snd)
      ∙ cong (R ⟪ γ ⟫r) (pbs.element (c .snd) bp.π₁ .snd .snd)
      ∙ sym (R-seq bp.π₁ γ _)
      ∙ cong (λ g → (R ⟪ g ⟫r) (pbs.element (c .snd) bp.π₁ .snd .fst))
          (sym bp.×β₁)
      ∙ R-seq (weakenBase γ) bp.π₁ _)
  comparison c γ .snd =
    cong (λ z → z .snd .fst) (pbs.β (pushOb γ c .snd) bp.π₁)

  module _ (bc : ∀ {Δ Γ} (c : Graphsl.ob[ Δ ]) (γ : D [ Δ , Γ ])
      → isIso C (comparison c γ .fst)) where
    module _ {Γ : D.ob} (Aᴰ : Graphsl.ob[ Γ bp.×a ])
      (ra : UniversalElement (ElementFiber R Γ) (WeakeningPsh Aᴰ))
      where
      private
        ∀ob = ra .vertex
        ∀ε = ra .element
        ∀univ = ra .universal
        ∀Spec = ∀Pshⱽ (∫CᴰslGraphReind R) A -×A
          (λ Δ yᴰ → isFibration∫CᴰslGraph R pbs yᴰ (Δ bp.×a) bp.π₁) Aᴰ

        equiv : ∀ Z → (ElementFiber R Γ [ Z , ∀ob ])
          ≃ (ElementFiber R (Γ bp.×a) [ weakenFiber Z , Aᴰ ])
        equiv Z = _ , ∀univ Z

        Fid≡id : weakenBase (D.id {Γ}) ≡ D.id
        Fid≡id = bp.,p-extensionality
          (bp.×β₁ ∙ D.⋆IdR _ ∙ sym (D.⋆IdL _))
          (bp.×β₂ ∙ sym (D.⋆IdL _))

        instElt : Graphsl.Hom[ weakenBase D.id ][ weakenFiber ∀ob , Aᴰ ]
        instElt .fst = ∀ε .fst
        instElt .snd = ∀ε .snd
          ∙ sym (cong (λ g → (R ⟪ g ⟫r) (weakenFiber ∀ob .snd)) Fid≡id
            ∙ funExt⁻ (R .Bifunctor.Bif-R-id) _)

        module _ {Δ} (c : Graphsl.ob[ Δ ]) (γ : D [ Δ , Γ ]) where
          κ = comparison c γ
          module κ = isIso (bc c γ)

          forward : Graphsl.Hom[ γ ][ c , ∀ob ]
            → Graphsl.Hom[ weakenBase γ ][ weakenFiber c , Aᴰ ]
          forward h =
            κ ⋆⟨ ElementFiber R (Γ bp.×a) ⟩ equivFun (equiv (pushOb γ c)) h

          backward : Graphsl.Hom[ weakenBase γ ][ weakenFiber c , Aᴰ ]
            → Graphsl.Hom[ γ ][ c , ∀ob ]
          backward g = invEq (equiv (pushOb γ c)) (κ.inv C.⋆ g .fst ,
            L-seq κ.inv (g .fst) (Aᴰ .snd)
            ∙ cong (R ⟪ κ.inv ⟫l) (g .snd ∙ sym (κ .snd))
            ∙ sym (L-seq κ.inv (κ .fst) _)
            ∙ cong (λ m → (R ⟪ m ⟫l) (weakenFiber (pushOb γ c) .snd)) κ.sec
            ∙ funExt⁻ (R .Bifunctor.Bif-L-id) _)

          forward-backward : ∀ g → forward (backward g) ≡ g
          forward-backward g = ∫CᴰslGraph≡ R refl
            ( cong (λ m → κ .fst C.⋆ m .fst) (secEq (equiv (pushOb γ c)) _)
            ∙ sym (C.⋆Assoc _ _ _)
            ∙ cong (C._⋆ g .fst) κ.ret
            ∙ C.⋆IdL _)

          backward-forward : ∀ h → backward (forward h) ≡ h
          backward-forward h =
            cong (invEq (equiv (pushOb γ c))) (ElementFiberHom≡ R
              ( sym (C.⋆Assoc _ _ _)
              ∙ cong (C._⋆ (weakenFiberHom h .fst C.⋆ ∀ε .fst)) κ.sec
              ∙ C.⋆IdL _))
            ∙ retEq (equiv (pushOb γ c)) h

          private
            module W∀ = CartesianLiftNotation (∫CᴰslGraphReind R)
              (isFibration∫CᴰslGraph R pbs ∀ob (Γ bp.×a) bp.π₁)
            module Wc = CartesianLiftNotation (∫CᴰslGraphReind R)
              (isFibration∫CᴰslGraph R pbs c (Δ bp.×a) bp.π₁)
            module P∀ =
              UniversalElementNotation (pbs (∀ob .snd) (bp.π₁ {Γ}))
            module Pc = UniversalElementNotation (pbs (c .snd) (bp.π₁ {Δ}))
            module PZ = UniversalElementNotation
              (pbs (pushOb γ c .snd) (bp.π₁ {Γ}))

            weaken-unique : (h : Graphsl.Hom[ γ ][ c , ∀ob ])
              (w : C [ Pc.vertex , P∀.vertex ])
              → w C.⋆ P∀.element .fst ≡ Pc.element .fst C.⋆ h .fst
              → (R ⟪ w ⟫l) (P∀.element .snd .fst)
                ≡ (R ⟪ weakenBase γ ⟫r) (Pc.element .snd .fst)
              → w ≡ κ .fst C.⋆ weakenFiberHom h .fst
            weaken-unique h w e₁ e₂ = P∀.extensionality (ΣPathP
              ( e₁ ∙ sym
                ( C.⋆Assoc _ _ _
                ∙ cong (κ .fst C.⋆_) (cong fst P∀.β)
                ∙ sym (C.⋆Assoc _ _ _)
                ∙ cong (C._⋆ h .fst) (cong fst PZ.β))
              , ΣPathPProp (λ _ → str (R ⟅ _ , Γ ⟆b) _ _)
                ( e₂ ∙ sym
                  ( L-seq (κ .fst) _ _
                  ∙ cong (R ⟪ κ .fst ⟫l) (weakenFiberHom h .snd)
                  ∙ κ .snd))))

            weakenβ₁ : ∀ (h : Graphsl.Hom[ γ ][ c , ∀ob ]) {e}
              → W∀.introᴰ {g = weakenBase γ}
                  (Graphsl.reind e (Wc.πⱽ Graphsl.⋆ᴰ h)) .fst
                C.⋆ P∀.element .fst
              ≡ Pc.element .fst C.⋆ h .fst
            weakenβ₁ h {e} =
              cong (W∀.introᴰ {g = weakenBase γ} x .fst C.⋆_)
                (sym (C.⋆IdL _))
              ∙ cong (λ z → z .snd .fst) (W∀.βᴰ' x)
              ∙ cong (C._⋆ h .fst) (C.⋆IdL _)
              where
              x = Graphsl.reind e (Wc.πⱽ Graphsl.⋆ᴰ h)

          yoRec≡forward : ∀ h
            → yoRecⱽ (∫CᴰslGraphReind R) ∀Spec instElt .PshHom.N-ob
              (Δ , c , γ) h ≡ forward h
          yoRec≡forward h = ∫CᴰslGraph≡ R refl
            ( cong (C._⋆ ∀ε .fst)
                (weaken-unique h _ (weakenβ₁ h)
                  (W∀.introᴰ {g = weakenBase γ} _ .snd))
            ∙ C.⋆Assoc _ _ _)

      open UniversalElementⱽ'

      UniversalQuantifierUE∫CᴰslGraph :
        UniversalElementⱽ' (∫CᴰslGraphReind R) Γ ∀Spec
      UniversalQuantifierUE∫CᴰslGraph .vertexⱽ = ∀ob
      UniversalQuantifierUE∫CᴰslGraph .elementⱽ = instElt
      UniversalQuantifierUE∫CᴰslGraph .universalⱽ (Δ , c , γ) .fst =
        backward c γ
      UniversalQuantifierUE∫CᴰslGraph .universalⱽ (Δ , c , γ) .snd .fst g =
        yoRec≡forward c γ (backward c γ g) ∙ forward-backward c γ g
      UniversalQuantifierUE∫CᴰslGraph .universalⱽ (Δ , c , γ) .snd .snd h =
        cong (backward c γ) (yoRec≡forward c γ h) ∙ backward-forward c γ h

      UniversalQuantifier∫CᴰslGraph : UniversalQuantifier (∫CᴰslGraphReind R) A
        -×A
        (λ Δ yᴰ → isFibration∫CᴰslGraph R pbs yᴰ (Δ bp.×a) bp.π₁) Aᴰ
      UniversalQuantifier∫CᴰslGraph .fst = ∀ob
      UniversalQuantifier∫CᴰslGraph .snd =
        improvePshIso (REPRⱽ UniversalQuantifierUE∫CᴰslGraph .snd)
          ( (λ (Δ , c , γ) → forward c γ)
          , funExt λ _ → funExt λ h → yoRec≡forward _ _ h)
          ((λ (Δ , c , γ) → backward c γ) , refl)

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (R : C o-[ ℓS ]-* D)
  (bp : BinProducts D)
  (pbs : ∀ {c d d'} (r : ⟨ R ⟅ c , d ⟆b ⟩) (g : D [ d' , d ])
    → UniversalElement C (GraphPullbackPsh R r g))
  where
  private
    module bp = BinProductsNotation bp
    module Graphsl = ChosenReindNotation (∫CᴰslGraphReind R)

  UniversalQuantifiers∫CᴰslGraph :
    (∀ {Δ Γ} A (c : Graphsl.ob[ Δ ]) (γ : D [ Δ , Γ ])
      → isIso C (comparison R pbs (λ c → bp (c , A)) c γ .fst))
    → (∀ {Γ A} (Aᴰ : Graphsl.ob[ Γ bp.× A ])
      → UniversalElement (ElementFiber R Γ)
        (WeakeningPsh R pbs (λ c → bp (c , A)) Aᴰ))
    → UniversalQuantifiers (∫CᴰslGraphReind R) bp (isFibration∫CᴰslGraph R pbs)
  UniversalQuantifiers∫CᴰslGraph bc ra {A = A} Aᴰ =
    UniversalQuantifier∫CᴰslGraph R pbs (λ c → bp (c , A)) (bc A) Aᴰ (ra Aᴰ)
