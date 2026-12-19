{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Graph.Fibration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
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
open import Cubical.Categories.Limits.Pullback.Alt
  using (Pullbacks ; module PullbackNotation)

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.Graph.Base using (Graph)
open import Cubical.Categories.Displayed.Instances.Graph.Presheaf using (Element)
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryL

private
  variable
    ℓC ℓC' ℓD ℓD' ℓS : Level

open Functor
open Iso
open PshHom
open PshIso
open UniversalElement

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (R : C o-[ ℓS ]-* D) where
  private
    module C = Category C
    module D = Category D
    module Graphsl = Fibers (∫Cᴰsl (Graph R))
    module Graphsl^op = Fibers (∫Cᴰsl (Graph R) ^opᴰ)

  ∫CᴰslGraph≡ : ∀ {d d'} {g g' : D [ d , d' ]} {a b} (q : g ≡ g')
    {φ : Graphsl.Hom[ g ][ a , b ]} {ψ : Graphsl.Hom[ g' ][ a , b ]}
    → φ .fst ≡ ψ .fst → PathP (λ i → Graphsl.Hom[ q i ][ a , b ]) φ ψ
  ∫CᴰslGraph≡ q p i .fst = p i
  ∫CᴰslGraph≡ {d' = d'} {a = a} {b} q {φ} {ψ} p i .snd =
    isProp→PathP
      (λ i → str (R ⟅ a .fst , d' ⟆b)
        ((R ⟪ p i ⟫l) (b .snd)) ((R ⟪ q i ⟫r) (a .snd)))
      (φ .snd) (ψ .snd) i

  ∫CᴰslGraph-reind-fst : ∀ {d d'} {g g' : D [ d , d' ]} {a b} (e : g ≡ g')
    (φ : Graphsl.Hom[ g ][ a , b ]) → Graphsl.reind e φ .fst ≡ φ .fst
  ∫CᴰslGraph-reind-fst e φ =
    cong (λ z → z .snd .fst) (sym (Graphsl.reind-filler e))

  ∫CᴰslGraph^op-reind-fst : ∀ {d d'} {g g' : D [ d' , d ]} {a b} (e : g ≡ g')
    (φ : Graphsl^op.Hom[ g ][ a , b ]) → Graphsl^op.reind e φ .fst ≡ φ .fst
  ∫CᴰslGraph^op-reind-fst e φ =
    cong (λ z → z .snd .fst) (sym (Graphsl^op.reind-filler e))

  module _ {d} (q : Graphsl.ob[ d ]) d' (g : D [ d , d' ]) where
    private
      isos : ∀ ((Γ , c , h) : ((∫Cᴰsl (Graph R) ^opᴰ) / ((D ^op) [-, d' ]))
          .Category.ob)
        → Iso (Graphsl.Hom[ h ][ (q .fst , (R ⟪ g ⟫r) (q .snd)) , c ])
              (Graphsl.Hom[ g D.⋆ h ][ q , c ])
      isos _ .fun φ = φ .fst ,
        φ .snd ∙ sym (funExt⁻ (R .Bifunctor.Bif-R-seq _ _) _)
      isos _ .inv φ = φ .fst ,
        φ .snd ∙ funExt⁻ (R .Bifunctor.Bif-R-seq _ _) _
      isos _ .sec φ = ∫CᴰslGraph≡ refl refl
      isos _ .ret φ = ∫CᴰslGraph≡ refl refl

    OpcartesianLift∫CᴰslGraph : CartesianLift (∫Cᴰsl (Graph R) ^opᴰ) g q
    OpcartesianLift∫CᴰslGraph .fst = q .fst , (R ⟪ g ⟫r) (q .snd)
    OpcartesianLift∫CᴰslGraph .snd = Isos→PshIso isos λ _ _ _ φ →
      ∫CᴰslGraph≡ refl
        (∫CᴰslGraph^op-reind-fst _ _ ∙ sym (∫CᴰslGraph^op-reind-fst _ _))

  isOpfibration∫CᴰslGraph : isFibration (∫Cᴰsl (Graph R) ^opᴰ)
  isOpfibration∫CᴰslGraph q d' g = OpcartesianLift∫CᴰslGraph q d' g

  module _ (ue : ∀ d → UniversalElement C (appR R d)) where
    private
      module ue d = UniversalElementNotation (ue d)

    Terminalsⱽ∫CᴰslGraph : Terminalsⱽ (∫Cᴰsl (Graph R))
    Terminalsⱽ∫CᴰslGraph d .fst = ue d .vertex , ue d .element
    Terminalsⱽ∫CᴰslGraph d .snd .trans .N-ob _ _ = tt
    Terminalsⱽ∫CᴰslGraph d .snd .trans .N-hom _ _ _ _ = refl
    Terminalsⱽ∫CᴰslGraph d .snd .nIso (Γ , c , k) .fst _ =
      ue.intro d ((R ⟪ k ⟫r) (c .snd)) , ue.β d
    Terminalsⱽ∫CᴰslGraph d .snd .nIso _ .snd .fst _ = refl
    Terminalsⱽ∫CᴰslGraph d .snd .nIso _ .snd .snd φ =
      ∫CᴰslGraph≡ refl (sym (cong (ue.intro d) (φ .snd)) ∙ sym (ue.η d))

  module _ {c d d'} (r : ⟨ R ⟅ c , d ⟆b ⟩) (g : D [ d' , d ]) where
    GraphPullbackPsh : Presheaf C (ℓ-max ℓC' ℓS)
    GraphPullbackPsh .F-ob Γ =
      (Σ[ k ∈ C [ Γ , c ] ] Σ[ s ∈ ⟨ R ⟅ Γ , d' ⟆b ⟩ ]
        ((R ⟪ k ⟫l) r ≡ (R ⟪ g ⟫r) s))
      , isSetΣ C.isSetHom λ _ → isSetΣ (str (R ⟅ _ , d' ⟆b)) λ _ →
          isProp→isSet (str (R ⟅ _ , d ⟆b) _ _)
    GraphPullbackPsh .F-hom h (k , s , sq) = h C.⋆ k , (R ⟪ h ⟫l) s ,
      funExt⁻ (R .Bifunctor.Bif-L-seq k h) r
      ∙ cong (R ⟪ h ⟫l) sq
      ∙ funExt⁻ (Bif-RL-commute R h g) s
    GraphPullbackPsh .F-id = funExt λ _ → ΣPathP (C.⋆IdL _ ,
      ΣPathPProp (λ _ → str (R ⟅ _ , d ⟆b) _ _)
        (funExt⁻ (R .Bifunctor.Bif-L-id) _))
    GraphPullbackPsh .F-seq h h' = funExt λ _ → ΣPathP (C.⋆Assoc _ _ _ ,
      ΣPathPProp (λ _ → str (R ⟅ _ , d ⟆b) _ _)
        (funExt⁻ (R .Bifunctor.Bif-L-seq h h') _))

  module _ {d} (q : Graphsl.ob[ d ]) d' (g : D [ d' , d ])
    (ue : UniversalElement C (GraphPullbackPsh (q .snd) g)) where
    private
      module ue = UniversalElementNotation ue
      π₁ = ue.element .fst
      π₂ = ue.element .snd .fst

      liftOb : Graphsl.ob[ d' ]
      liftOb = ue.vertex , π₂

      isos : ∀ ((Γ , c , h) : (∫Cᴰsl (Graph R) / (D [-, d' ])) .Category.ob)
        → Iso (Graphsl.Hom[ h ][ c , liftOb ])
              (Graphsl.Hom[ h D.⋆ g ][ c , q ])
      isos _ .fun φ .fst = φ .fst C.⋆ π₁
      isos (Γ , c , h) .fun φ .snd =
        funExt⁻ (R .Bifunctor.Bif-L-seq π₁ (φ .fst)) (q .snd)
        ∙ cong (R ⟪ φ .fst ⟫l) (ue.element .snd .snd)
        ∙ funExt⁻ (Bif-RL-commute R (φ .fst) g) π₂
        ∙ cong (R ⟪ g ⟫r) (φ .snd)
        ∙ sym (funExt⁻ (R .Bifunctor.Bif-R-seq h g) (c .snd))
      isos (Γ , c , h) .inv ψ .fst = ue.intro (ψ .fst , (R ⟪ h ⟫r) (c .snd) ,
        ψ .snd ∙ funExt⁻ (R .Bifunctor.Bif-R-seq h g) (c .snd))
      isos _ .inv ψ .snd = cong (λ z → z .snd .fst) ue.β
      isos _ .sec ψ = ∫CᴰslGraph≡ refl (cong fst ue.β)
      isos _ .ret φ = ∫CᴰslGraph≡ refl
        (cong ue.intro (ΣPathP (refl , ΣPathPProp
          (λ _ → str (R ⟅ _ , d ⟆b) _ _) (sym (φ .snd)))) ∙ sym ue.η)

    CartesianLift∫CᴰslGraph : CartesianLift (∫Cᴰsl (Graph R)) g q
    CartesianLift∫CᴰslGraph .fst = liftOb
    CartesianLift∫CᴰslGraph .snd = Isos→PshIso isos λ _ _ _ φ →
      ∫CᴰslGraph≡ refl
        ( cong (C._⋆ π₁) (∫CᴰslGraph-reind-fst _ _)
        ∙ C.⋆Assoc _ _ _
        ∙ sym (∫CᴰslGraph-reind-fst _ _))

  isFibration∫CᴰslGraph :
    (∀ {c d d'} (r : ⟨ R ⟅ c , d ⟆b ⟩) (g : D [ d' , d ])
      → UniversalElement C (GraphPullbackPsh r g))
    → isFibration (∫Cᴰsl (Graph R))
  isFibration∫CᴰslGraph ues q d' g =
    CartesianLift∫CᴰslGraph q d' g (ues (q .snd) g)

  module _ (ue : ∀ d → UniversalElement C (appR R d)) (pb : Pullbacks C)
    (intro⋆ : ∀ {c c' d} (k : C [ c' , c ]) (r : ⟨ R ⟅ c , d ⟆b ⟩)
      → k C.⋆ UniversalElementNotation.intro (ue d) r
        ≡ UniversalElementNotation.intro (ue d) ((R ⟪ k ⟫l) r))
    where
    private
      module ue d = UniversalElementNotation (ue d)
      ε : ∀ d → ⟨ R ⟅ ue.vertex d , d ⟆b ⟩
      ε d = ue.element d

    module _
      (Uhom : ∀ {d d'} → D [ d' , d ] → C [ ue.vertex d' , ue.vertex d ])
      (Uhom≡ : ∀ {d d'} (g : D [ d' , d ])
        → Uhom g ≡ ue.intro d ((R ⟪ g ⟫r) (ε d')))
      (Uhom⋆ : ∀ {c d d'} (g : D [ d' , d ]) (s : ⟨ R ⟅ c , d' ⟆b ⟩)
        → ue.intro d' s C.⋆ Uhom g ≡ ue.intro d ((R ⟪ g ⟫r) s))
      (elt : ∀ {c d} → C [ c , ue.vertex d ] → ⟨ R ⟅ c , d ⟆b ⟩)
      (elt≡ : ∀ {c d} (k : C [ c , ue.vertex d ]) → elt k ≡ (R ⟪ k ⟫l) (ε d))
      {c d d'} (r : ⟨ R ⟅ c , d ⟆b ⟩) (g : D [ d' , d ]) where
      private
        module P = PullbackNotation (pb (ue.intro d r) (Uhom g))

        L-seq : ∀ {a b e d₀} (f : C [ a , b ]) (f' : C [ b , e ])
          (x : ⟨ R ⟅ e , d₀ ⟆b ⟩)
          → (R ⟪ f C.⋆ f' ⟫l) x ≡ (R ⟪ f ⟫l) ((R ⟪ f' ⟫l) x)
        L-seq f f' = funExt⁻ (R .Bifunctor.Bif-L-seq f' f)

        RL-commute : ∀ {a b e e'} (f : C [ a , b ]) (h : D [ e , e' ]) x
          → (R ⟪ f ⟫l) ((R ⟪ h ⟫r) x) ≡ (R ⟪ h ⟫r) ((R ⟪ f ⟫l) x)
        RL-commute f h = funExt⁻ (Bif-RL-commute R f h)

        Uhomβ : (R ⟪ Uhom g ⟫l) (ε d) ≡ (R ⟪ g ⟫r) (ε d')
        Uhomβ = cong (λ m → (R ⟪ m ⟫l) (ε d)) (Uhom≡ g) ∙ ue.β d

        square : ∀ {Γ} (k : C [ Γ , c ]) (l : C [ Γ , ue.vertex d' ])
          → k C.⋆ ue.intro d r ≡ l C.⋆ Uhom g
          → (R ⟪ k ⟫l) r ≡ (R ⟪ g ⟫r) (elt l)
        square k l e =
          cong (R ⟪ k ⟫l) (sym (ue.β d))
          ∙ sym (L-seq k (ue.intro d r) (ε d))
          ∙ cong (λ m → (R ⟪ m ⟫l) (ε d)) e
          ∙ L-seq l (Uhom g) (ε d)
          ∙ cong (R ⟪ l ⟫l) Uhomβ
          ∙ RL-commute l g (ε d')
          ∙ cong (R ⟪ g ⟫r) (sym (elt≡ l))

      RightAdjointPullback : UniversalElement C (GraphPullbackPsh r g)
      RightAdjointPullback .vertex = P.vert
      RightAdjointPullback .element =
        P.pbπ₁ , elt P.pbπ₂ , square P.pbπ₁ P.pbπ₂ P.pbCommutes
      RightAdjointPullback .universal Γ = isoToIsEquiv (iso _
        (λ (k , s , sq) → P.pbIntro k (ue.intro d' s)
          (intro⋆ k r ∙ cong (ue.intro d) sq ∙ sym (Uhom⋆ g s)))
        (λ (k , s , sq) → ΣPathP (P.pbβ₁ , ΣPathPProp
          (λ _ → str (R ⟅ _ , d ⟆b) _ _)
          (cong (R ⟪ _ ⟫l) (elt≡ P.pbπ₂)
          ∙ sym (L-seq {d₀ = d'} _ P.pbπ₂ (ε d'))
          ∙ cong (λ m → (R ⟪ m ⟫l) (ε d')) P.pbβ₂ ∙ ue.β d')))
        (λ h → P.pbIntro≡ refl
          (ue.intro≡ d' (cong (R ⟪ h ⟫l) (elt≡ P.pbπ₂)
            ∙ sym (L-seq h P.pbπ₂ (ε d'))))))

    module _
      (elt : ∀ {c d} → C [ c , ue.vertex d ] → ⟨ R ⟅ c , d ⟆b ⟩)
      (elt≡ : ∀ {c d} (k : C [ c , ue.vertex d ]) → elt k ≡ (R ⟪ k ⟫l) (ε d))
      where
      module _ {d} (a b : Graphsl.ob[ d ]) where
        private
          module P = PullbackNotation
            (pb (ue.intro d (a .snd)) (ue.intro d (b .snd)))

          Lseq : ∀ {x y z d₀} (f : C [ x , y ]) (f' : C [ y , z ])
            (r : ⟨ R ⟅ z , d₀ ⟆b ⟩)
            → (R ⟪ f C.⋆ f' ⟫l) r ≡ (R ⟪ f ⟫l) ((R ⟪ f' ⟫l) r)
          Lseq f f' = funExt⁻ (R .Bifunctor.Bif-L-seq f' f)

          viaε : ∀ {x c} (k : C [ x , c ]) (r : ⟨ R ⟅ c , d ⟆b ⟩)
            → (R ⟪ k ⟫l) r ≡ (R ⟪ k C.⋆ ue.intro d r ⟫l) (ε d)
          viaε k r = cong (R ⟪ k ⟫l) (sym (ue.β d)) ∙ sym (Lseq k _ (ε d))

          ElementHom≡ : ∀ {x y} {f g : ∫C (Element (appR R d)) [ x , y ]}
            → f .fst ≡ g .fst → f ≡ g
          ElementHom≡ {x = x} = ΣPathPProp (λ _ → str (R ⟅ x .fst , d ⟆b) _ _)

          vert≡ : elt P.pbπ ≡ (R ⟪ P.pbπ₁ ⟫l) (a .snd)
          vert≡ = elt≡ P.pbπ
            ∙ cong (λ m → (R ⟪ m ⟫l) (ε d))
              (sym (BinProductNotation.π₁
                (pb (ue.intro d (a .snd)) (ue.intro d (b .snd))) .snd))
            ∙ sym (viaε P.pbπ₁ (a .snd))

        RightAdjointBinProduct : BinProduct (∫C (Element (appR R d))) (a , b)
        RightAdjointBinProduct .vertex = P.vert , elt P.pbπ
        RightAdjointBinProduct .element .fst = P.pbπ₁ , sym vert≡
        RightAdjointBinProduct .element .snd .fst = P.pbπ₂
        RightAdjointBinProduct .element .snd .snd =
          viaε P.pbπ₂ (b .snd)
          ∙ cong (λ m → (R ⟪ m ⟫l) (ε d)) (sym P.pbCommutes)
          ∙ sym (viaε P.pbπ₁ (a .snd))
          ∙ sym vert≡
        RightAdjointBinProduct .universal w = isoToIsEquiv (iso _
          (λ ((h₁ , e₁) , (h₂ , e₂)) →
            P.pbIntro h₁ h₂ (intro⋆ h₁ (a .snd)
              ∙ cong (ue.intro d) (e₁ ∙ sym e₂) ∙ sym (intro⋆ h₂ (b .snd)))
            , cong (R ⟪ _ ⟫l) vert≡
              ∙ sym (Lseq _ P.pbπ₁ (a .snd))
              ∙ cong (λ m → (R ⟪ m ⟫l) (a .snd)) P.pbβ₁
              ∙ e₁)
          (λ _ → ΣPathP (ElementHom≡ P.pbβ₁ , ElementHom≡ P.pbβ₂))
          (λ h → ElementHom≡ (P.pbIntro≡ refl refl)))

      RightAdjointBinProducts : ∀ d → BinProducts (∫C (Element (appR R d)))
      RightAdjointBinProducts d (a , b) = RightAdjointBinProduct a b

  module _ {d} (a b : Graphsl.ob[ d ])
    (pab : BinProduct (∫C (Element (appR R d))) (a , b)) where
    private
      pIso = UniversalElementNotation.asPshIso pab

    BinProductⱽ∫CᴰslGraph : BinProductⱽ (∫Cᴰsl (Graph R)) a b
    BinProductⱽ∫CᴰslGraph .fst = pab .vertex
    BinProductⱽ∫CᴰslGraph .snd .trans .N-ob (Γ , c , k) =
      pIso .trans .N-ob (c .fst , (R ⟪ k ⟫r) (c .snd))
    BinProductⱽ∫CᴰslGraph .snd .trans .N-hom
      (Δ , c' , k') (Γ , c , k) (γ , γᴰ , e) h =
      cong (pIso .trans .N-ob (c' .fst , (R ⟪ k' ⟫r) (c' .snd)))
        (∫CᴰslGraph≡ refl (∫CᴰslGraph-reind-fst e _))
      ∙ pIso .trans .N-hom _ _ σ h
      ∙ ΣPathP
        ( ∫CᴰslGraph≡ refl (sym (∫CᴰslGraph-reind-fst e _))
        , ∫CᴰslGraph≡ refl (sym (∫CᴰslGraph-reind-fst e _)))
      where
      σ : ∫C (Element (appR R d))
        [ (c' .fst , (R ⟪ k' ⟫r) (c' .snd)) , (c .fst , (R ⟪ k ⟫r) (c .snd)) ]
      σ .fst = γᴰ .fst
      σ .snd =
        funExt⁻ (Bif-RL-commute R (γᴰ .fst) k) (c .snd)
        ∙ cong (R ⟪ k ⟫r) (γᴰ .snd)
        ∙ sym (funExt⁻ (R .Bifunctor.Bif-R-seq γ k) (c' .snd))
        ∙ cong (λ m → (R ⟪ m ⟫r) (c' .snd)) e
    BinProductⱽ∫CᴰslGraph .snd .nIso (Γ , c , k) =
      pIso .nIso (c .fst , (R ⟪ k ⟫r) (c .snd))
