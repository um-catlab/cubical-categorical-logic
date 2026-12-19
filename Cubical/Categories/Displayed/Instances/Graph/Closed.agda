{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Graph.Closed where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Bifunctor
open import Cubical.Categories.Profunctor.Relator
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.TotalCategory using (∫C)
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Constructions.BinProduct.Base
  using (_×Psh_)
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Exponentials.Small
open import
  Cubical.Categories.Presheaf.Constructions.BinProduct.LocalRepresentability
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.Exponential
open import Cubical.Categories.Displayed.Instances.Graph.Base using (Graph)
open import Cubical.Categories.Displayed.Instances.Graph.Presheaf using (Element)
open import Cubical.Categories.Displayed.Instances.Graph.Fibration
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryL

private
  variable
    ℓC ℓC' ℓD ℓD' ℓS : Level

open Iso
open PshHom
open PshIso
open UniversalElement

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (R : C o-[ ℓS ]-* D)
  (bps : ∀ d → BinProducts (∫C (Element (appR R d)))) where
  private
    module C = Category C
    module D = Category D
    module Graphsl = Fibers (∫Cᴰsl (Graph R))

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

    Element≡ : ∀ {d} {x y} {f g : ∫C (Element (appR R d)) [ x , y ]}
      → f .fst ≡ g .fst → f ≡ g
    Element≡ {d} {x = x} = ΣPathPProp (λ _ → str (R ⟅ x .fst , d ⟆b) _ _)

    module _ {d} {p q : ∫C (Element (appR R d)) .Category.ob}
      (P : BinProduct (∫C (Element (appR R d))) (p , q)) where
      private
        module P = BinProductNotation P

      ×ext : ∀ {Z} (u v : C [ Z , P.vert .fst ])
        → u C.⋆ P.π₁ .fst ≡ v C.⋆ P.π₁ .fst
        → u C.⋆ P.π₂ .fst ≡ v C.⋆ P.π₂ .fst
        → u ≡ v
      ×ext u v e₁ e₂ = cong fst (P.,p-extensionality
        {f = u , refl}
        {g = v , cong (R ⟪ v ⟫l) (sym (P.π₁ .snd))
          ∙ sym (L-seq v (P.π₁ .fst) (p .snd))
          ∙ cong (λ m → (R ⟪ m ⟫l) (p .snd)) (sym e₁)
          ∙ L-seq u (P.π₁ .fst) (p .snd)
          ∙ cong (R ⟪ u ⟫l) (P.π₁ .snd)}
        (Element≡ e₁) (Element≡ e₂))

  module _ {x} (a : Graphsl.ob[ x ]) {Γ} (c : Graphsl.ob[ Γ ]) (k : D [ Γ , x ])
    where
    private
      module W = BinProductNotation
        (bps x ((c .fst , (R ⟪ k ⟫r) (c .snd)) , a))

      Wᴰ : Graphsl.ob[ Γ ]
      Wᴰ = W.vert .fst , (R ⟪ W.π₁ .fst ⟫l) (c .snd)

      E = ∫C (Element (appR R x))
      module E = Category E

      src : ∀ {Δ} (d : Graphsl.ob[ Δ ]) (g : D [ Δ , Γ ]) → E.ob
      src d g = d .fst , (R ⟪ g D.⋆ k ⟫r) (d .snd)

      pair : ∀ {Δ} {d : Graphsl.ob[ Δ ]} {g : D [ Δ , Γ ]}
        → Graphsl.Hom[ g ][ d , c ] → Graphsl.Hom[ g D.⋆ k ][ d , a ]
        → E [ src d g , W.vert ]
      pair {d = d} {g} h₁ h₂ = (h₁ .fst , RL-commute (h₁ .fst) k (c .snd)
          ∙ cong (R ⟪ k ⟫r) (h₁ .snd) ∙ sym (R-seq g k (d .snd))) W.,p h₂

      toE : ∀ {Δ} {d : Graphsl.ob[ Δ ]} {g : D [ Δ , Γ ]}
        → Graphsl.Hom[ g ][ d , Wᴰ ] → E [ src d g , W.vert ]
      toE {d = d} {g} h .fst = h .fst
      toE {d = d} {g} h .snd =
        cong (R ⟪ h .fst ⟫l) (sym (W.π₁ .snd))
        ∙ cong (R ⟪ h .fst ⟫l) (RL-commute (W.π₁ .fst) k (c .snd))
        ∙ RL-commute (h .fst) k _
        ∙ cong (R ⟪ k ⟫r) (h .snd)
        ∙ sym (R-seq g k (d .snd))

      isos : ∀ ((Δ , d , g) : (∫Cᴰsl (Graph R) / (D [-, Γ ])) .Category.ob)
        → Iso (Graphsl.Hom[ g ][ d , Wᴰ ])
              (Graphsl.Hom[ g ][ d , c ] × Graphsl.Hom[ g D.⋆ k ][ d , a ])
      isos _ .fun h .fst .fst = h .fst C.⋆ W.π₁ .fst
      isos _ .fun h .fst .snd = L-seq (h .fst) (W.π₁ .fst) (c .snd) ∙ h .snd
      isos _ .fun h .snd .fst = h .fst C.⋆ W.π₂ .fst
      isos _ .fun h .snd .snd = L-seq (h .fst) (W.π₂ .fst) (a .snd)
        ∙ cong (R ⟪ h .fst ⟫l) (W.π₂ .snd) ∙ toE h .snd
      isos _ .inv (h₁ , h₂) .fst = pair h₁ h₂ .fst
      isos _ .inv (h₁ , h₂) .snd =
        sym (L-seq (pair h₁ h₂ .fst) (W.π₁ .fst) (c .snd))
        ∙ cong (λ m → (R ⟪ m ⟫l) (c .snd)) (cong fst W.×β₁)
        ∙ h₁ .snd
      isos _ .sec (h₁ , h₂) = ΣPathP
        ( ∫CᴰslGraph≡ R refl (cong fst W.×β₁)
        , ∫CᴰslGraph≡ R refl (cong fst W.×β₂))
      isos _ .ret h = ∫CᴰslGraph≡ R refl
        (cong fst (W.,p≡ {g = toE h} (Element≡ refl) (Element≡ refl)))

    AllLRⱽ∫CᴰslGraph : Representableⱽ (∫Cᴰsl (Graph R)) Γ
      ((∫Cᴰsl (Graph R) [-][-, c ])
        ×Psh reindPshᴰNatTrans (yoRec (D [-, x ]) k) (∫Cᴰsl (Graph R) [-][-, a ]))
    AllLRⱽ∫CᴰslGraph .fst = Wᴰ
    AllLRⱽ∫CᴰslGraph .snd = Isos→PshIso isos λ _ _ _ h → ΣPathP
      ( ∫CᴰslGraph≡ R refl
        ( cong (C._⋆ W.π₁ .fst) (∫CᴰslGraph-reind-fst R _ _)
        ∙ C.⋆Assoc _ _ _
        ∙ sym (∫CᴰslGraph-reind-fst R _ _))
      , ∫CᴰslGraph≡ R refl
        ( cong (C._⋆ W.π₂ .fst) (∫CᴰslGraph-reind-fst R _ _)
        ∙ C.⋆Assoc _ _ _
        ∙ sym (∫CᴰslGraph-reind-fst R _ _)))

  module _ (exps : ∀ d → AllExponentiable (∫C (Element (appR R d))) (bps d)) where

    module _ {x} (a b : Graphsl.ob[ x ]) where
      private
        S = ∫C (Element (appR R x))
        module S = Category S
        module X = UniversalElementNotation (exps x a b)
        E = X.vertex
        LRa = LRⱽObᴰ→LRⱽ (∫Cᴰsl (Graph R)) (a , AllLRⱽ∫CᴰslGraph a)
        ues = LocallyRepresentableⱽ→LocallyRepresentable (LRa .snd)
        module LRu (c : (∫Cᴰsl (Graph R) / (D [-, x ])) .Category.ob) =
          UniversalElementNotation (ues c)
        module Pa = PresheafᴰNotation (∫Cᴰsl (Graph R)) (D [-, x ]) (LRa .fst)
        ×LR = ×LRⱽPshᴰ LRa
        Q = LRa ⇒ⱽPshSmall (∫Cᴰsl (Graph R) [-][-, b ])
        module Q = PresheafNotation Q

        expT : ∀ {Z} → S [ Z , E ] → S [ bps x (Z , a) .vertex , b ]
        expT {Z} h = X.asPshIso .trans .N-ob Z h

        module _ {Γ} (c : Graphsl.ob[ Γ ]) (k : D [ Γ , x ]) where
          Φc : S.ob
          Φc = c .fst , (R ⟪ k ⟫r) (c .snd)

          module W = BinProductNotation (bps x (Φc , a))

          ε₁ = LRu.element (Γ , c , k) .fst
          ε₂ = LRu.element (Γ , c , k) .snd

          εfst₁ : ε₁ .snd .fst .fst ≡ W.π₁ .fst
          εfst₁ = C.⋆IdL _

          εfst₂ : ε₂ .fst ≡ W.π₂ .fst
          εfst₂ = cong (λ z → z .snd .fst) (Pa.reind-filler⁻ _) ∙ C.⋆IdL _

        isos : ∀ ((Γ , c , k) : (∫Cᴰsl (Graph R) / (D [-, x ])) .Category.ob)
          → Iso (Graphsl.Hom[ k ][ c , E ]) Q.p[ Γ , c , k ]
        isos (Γ , c , k) .fun h .fst = expT h .fst
        isos (Γ , c , k) .fun h .snd = expT h .snd
          ∙ sym (W.π₁ c k .snd) ∙ RL-commute (W.π₁ c k .fst) k (c .snd)
        isos (Γ , c , k) .inv g = X.intro (g .fst , g .snd
          ∙ sym (RL-commute (W.π₁ c k .fst) k (c .snd)) ∙ W.π₁ c k .snd)
        isos (Γ , c , k) .sec g = ∫CᴰslGraph≡ R refl (cong fst X.β)
        isos (Γ , c , k) .ret h = cong X.intro (Element≡ refl) ∙ sym X.η

        module _ {Δ Γ} {d : Graphsl.ob[ Δ ]} {c : Graphsl.ob[ Γ ]}
          {k' : D [ Δ , x ]} {k : D [ Γ , x ]}
          (f : (∫Cᴰsl (Graph R) / (D [-, x ])) [ (Δ , d , k') , (Γ , c , k) ])
          where
          private
            LTotal = ×LR .Functor.F-hom f
            L = LTotal .snd .fst

            Φγ : S [ Φc d k' , Φc c k ]
            Φγ .fst = f .snd .fst .fst
            Φγ .snd =
              RL-commute (f .snd .fst .fst) k (c .snd)
              ∙ cong (R ⟪ k ⟫r) (f .snd .fst .snd)
              ∙ sym (R-seq (f .fst) k (d .snd))
              ∙ cong (λ m → (R ⟪ m ⟫r) (d .snd)) (f .snd .snd)

            LRβ = LRu.β (Γ , c , k)
              {p = Category._⋆_ (∫Cᴰsl (Graph R) / (D [-, x ])) (ε₁ d k') f
                 , ε₂ d k'}

            LRF = LRPsh→Functor ((S [-, a ]) , λ Z → bps x (Z , a))

            sliceβ = UniversalElementNotation.β (bps x (Φc c k , a))
              {p = bps x (Φc d k' , a) .element .fst S.⋆ Φγ
                 , bps x (Φc d k' , a) .element .snd}

            LRF≡×LR : LRF .Functor.F-hom Φγ .fst ≡ L .fst
            LRF≡×LR = ×ext (bps x (Φc c k , a)) _ _
              ( cong (λ u → u .fst .fst) sliceβ
              ∙ cong (C._⋆ Φγ .fst) (sym (εfst₁ d k'))
              ∙ sym (cong (λ u → u .fst .snd .fst .fst) LRβ)
              ∙ cong (L .fst C.⋆_) (εfst₁ c k))
              ( cong (λ u → u .snd .fst) sliceβ
              ∙ sym (εfst₂ d k')
              ∙ sym ( sym (∫CᴰslGraph-reind-fst R _ _)
                    ∙ cong (λ u → u .snd .fst) LRβ)
              ∙ cong (L .fst C.⋆_) (εfst₂ c k))

          nat : (h : Graphsl.Hom[ k ][ c , E ])
            → isos (Δ , d , k') .fun ((∫Cᴰsl (Graph R) [-][-, E ]) .Functor.F-hom f h)
              ≡ Q .Functor.F-hom f (isos (Γ , c , k) .fun h)
          nat h = ∫CᴰslGraph≡ R refl
            ( cong (λ u → expT u .fst)
                (Element≡
                  {f = Graphsl.reind (f .snd .snd) (f .snd .fst Graphsl.⋆ᴰ h)}
                  {g = Φγ S.⋆ h} (∫CᴰslGraph-reind-fst R _ _))
            ∙ cong fst (X.asPshIso .trans .N-hom _ _ Φγ h)
            ∙ cong (C._⋆ expT h .fst) LRF≡×LR
            ∙ sym (∫CᴰslGraph-reind-fst R _ _))

      Exponentialⱽ∫CᴰslGraph :
        Exponentialⱽ (∫Cᴰsl (Graph R)) (a , AllLRⱽ∫CᴰslGraph a) b
      Exponentialⱽ∫CᴰslGraph .fst = E
      Exponentialⱽ∫CᴰslGraph .snd = Isos→PshIso isos λ _ _ f h → nat f h
