{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Closed where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Constructions.BinProduct.Base
  using (_×Psh_)
open import
  Cubical.Categories.Presheaf.Constructions.BinProduct.LocalRepresentability
open import Cubical.Categories.Limits.Pullback.Alt
  using (Pullbacks; Slice; Slice≡; module PullbackNotation)
open import Cubical.Categories.Limits.LocallyCartesianClosed.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.Exponential
open import Cubical.Categories.Displayed.Instances.Codomain.Base

private
  variable
    ℓC ℓC' : Level

open Iso
open PshHom
open PshIso
open UniversalElement

module _ {C : Category ℓC ℓC'} (pb : Pullbacks C) where
  private
    module C = Category C
    module Cod = Fibers (Codomain C)

  module _ {x} (a : Cod.ob[ x ]) {Γ} (c : Cod.ob[ Γ ]) (k : C [ Γ , x ])
    where
    private
      W = pb (c .snd C.⋆ k) (a .snd)
      module W = PullbackNotation W

      Wᴰ : Cod.ob[ Γ ]
      Wᴰ = W.vert , W.pbπ₁ C.⋆ c .snd

      isos : ∀ ((Δ , d , g) : (Codomain C / (C [-, Γ ])) .Category.ob)
        → Iso (Cod.Hom[ g ][ d , Wᴰ ])
              (Cod.Hom[ g ][ d , c ] × Cod.Hom[ g C.⋆ k ][ d , a ])
      isos _ .fun h .fst .fst = h .fst C.⋆ W.pbπ₁
      isos _ .fun h .fst .snd = C.⋆Assoc _ _ _ ∙ h .snd
      isos _ .fun h .snd .fst = h .fst C.⋆ W.pbπ₂
      isos _ .fun h .snd .snd =
        C.⋆Assoc _ _ _
        ∙ cong (h .fst C.⋆_) (sym W.pbCommutes)
        ∙ sym (C.⋆Assoc _ _ _)
        ∙ sym (C.⋆Assoc _ _ _)
        ∙ cong (C._⋆ k) (C.⋆Assoc _ _ _ ∙ h .snd)
        ∙ C.⋆Assoc _ _ _
      isos _ .inv (h₁ , h₂) .fst = W.pbIntro (h₁ .fst) (h₂ .fst)
        (sym (C.⋆Assoc _ _ _) ∙ cong (C._⋆ k) (h₁ .snd) ∙ C.⋆Assoc _ _ _
          ∙ sym (h₂ .snd))
      isos _ .inv (h₁ , h₂) .snd =
        sym (C.⋆Assoc _ _ _) ∙ cong (C._⋆ c .snd) W.pbβ₁ ∙ h₁ .snd
      isos _ .sec (h₁ , h₂) =
        ΣPathP (Codomain≡ C refl W.pbβ₁ , Codomain≡ C refl W.pbβ₂)
      isos _ .ret h = Codomain≡ C refl (W.pbExtensionality W.pbβ₁ W.pbβ₂)

    LRⱽCodomain : Representableⱽ (Codomain C) Γ
      ((Codomain C [-][-, c ])
        ×Psh reindPshᴰNatTrans (yoRec (C [-, x ]) k) (Codomain C [-][-, a ]))
    LRⱽCodomain .fst = Wᴰ
    LRⱽCodomain .snd = Isos→PshIso isos λ _ _ _ h → ΣPathP
      ( Codomain≡ C refl
        ( cong (C._⋆ W.pbπ₁) (Codomain-reind-fst C _ _)
        ∙ C.⋆Assoc _ _ _
        ∙ sym (Codomain-reind-fst C _ _))
      , Codomain≡ C refl
        ( cong (C._⋆ W.pbπ₂) (Codomain-reind-fst C _ _)
        ∙ C.⋆Assoc _ _ _
        ∙ sym (Codomain-reind-fst C _ _)))

  AllLRⱽCodomain : AllLRⱽ (Codomain C)
  AllLRⱽCodomain a c k = LRⱽCodomain a c k

module _ {C : Category ℓC ℓC'} (pb : Pullbacks C)
  (exps : SliceExponentials C pb) where
  private
    module C = Category C
    module Cod = Fibers (Codomain C)

  module _ {x} (a b : Cod.ob[ x ]) where
    private
      S = Slice C x
      module S = Category S
      module X = UniversalElementNotation (exps x a b)
      E = X.vertex
      LRa = LRⱽObᴰ→LRⱽ (Codomain C) (a , AllLRⱽCodomain pb a)
      ues = LocallyRepresentableⱽ→LocallyRepresentable (LRa .snd)
      module LRu (c : (Codomain C / (C [-, x ])) .Category.ob) =
        UniversalElementNotation (ues c)
      module Pa = PresheafᴰNotation (Codomain C) (C [-, x ]) (LRa .fst)
      ×LR = ×LRⱽPshᴰ LRa
      Q = LRa ⇒ⱽPshSmall (Codomain C [-][-, b ])
      module Q = PresheafNotation Q

      expT : ∀ {Z} → S [ Z , E ]
        → S [ SliceBinProducts C pb x (Z , a) .vertex , b ]
      expT {Z} h = X.asPshIso .trans .N-ob Z h

      module _ {Γ} (c : Cod.ob[ Γ ]) (k : C [ Γ , x ]) where
        Φc : S.ob
        Φc = c .fst , c .snd C.⋆ k

        module W = PullbackNotation (pb (c .snd C.⋆ k) (a .snd))

        Wπ : W.pbπ ≡ W.pbπ₁ C.⋆ (c .snd C.⋆ k)
        Wπ = sym (pb (c .snd C.⋆ k) (a .snd) .element .fst .snd)

        ε₁ = LRu.element (Γ , c , k) .fst
        ε₂ = LRu.element (Γ , c , k) .snd

        εfst₁ : ε₁ .snd .fst .fst ≡ W.pbπ₁
        εfst₁ = C.⋆IdL _

        εfst₂ : ε₂ .fst ≡ W.pbπ₂
        εfst₂ = cong (λ z → z .snd .fst) (Pa.reind-filler⁻ _) ∙ C.⋆IdL _

      isos : ∀ ((Γ , c , k) : (Codomain C / (C [-, x ])) .Category.ob)
        → Iso (Cod.Hom[ k ][ c , E ]) Q.p[ Γ , c , k ]
      isos (Γ , c , k) .fun h .fst = expT h .fst
      isos (Γ , c , k) .fun h .snd =
        expT h .snd ∙ Wπ c k ∙ sym (C.⋆Assoc _ _ _)
      isos (Γ , c , k) .inv g = X.intro
        (g .fst , g .snd ∙ C.⋆Assoc _ _ _ ∙ sym (Wπ c k))
      isos (Γ , c , k) .sec g = Codomain≡ C refl (cong fst X.β)
      isos (Γ , c , k) .ret h = cong X.intro (Slice≡ C refl) ∙ sym X.η

      module _ {Δ Γ} {d : Cod.ob[ Δ ]} {c : Cod.ob[ Γ ]} {k' : C [ Δ , x ]}
        {k : C [ Γ , x ]}
        (f : (Codomain C / (C [-, x ])) [ (Δ , d , k') , (Γ , c , k) ])
        where
        private
          LTotal = ×LR .Functor.F-hom f
          L = LTotal .snd .fst

          Φγ : S [ Φc d k' , Φc c k ]
          Φγ .fst = f .snd .fst .fst
          Φγ .snd =
            sym (C.⋆Assoc _ _ _)
            ∙ cong (C._⋆ k) (f .snd .fst .snd)
            ∙ C.⋆Assoc _ _ _
            ∙ cong (d .snd C.⋆_) (f .snd .snd)

          LRβ = LRu.β (Γ , c , k)
            {p = Category._⋆_ (Codomain C / (C [-, x ])) (ε₁ d k') f
               , ε₂ d k'}

          LRF = LRPsh→Functor
            ((S [-, a ]) , λ Z → SliceBinProducts C pb x (Z , a))

          LRF≡×LR : LRF .Functor.F-hom Φγ .fst ≡ L .fst
          sliceβ = UniversalElementNotation.β
            (SliceBinProducts C pb x (Φc c k , a))
            {p = pb (d .snd C.⋆ k') (a .snd) .element .fst S.⋆ Φγ
               , pb (d .snd C.⋆ k') (a .snd) .element .snd}

          LRF≡×LR = W.pbExtensionality c k
            ( cong (λ u → u .fst .fst) sliceβ
            ∙ cong (C._⋆ Φγ .fst) (sym (εfst₁ d k'))
            ∙ sym (cong (λ u → u .fst .snd .fst .fst) LRβ)
            ∙ cong (L .fst C.⋆_) (εfst₁ c k))
            ( cong (λ u → u .snd .fst) sliceβ
            ∙ sym (εfst₂ d k')
            ∙ sym ( sym (Codomain-reind-fst C _ _)
                  ∙ cong (λ u → u .snd .fst) LRβ)
            ∙ cong (L .fst C.⋆_) (εfst₂ c k))

        nat : (h : Cod.Hom[ k ][ c , E ])
          → isos (Δ , d , k') .fun ((Codomain C [-][-, E ]) .Functor.F-hom f h)
            ≡ Q .Functor.F-hom f (isos (Γ , c , k) .fun h)
        nat h = Codomain≡ C refl
          ( cong (λ u → expT u .fst)
              (Slice≡ C {f = Cod.reind (f .snd .snd) (f .snd .fst Cod.⋆ᴰ h)}
                {g = Φγ S.⋆ h} (Codomain-reind-fst C _ _))
          ∙ cong fst (X.asPshIso .trans .N-hom _ _ Φγ h)
          ∙ cong (C._⋆ expT h .fst) LRF≡×LR
          ∙ sym (Codomain-reind-fst C _ _))

    ExponentialⱽCodomain : Exponentialⱽ (Codomain C) (a , AllLRⱽCodomain pb a) b
    ExponentialⱽCodomain .fst = E
    ExponentialⱽCodomain .snd = Isos→PshIso isos λ _ _ f h → nat f h

  ExponentialsⱽCodomain : Exponentialsⱽ (Codomain C) (AllLRⱽCodomain pb)
  ExponentialsⱽCodomain = ExponentialⱽCodomain
