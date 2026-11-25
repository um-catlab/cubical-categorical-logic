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
open import
  Cubical.Categories.Presheaf.Constructions.BinProduct.LocalRepresentability
open import Cubical.Categories.Limits.Pullback.Alt using (Pullbacks; Slice; Slice≡)
open import Cubical.Categories.Limits.LocallyCartesianClosed.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.Exponential
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Limits
open import Cubical.Categories.Displayed.Instances.Codomain.Fibration

private
  variable
    ℓC ℓC' : Level

open Iso
open PshHom
open PshIso
open UniversalElement

module _ {C : Category ℓC ℓC'} (pb : Pullbacks C)
  (exps : SliceExponentials C pb) where
  private
    module C = Category C
    module Cod = Fibers (Codomain C)

  AllLRⱽCodomain : AllLRⱽ (Codomain C)
  AllLRⱽCodomain = BinProductsⱽ+Fibration→AllLRⱽ (Codomain C)
    (BinProductsⱽCodomain pb) (isFibrationCodomain pb)

  module _ {x} (a b : Cod.ob[ x ]) where
    private
      S = Slice C x
      module S = Category S
      module X = UniversalElementNotation (exps x a b)
      E = X.vertex
      LRa = LRⱽObᴰ→LRⱽ (Codomain C) (a , AllLRⱽCodomain a)
      ues = LocallyRepresentableⱽ→LocallyRepresentable
        (LRa .snd)
      module LRu (c : (Codomain C / (C [-, x ])) .Category.ob) =
        UniversalElementNotation (ues c)
      ×LR = ×LRⱽPshᴰ LRa
      Q = LRa ⇒ⱽPshSmall (Codomain C [-][-, b ])
      module Q = PresheafNotation Q

      expT : ∀ {Z} → S [ Z , E ]
        → S [ SliceBinProducts C pb x (Z , a) .vertex , b ]
      expT {Z} h = X.asPshIso .trans .N-ob Z h

      module _ {Γ} (c : Cod.ob[ Γ ]) (k : C [ Γ , x ]) where
        Φc : S.ob
        Φc = c .fst , c .snd C.⋆ k

        module W' = UniversalElementNotation (pb (c .snd C.⋆ k) (a .snd))

        Wᴰ : Cod.ob[ Γ ]
        Wᴰ = LRu.vertex (Γ , c , k) .snd .fst

        ε₁ = LRu.element (Γ , c , k) .fst
        ε₂ = LRu.element (Γ , c , k) .snd

        ε₁Hom : C [ Wᴰ .fst , c .fst ]
        ε₁Hom = ε₁ .snd .fst .fst

        WSlice : S.ob
        WSlice = Wᴰ .fst , Wᴰ .snd C.⋆ k

        mSlice : S [ WSlice , W'.vertex ]
        mSlice = W'.intro
          ( ( ε₁Hom
            , sym (C.⋆Assoc _ _ _)
              ∙ cong (C._⋆ k) (ε₁ .snd .fst .snd)
              ∙ C.⋆Assoc _ _ _
              ∙ cong (Wᴰ .snd C.⋆_) (ε₁ .snd .snd))
          , ε₂)

        ρ₁ = W'.element .fst
        ρ₂ = W'.element .snd

        W'Over : Cod.ob[ Γ ]
        W'Over = W'.vertex .fst , ρ₁ .fst C.⋆ c .snd

        m'Total = LRu.intro (Γ , c , k)
          ( (C.id , (ρ₁ .fst , sym (C.⋆IdR _)) , C.⋆IdL k)
          , (ρ₂ .fst , ρ₂ .snd ∙ sym (ρ₁ .snd) ∙ sym (C.⋆Assoc _ _ _)))

        m'Slice : S [ W'.vertex , WSlice ]
        m'Slice .fst = m'Total .snd .fst .fst
        m'Slice .snd =
          sym (C.⋆Assoc _ _ _)
          ∙ cong (C._⋆ k) (m'Total .snd .fst .snd)
          ∙ C.⋆Assoc _ _ _
          ∙ cong (W'Over .snd C.⋆_) (m'Total .snd .snd)
          ∙ C.⋆Assoc _ _ _
          ∙ ρ₁ .snd

        mρ₁ : mSlice .fst C.⋆ ρ₁ .fst ≡ ε₁Hom
        mρ₁ = cong (λ u → u .fst .fst) W'.β

        mρ₂ : mSlice .fst C.⋆ ρ₂ .fst ≡ ε₂ .fst
        mρ₂ = cong (λ u → u .snd .fst) W'.β

        m'β = LRu.β (Γ , c , k)
          {p = (C.id , (ρ₁ .fst , sym (C.⋆IdR _)) , C.⋆IdL k)
             , (ρ₂ .fst , ρ₂ .snd ∙ sym (ρ₁ .snd) ∙ sym (C.⋆Assoc _ _ _))}

        m'ε₁ : m'Slice .fst C.⋆ ε₁Hom ≡ ρ₁ .fst
        m'ε₁ = cong (λ u → u .fst .snd .fst .fst) m'β

        m'ε₂ : m'Slice .fst C.⋆ ε₂ .fst ≡ ρ₂ .fst
        m'ε₂ = sym (Codomain-reind-fst C _ _) ∙ cong (λ u → u .snd .fst) m'β

        m'm : m'Slice S.⋆ mSlice ≡ S.id
        m'm = W'.extensionality (ΣPathP
          ( Slice≡ C (C.⋆Assoc _ _ _ ∙ cong (m'Slice .fst C.⋆_) mρ₁ ∙ m'ε₁
              ∙ sym (C.⋆IdL _))
          , Slice≡ C (C.⋆Assoc _ _ _ ∙ cong (m'Slice .fst C.⋆_) mρ₂ ∙ m'ε₂
              ∙ sym (C.⋆IdL _))))

        private
          module CP = Category (Codomain C / (C [-, x ]))

        mTotal : CP.Hom[ (Γ , Wᴰ , k) , (Γ , W'Over , k) ]
        mTotal = ε₁ .fst
          , ( mSlice .fst
            , sym (C.⋆Assoc _ _ _)
              ∙ cong (C._⋆ c .snd) mρ₁
              ∙ ε₁ .snd .fst .snd)
          , ε₁ .snd .snd

        mm' : mSlice S.⋆ m'Slice ≡ S.id
        mm' = Slice≡ C (cong (λ u → u .snd .fst .fst)
          (LRu.extensionality (Γ , c , k) {f = mTotal CP.⋆ m'Total} {f' = CP.id}
            (ΣPathP
              ( CP.⋆Assoc _ _ _
                ∙ cong (mTotal CP.⋆_) (cong fst m'β)
                ∙ Hom/≡ (ΣPathP (C.⋆IdR _ , Codomain≡ C (C.⋆IdR _) mρ₁))
                ∙ sym (CP.⋆IdL _)
              , Codomain≡ C refl
                ( Codomain-reind-fst C _ _
                ∙ C.⋆Assoc _ _ _
                ∙ cong (mSlice .fst C.⋆_) m'ε₂
                ∙ mρ₂
                ∙ sym (C.⋆IdL _)
                ∙ sym (Codomain-reind-fst C _ _))))))

      isos : ∀ ((Γ , c , k) : (Codomain C / (C [-, x ])) .Category.ob)
        → Iso (Cod.Hom[ k ][ c , E ]) Q.p[ Γ , c , k ]
      isos (Γ , c , k) .fun h = mSlice c k S.⋆ expT h
      isos (Γ , c , k) .inv g = X.intro (m'Slice c k S.⋆ g)
      isos (Γ , c , k) .sec g =
        cong (mSlice c k S.⋆_) X.β
        ∙ sym (S.⋆Assoc _ _ _)
        ∙ cong (S._⋆ g) (mm' c k)
        ∙ S.⋆IdL g
      isos (Γ , c , k) .ret h =
        cong X.intro
          (sym (S.⋆Assoc _ _ _) ∙ cong (S._⋆ expT h) (m'm c k) ∙ S.⋆IdL _)
        ∙ sym X.η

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

          sliceβ = UniversalElementNotation.β
            (SliceBinProducts C pb x (Φc c k , a))
            {p = W'.element d k' .fst S.⋆ Φγ , W'.element d k' .snd}

          LRβ = LRu.β (Γ , c , k)
            {p = Category._⋆_ (Codomain C / (C [-, x ])) (ε₁ d k') f
               , ε₂ d k'}

          LRF = LRPsh→Functor
            ((S [-, a ]) , λ Z → SliceBinProducts C pb x (Z , a))

          rhs : S [ WSlice d k' , W'.vertex c k ]
          rhs .fst = L .fst C.⋆ mSlice c k .fst
          rhs .snd =
            C.⋆Assoc _ _ _
            ∙ cong (L .fst C.⋆_) (mSlice c k .snd)
            ∙ sym (C.⋆Assoc _ _ _)
            ∙ cong (C._⋆ k) (L .snd)
            ∙ C.⋆Assoc _ _ _
            ∙ cong (Wᴰ d k' .snd C.⋆_) (LTotal .snd .snd)

          key : mSlice d k' .fst C.⋆ LRF .Functor.F-hom Φγ .fst
            ≡ L .fst C.⋆ mSlice c k .fst
          key = cong fst (W'.extensionality c k
            {f = mSlice d k' S.⋆ LRF .Functor.F-hom Φγ} {f' = rhs}
            (ΣPathP
              ( Slice≡ C
                ( C.⋆Assoc _ _ _
                ∙ cong (mSlice d k' .fst C.⋆_) (cong (λ u → u .fst .fst) sliceβ)
                ∙ sym (C.⋆Assoc _ _ _)
                ∙ cong (C._⋆ Φγ .fst) (mρ₁ d k')
                ∙ sym (cong (λ u → u .fst .snd .fst .fst) LRβ)
                ∙ cong (L .fst C.⋆_) (sym (mρ₁ c k))
                ∙ sym (C.⋆Assoc _ _ _))
              , Slice≡ C
                ( C.⋆Assoc _ _ _
                ∙ cong (mSlice d k' .fst C.⋆_) (cong (λ u → u .snd .fst) sliceβ)
                ∙ mρ₂ d k'
                ∙ sym ( sym (Codomain-reind-fst C _ _)
                      ∙ cong (λ u → u .snd .fst) LRβ)
                ∙ cong (L .fst C.⋆_) (sym (mρ₂ c k))
                ∙ sym (C.⋆Assoc _ _ _)))))

        nat : (h : Cod.Hom[ k ][ c , E ])
          → isos (Δ , d , k') .fun ((Codomain C [-][-, E ]) .Functor.F-hom f h)
            ≡ Q .Functor.F-hom f (isos (Γ , c , k) .fun h)
        nat h = Codomain≡ C refl
          ( cong (λ u → mSlice d k' .fst C.⋆ expT u .fst)
              (Slice≡ C {f = Cod.reind (f .snd .snd) (f .snd .fst Cod.⋆ᴰ h)}
                {g = Φγ S.⋆ h} (Codomain-reind-fst C _ _))
          ∙ cong (λ u → mSlice d k' .fst C.⋆ u .fst)
              (X.asPshIso .trans .N-hom _ _ Φγ h)
          ∙ sym (C.⋆Assoc _ _ _)
          ∙ cong (C._⋆ expT h .fst) key
          ∙ C.⋆Assoc _ _ _
          ∙ sym (Codomain-reind-fst C _ _))

    ExponentialⱽCodomain : Exponentialⱽ (Codomain C) (a , AllLRⱽCodomain a) b
    ExponentialⱽCodomain .fst = E
    ExponentialⱽCodomain .snd = Isos→PshIso isos λ _ _ f h → nat f h

  ExponentialsⱽCodomain : Exponentialsⱽ (Codomain C) AllLRⱽCodomain
  ExponentialsⱽCodomain = ExponentialⱽCodomain
