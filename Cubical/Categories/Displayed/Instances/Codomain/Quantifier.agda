{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Quantifier where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import
  Cubical.Categories.Presheaf.Constructions.BinProduct.LocalRepresentability
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Pullback.Alt
open import Cubical.Categories.Limits.LocallyCartesianClosed.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.UniversalQuantifier
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Fibration

private
  variable
    ℓC ℓC' : Level

open UniversalElement

module _ {C : Category ℓC ℓC'} (pb : Pullbacks C)
  (exps : SliceExponentials C pb) (bp : BinProducts C) where
  private
    module C = Category C
    module Cod = Fibers (Codomain C)
    module B = BinProductsNotation bp

  module _ {Γ A : C.ob} (Aᴰ : Cod.ob[ Γ B.× A ]) where
    private
      S = Slice C Γ
      module S = Category S
      bpS = SliceBinProducts C pb Γ

      P : S.ob
      P = Γ B.× A , B.π₁

      Σ' : S.ob
      Σ' = Aᴰ .fst , Aᴰ .snd C.⋆ B.π₁

      p̂ : S [ Σ' , P ]
      p̂ = Aᴰ .snd , refl

      𝟙 : S.ob
      𝟙 = Γ , C.id

      module E₁ = UniversalElementNotation (exps Γ P Σ')
      module E₂ = UniversalElementNotation (exps Γ P P)

      ×P : Functor S S
      ×P = LRPsh→Functor ((S [-, P ]) , λ Z → bpS (Z , P))

      module ×P (Z : S.ob) = BinProductNotation (bpS (Z , P))

      X₁ = E₁.vertex
      X₂ = E₂.vertex

      module X₁P = PullbackNotation (bpS (X₁ , P))

      ⟪_⟫×P : ∀ {Z Y} → S [ Z , Y ] → S [ ×P.vert Z , ×P.vert Y ]
      ⟪ u ⟫×P = ×P .Functor.F-hom u

      post : S [ X₁ , X₂ ]
      post = E₂.intro (E₁.element S.⋆ p̂)

      name : S [ 𝟙 , X₂ ]
      name = E₂.intro (×P.π₂ 𝟙)

      ! : ∀ Z → S [ Z , 𝟙 ]
      ! Z = Z .snd , C.⋆IdR _

      tr : ∀ {Z} (u : S [ Z , X₁ ])
        → ⟪ u S.⋆ post ⟫×P S.⋆ E₂.element
          ≡ (⟪ u ⟫×P S.⋆ E₁.element) S.⋆ p̂
      tr u = cong (S._⋆ E₂.element) (×P .Functor.F-seq _ _)
        ∙ S.⋆Assoc _ _ _
        ∙ cong (⟪ u ⟫×P S.⋆_) E₂.β
        ∙ sym (S.⋆Assoc _ _ _)

      trn : ∀ Z → ⟪ ! Z S.⋆ name ⟫×P S.⋆ E₂.element ≡ ×P.π₂ Z
      trn Z = cong (S._⋆ E₂.element) (×P .Functor.F-seq _ _)
        ∙ S.⋆Assoc _ _ _
        ∙ cong (⟪ ! Z ⟫×P S.⋆_) E₂.β
        ∙ ×P.×β₂ 𝟙

      fib : ∀ {Z} (v : S [ ×P.vert Z , Σ' ]) → v S.⋆ p̂ ≡ ×P.π₂ Z
        → E₁.intro v S.⋆ post ≡ ! Z S.⋆ name
      fib {Z} v e = E₂.extensionality
        (tr (E₁.intro v) ∙ cong (S._⋆ p̂) E₁.β ∙ e ∙ sym (trn Z))

      fib⁻ : ∀ {Z} (u : S [ Z , X₁ ]) → u S.⋆ post ≡ ! Z S.⋆ name
        → (⟪ u ⟫×P S.⋆ E₁.element) S.⋆ p̂ ≡ ×P.π₂ Z
      fib⁻ {Z} u e =
        sym (tr u) ∙ cong (λ w → ⟪ w ⟫×P S.⋆ E₂.element) e ∙ trn Z

      module Π = PullbackNotation (pb (post .fst) (name .fst))

      Πtri : Π.pbπ₁ C.⋆ X₁ .snd ≡ Π.pbπ₂
      Πtri = cong (Π.pbπ₁ C.⋆_) (sym (post .snd))
        ∙ sym (C.⋆Assoc _ _ _)
        ∙ cong (C._⋆ X₂ .snd) Π.pbCommutes
        ∙ C.⋆Assoc _ _ _
        ∙ cong (Π.pbπ₂ C.⋆_) (name .snd)
        ∙ C.⋆IdR _

    ∀Cod : Cod.ob[ Γ ]
    ∀Cod = Π.vert , Π.pbπ₂

    private
      module _ {Δ} (c : Cod.ob[ Δ ]) (γ : C [ Δ , Γ ]) where
        module Lc = PullbackNotation (pb (c .snd) (B.π₁ {Δ} {A}))

        Fγ : C [ Δ B.× A , Γ B.× A ]
        Fγ = (B.π₁ C.⋆ γ) B.,p B.π₂

        Wc : Cod.ob[ Δ B.× A ]
        Wc = Lc.vert , C.id C.⋆ Lc.pbπ₂

        Z : S.ob
        Z = c .fst , c .snd C.⋆ γ

        module Q = PullbackNotation (bpS (Z , P))

        pairQ : C [ Q.vert , Δ B.× A ]
        pairQ = (Q.pbπ₁ C.⋆ c .snd) B.,p (Q.pbπ₂ C.⋆ B.π₂)

        QR : C [ Q.vert , Lc.vert ]
        QR = Lc.pbIntro Q.pbπ₁ pairQ (sym B.×β₁)

        eqRQ : Lc.pbπ₁ C.⋆ (c .snd C.⋆ γ) ≡ (Lc.pbπ₂ C.⋆ Fγ) C.⋆ B.π₁
        eqRQ = sym (C.⋆Assoc _ _ _)
          ∙ cong (C._⋆ γ) Lc.pbCommutes
          ∙ C.⋆Assoc _ _ _
          ∙ cong (Lc.pbπ₂ C.⋆_) (sym B.×β₁)
          ∙ sym (C.⋆Assoc _ _ _)

        RQ : C [ Lc.vert , Q.vert ]
        RQ = Q.pbIntro Lc.pbπ₁ (Lc.pbπ₂ C.⋆ Fγ) eqRQ

        pairQFγ : pairQ C.⋆ Fγ ≡ Q.pbπ₂
        pairQFγ = B.,p-extensionality
          ( C.⋆Assoc _ _ _
          ∙ cong (pairQ C.⋆_) B.×β₁
          ∙ sym (C.⋆Assoc _ _ _)
          ∙ cong (C._⋆ γ) B.×β₁
          ∙ C.⋆Assoc _ _ _
          ∙ Q.pbCommutes)
          ( C.⋆Assoc _ _ _
          ∙ cong (pairQ C.⋆_) B.×β₂
          ∙ B.×β₂)

        RQR : RQ C.⋆ QR ≡ C.id
        RQR = Lc.pbExtensionality
          ( C.⋆Assoc _ _ _
          ∙ cong (RQ C.⋆_) Lc.pbβ₁
          ∙ Q.pbβ₁
          ∙ sym (C.⋆IdL _))
          ( C.⋆Assoc _ _ _
          ∙ cong (RQ C.⋆_) Lc.pbβ₂
          ∙ B.,p-extensionality
            ( C.⋆Assoc _ _ _
            ∙ cong (RQ C.⋆_) B.×β₁
            ∙ sym (C.⋆Assoc _ _ _)
            ∙ cong (C._⋆ c .snd) Q.pbβ₁
            ∙ Lc.pbCommutes)
            ( C.⋆Assoc _ _ _
            ∙ cong (RQ C.⋆_) B.×β₂
            ∙ sym (C.⋆Assoc _ _ _)
            ∙ cong (C._⋆ B.π₂) Q.pbβ₂
            ∙ C.⋆Assoc _ _ _
            ∙ cong (Lc.pbπ₂ C.⋆_) B.×β₂)
          ∙ sym (C.⋆IdL _))

        QRQ : QR C.⋆ RQ ≡ C.id
        QRQ = Q.pbExtensionality
          ( C.⋆Assoc _ _ _
          ∙ cong (QR C.⋆_) Q.pbβ₁
          ∙ Lc.pbβ₁
          ∙ sym (C.⋆IdL _))
          ( C.⋆Assoc _ _ _
          ∙ cong (QR C.⋆_) Q.pbβ₂
          ∙ sym (C.⋆Assoc _ _ _)
          ∙ cong (C._⋆ Fγ) Lc.pbβ₂
          ∙ pairQFγ
          ∙ sym (C.⋆IdL _))

        module _ (g : Cod.Hom[ Fγ ][ Wc , Aᴰ ]) where
          vfst : C [ Q.vert , Aᴰ .fst ]
          vfst = QR C.⋆ g .fst

          vp̂ : vfst C.⋆ Aᴰ .snd ≡ Q.pbπ₂
          vp̂ = C.⋆Assoc _ _ _
            ∙ cong (QR C.⋆_) (g .snd)
            ∙ cong (λ z → QR C.⋆ (z C.⋆ Fγ)) (C.⋆IdL _)
            ∙ sym (C.⋆Assoc _ _ _)
            ∙ cong (C._⋆ Fγ) Lc.pbβ₂
            ∙ pairQFγ

          v : S [ ×P.vert Z , Σ' ]
          v = vfst
            , sym (C.⋆Assoc _ _ _)
              ∙ cong (C._⋆ B.π₁) vp̂
              ∙ ×P.π₂ Z .snd

          u = E₁.intro v

          genCod : Cod.Hom[ γ ][ c , ∀Cod ]
          genCod .fst = Π.pbIntro (u .fst) (c .snd C.⋆ γ)
            (cong fst (fib v (Slice≡ C vp̂)))
          genCod .snd = Π.pbβ₂

        module _ (h : Cod.Hom[ γ ][ c , ∀Cod ]) where
          uh : S [ Z , X₁ ]
          uh .fst = h .fst C.⋆ Π.pbπ₁
          uh .snd = C.⋆Assoc _ _ _ ∙ cong (h .fst C.⋆_) Πtri ∙ h .snd

          uh-fib : uh S.⋆ post ≡ ! Z S.⋆ name
          uh-fib = Slice≡ C
            ( C.⋆Assoc _ _ _
            ∙ cong (h .fst C.⋆_) Π.pbCommutes
            ∙ sym (C.⋆Assoc _ _ _)
            ∙ cong (C._⋆ name .fst) (h .snd))

          instCod : Cod.Hom[ Fγ ][ Wc , Aᴰ ]
          instCod .fst = RQ C.⋆ (⟪ uh ⟫×P S.⋆ E₁.element) .fst
          instCod .snd = C.⋆Assoc _ _ _
            ∙ cong (λ z → RQ C.⋆ z .fst) (fib⁻ uh uh-fib)
            ∙ Q.pbβ₂
            ∙ cong (C._⋆ Fγ) (sym (C.⋆IdL _))

          instπ₁ : (RQ C.⋆ ⟪ uh ⟫×P .fst) C.⋆ X₁P.pbπ₁
            ≡ Lc.pbπ₁ C.⋆ (h .fst C.⋆ Π.pbπ₁)
          instπ₁ = C.⋆Assoc _ _ _
            ∙ cong (RQ C.⋆_) (cong fst (×P.×β₁ X₁))
            ∙ sym (C.⋆Assoc _ _ _)
            ∙ cong (C._⋆ uh .fst) Q.pbβ₁

          instπ₂ : (RQ C.⋆ ⟪ uh ⟫×P .fst) C.⋆ X₁P.pbπ₂ ≡ Lc.pbπ₂ C.⋆ Fγ
          instπ₂ = C.⋆Assoc _ _ _
            ∙ cong (RQ C.⋆_) (cong fst (×P.×β₂ X₁))
            ∙ Q.pbβ₂

        inst-gen : (g : Cod.Hom[ Fγ ][ Wc , Aᴰ ]) → instCod (genCod g) ≡ g
        inst-gen g = Codomain≡ C refl
          ( cong (λ w → RQ C.⋆ (⟪ w ⟫×P S.⋆ E₁.element) .fst) (Slice≡ C Π.pbβ₁)
          ∙ cong (λ w → RQ C.⋆ w .fst) E₁.β
          ∙ sym (C.⋆Assoc _ _ _)
          ∙ cong (C._⋆ g .fst) RQR
          ∙ C.⋆IdL _)

        gen-inst : (h : Cod.Hom[ γ ][ c , ∀Cod ]) → genCod (instCod h) ≡ h
        gen-inst h = Codomain≡ C refl (Π.pbExtensionality
          ( Π.pbβ₁
          ∙ cong fst (E₁.intro≡ (Slice≡ C
              ( sym (C.⋆Assoc _ _ _)
              ∙ cong (C._⋆ (⟪ uh h ⟫×P S.⋆ E₁.element) .fst) QRQ
              ∙ C.⋆IdL _))))
          (Π.pbβ₂ ∙ sym (h .snd)))

    private
      ∀Spec = ∀Pshⱽ (Codomain C) A (λ c → bp (c , A))
        (λ Δ yᴰ → isFibrationCodomain pb yᴰ (Δ B.× A) B.π₁) Aᴰ

      instElt = instCod ∀Cod C.id Cod.idᴰ

    private
      module _ {Δ} {c : Cod.ob[ Δ ]} {γ : C [ Δ , Γ ]}
        (h : Cod.Hom[ γ ][ c , ∀Cod ]) where
        module W∀ = CartesianLiftNotation (Codomain C)
          (isFibrationCodomain pb ∀Cod (Γ B.× A) B.π₁)
        module Wc = CartesianLiftNotation (Codomain C)
          (isFibrationCodomain pb c (Δ B.× A) B.π₁)
        module PW∀ = PullbackNotation (pb Π.pbπ₂ (B.π₁ {Γ} {A}))
        module Lh = PullbackNotation (pb (c .snd) (B.π₁ {Δ} {A}))

        Fh : C [ Δ B.× A , Γ B.× A ]
        Fh = (B.π₁ C.⋆ γ) B.,p B.π₂

        Fid≡id : ((B.π₁ C.⋆ C.id) B.,p B.π₂) ≡ C.id {Γ B.× A}
        Fid≡id = B.,p-extensionality
          (B.×β₁ ∙ C.⋆IdR _ ∙ sym (C.⋆IdL _))
          (B.×β₂ ∙ sym (C.⋆IdL _))

        wkβ₁ : ∀ {e : (C.id C.⋆ B.π₁) C.⋆ γ ≡ Fh C.⋆ B.π₁}
          → W∀.introᴰ (Cod.reind e (Wc.πⱽ Cod.⋆ᴰ h)) .fst
            C.⋆ PW∀.pbπ₁
          ≡ Lh.pbπ₁ C.⋆ h .fst
        wkβ₁ {e} = cong (W∀.introᴰ x .fst C.⋆_) (sym (C.⋆IdL _ ∙ C.⋆IdL _))
          ∙ cong (λ z → z .snd .fst) (W∀.βᴰ' x)
          ∙ Codomain-reind-fst C e (Wc.πⱽ Cod.⋆ᴰ h)
          ∙ cong (C._⋆ h .fst) (C.⋆IdL _ ∙ C.⋆IdL _)
          where
          x = Cod.reind e (Wc.πⱽ Cod.⋆ᴰ h)

        wkβ₂ : ∀ {e : (C.id C.⋆ B.π₁) C.⋆ γ ≡ Fh C.⋆ B.π₁}
          → W∀.introᴰ (Cod.reind e (Wc.πⱽ Cod.⋆ᴰ h)) .fst
            C.⋆ (C.id C.⋆ PW∀.pbπ₂)
          ≡ (C.id C.⋆ Lh.pbπ₂) C.⋆ Fh
        wkβ₂ {e} = W∀.introᴰ (Cod.reind e (Wc.πⱽ Cod.⋆ᴰ h)) .snd

        wk-inst : (w : C [ Lh.vert , PW∀.vert ])
          → w C.⋆ PW∀.pbπ₁ ≡ Lh.pbπ₁ C.⋆ h .fst
          → w C.⋆ (C.id C.⋆ PW∀.pbπ₂) ≡ (C.id C.⋆ Lh.pbπ₂) C.⋆ Fh
          → w C.⋆ (RQ ∀Cod C.id C.⋆ ⟪ uh ∀Cod C.id Cod.idᴰ ⟫×P .fst)
            ≡ RQ c γ C.⋆ ⟪ uh c γ h ⟫×P .fst
        wk-inst w e₁ e₂ = X₁P.pbExtensionality
          ( C.⋆Assoc _ _ _
          ∙ cong (w C.⋆_) (instπ₁ ∀Cod C.id Cod.idᴰ)
          ∙ sym (C.⋆Assoc _ _ _)
          ∙ cong (C._⋆ (C.id C.⋆ Π.pbπ₁)) e₁
          ∙ cong ((Lh.pbπ₁ C.⋆ h .fst) C.⋆_) (C.⋆IdL _)
          ∙ C.⋆Assoc _ _ _
          ∙ sym (instπ₁ c γ h))
          ( C.⋆Assoc _ _ _
          ∙ cong (w C.⋆_)
            ( instπ₂ ∀Cod C.id Cod.idᴰ
            ∙ cong (PW∀.pbπ₂ C.⋆_) Fid≡id
            ∙ C.⋆IdR _
            ∙ sym (C.⋆IdL _))
          ∙ e₂
          ∙ cong (C._⋆ Fh) (C.⋆IdL _)
          ∙ sym (instπ₂ c γ h))

        inst≡ : yoRecⱽ ∀Spec instElt .PshHom.N-ob (Δ , c , γ) h ≡ instCod c γ h
        inst≡ = Codomain≡ C refl
          (Codomain-reind-fst C _ _ ∙ postcompElement (wk-inst _ wkβ₁ wkβ₂))
          where
          postcompElement : ∀ {w : C [ Lh.vert , PW∀.vert ]}
            → w C.⋆ (RQ ∀Cod C.id C.⋆ ⟪ uh ∀Cod C.id Cod.idᴰ ⟫×P .fst)
              ≡ RQ c γ C.⋆ ⟪ uh c γ h ⟫×P .fst
            → w C.⋆ (RQ ∀Cod C.id C.⋆
                (⟪ uh ∀Cod C.id Cod.idᴰ ⟫×P .fst C.⋆ E₁.element .fst))
              ≡ RQ c γ C.⋆ (⟪ uh c γ h ⟫×P .fst C.⋆ E₁.element .fst)
          postcompElement {w} e = cong (w C.⋆_) (sym (C.⋆Assoc _ _ _))
            ∙ sym (C.⋆Assoc _ _ _)
            ∙ cong (C._⋆ E₁.element .fst) e
            ∙ C.⋆Assoc _ _ _

    open UniversalElementⱽ'

    ∀UECodomain : UniversalElementⱽ' (Codomain C) Γ ∀Spec
    ∀UECodomain .vertexⱽ = ∀Cod
    ∀UECodomain .elementⱽ = instElt
    ∀UECodomain .universalⱽ (Δ , c , γ) .fst = genCod c γ
    ∀UECodomain .universalⱽ (Δ , c , γ) .snd .fst g =
      inst≡ (genCod c γ g) ∙ inst-gen c γ g
    ∀UECodomain .universalⱽ (Δ , c , γ) .snd .snd h =
      cong (genCod c γ) (inst≡ h) ∙ gen-inst c γ h

    UniversalQuantifierCodomain : UniversalQuantifier (Codomain C) A
      (λ c → bp (c , A))
      (λ Δ yᴰ → isFibrationCodomain pb yᴰ (Δ B.× A) B.π₁) Aᴰ
    UniversalQuantifierCodomain .fst = ∀Cod
    UniversalQuantifierCodomain .snd =
      improvePshIso (REPRⱽ ∀UECodomain .snd)
        ( (λ (Δ , c , γ) → instCod c γ)
        , funExt λ _ → funExt λ h → inst≡ h)
        ((λ (Δ , c , γ) → genCod c γ) , refl)

  UniversalQuantifiersCodomain :
    UniversalQuantifiers (Codomain C) bp (isFibrationCodomain pb)
  UniversalQuantifiersCodomain = UniversalQuantifierCodomain
