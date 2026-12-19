{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Comma.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism hiding (isIso)
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Adjoint
open import Cubical.Categories.Bifunctor
open import Cubical.Categories.Profunctor.Relator
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Pullback.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Limits.BiCartesianClosedV
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.UniversalQuantifier
open import Cubical.Categories.Displayed.Instances.Graph.Closed
open import Cubical.Categories.Displayed.Instances.Graph.RightAdjoint
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.LocallyCartesianClosed
open import Cubical.Categories.Adjoint.BinProducts
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.Exponential
  using (AllLRⱽ ; Exponentialsⱽ)
open import Cubical.Categories.Displayed.Instances.Comma.Base
open import Cubical.Categories.Displayed.Instances.Graph.Base using (Graph)
open import Cubical.Categories.Displayed.Instances.Graph.ChosenReind
open import Cubical.Categories.Displayed.Instances.Graph.Fibration
open import Cubical.Categories.Displayed.Instances.Graph.Colimits
open import Cubical.Categories.Displayed.Instances.Graph.Quantifier
open import Cubical.Categories.Presheaf.Constructions.Reindex
  using (preservesUniversalElement→UniversalElement)
open import Cubical.Data.Unit
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryL
open import Cubical.Categories.Displayed.Instances.TotalCategory.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind

private
  variable
    ℓB ℓB' ℓC ℓC' ℓD ℓD' ℓE ℓE' : Level

open UniversalElement
open NaturalBijection
open _⊣_

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {E : Category ℓE ℓE'}
  (F : Functor C E) (G : Functor D E) {U : Functor E C} (adj : F ⊣ U) where
  private
    module C = Category C
    module E = Category E
    R = CommaRelator F G

  CommaRightAdjoint : ∀ d → UniversalElement C (appR R d)
  CommaRightAdjoint d .vertex = U ⟅ G ⟅ d ⟆ ⟆
  CommaRightAdjoint d .element = _♯ adj C.id
  CommaRightAdjoint d .universal c = isoToIsEquiv (iso _
    (_♭ adj)
    (λ r → sym (adjNatInC adj C.id (_♭ adj r))
      ∙ cong (_♯ adj) (C.⋆IdR _) ∙ adj .adjIso .Iso.ret r)
    (λ k → cong (_♭ adj) (sym (adjNatInC adj C.id k))
      ∙ adj .adjIso .Iso.sec _ ∙ C.⋆IdR k))

  CommaRightAdjointHom≡ : ∀ {d d'} (g : D [ d' , d ])
    → U ⟪ G ⟪ g ⟫ ⟫ ≡ _♭ adj (_♯ adj C.id E.⋆ G ⟪ g ⟫)
  CommaRightAdjointHom≡ g = sym (C.⋆IdL _)
    ∙ cong (C._⋆ U ⟪ G ⟪ g ⟫ ⟫) (sym (adj .adjIso .Iso.sec C.id))
    ∙ sym (adjNatInD adj (_♯ adj C.id) (G ⟪ g ⟫))

  CommaTranspose≡ : ∀ {c d} (k : C [ c , U ⟅ G ⟅ d ⟆ ⟆ ])
    → _♯ adj k ≡ F ⟪ k ⟫ E.⋆ _♯ adj C.id
  CommaTranspose≡ k = cong (_♯ adj) (sym (C.⋆IdR k)) ∙ adjNatInC adj C.id k

  CommaIntro⋆ : ∀ {c c' d} (k : C [ c' , c ]) (r : E [ F ⟅ c ⟆ , G ⟅ d ⟆ ])
    → k C.⋆ _♭ adj r ≡ _♭ adj (F ⟪ k ⟫ E.⋆ r)
  CommaIntro⋆ k r = adjNatInC' adj r k

  CommaUhom⋆ : ∀ {c d d'} (g : D [ d' , d ]) (s : E [ F ⟅ c ⟆ , G ⟅ d' ⟆ ])
    → _♭ adj s C.⋆ U ⟪ G ⟪ g ⟫ ⟫ ≡ _♭ adj (s E.⋆ G ⟪ g ⟫)
  CommaUhom⋆ g s = sym (adjNatInD adj s (G ⟪ g ⟫))

  CommaIntroElt : ∀ {c d} (k : C [ c , U ⟅ G ⟅ d ⟆ ⟆ ]) → _♭ adj (_♯ adj k) ≡ k
  CommaIntroElt k = adj .adjIso .Iso.sec k

  CommaPullbacks : Pullbacks C
    → ∀ {c d d'} (r : ⟨ R ⟅ c , d ⟆b ⟩) (g : D [ d' , d ])
    → UniversalElement C (GraphPullbackPsh R r g)
  CommaPullbacks pb = RightAdjointPullback R CommaRightAdjoint pb CommaIntro⋆
    (λ g → U ⟪ G ⟪ g ⟫ ⟫) CommaRightAdjointHom≡ CommaUhom⋆ (_♯ adj)
    CommaTranspose≡

  TerminalsⱽComma : Terminalsⱽ (CommaLegReind F G)
  TerminalsⱽComma = Terminalsⱽ∫CᴰslGraph R CommaRightAdjoint

  isFibrationComma : Pullbacks C → isFibration (CommaLegReind F G)
  isFibrationComma pb = isFibration∫CᴰslGraph R (CommaPullbacks pb)

  BinProductsⱽComma : Pullbacks C → BinProductsⱽ (CommaLegReind F G)
  BinProductsⱽComma pb a b = BinProductⱽ∫CᴰslGraph R a b
    (RightAdjointBinProducts R CommaRightAdjoint pb CommaIntro⋆ (_♯ adj)
      CommaTranspose≡ _
      (a , b))

  CartesianCategoryⱽComma : Pullbacks C → CartesianCategoryⱽ D _ _
  CartesianCategoryⱽComma pb = cartesiancategoryⱽ
    (CommaLegReind F G) TerminalsⱽComma (BinProductsⱽComma pb)
    (isFibrationComma pb)

  isOpfibrationComma : isFibration (ChosenReind^op (CommaLegReind F G))
  isOpfibrationComma = isOpfibration∫CᴰslGraph R

  module _ (init : Initial' C) where
    private
      module init = UniversalElementNotation init

    InitialsⱽComma : Initialsⱽ (CommaLegReind F G)
    InitialsⱽComma = Initialsⱽ∫CᴰslGraph R init λ d →
      _♯ adj (init.intro tt)
      , λ r → cong (_♯ adj) (init.intro≡ refl) ∙ adj .adjIso .Iso.ret r

  module _ (cps : BinCoProducts C) where
    BinCoProductsⱽComma : BinCoProductsⱽ (CommaLegReind F G)
    BinCoProductsⱽComma a b = BinCoProductⱽ∫CᴰslGraph R a b cp λ d →
      isoToIsEquiv (iso _
        (λ (s₁ , s₂) → _♯ adj (cp.intro (_♭ adj s₁ , _♭ adj s₂)))
        (λ (s₁ , s₂) → ΣPathP
          ( sym (adjNatInC adj _ _) ∙ cong (_♯ adj) (cong fst cp.β)
            ∙ adj .adjIso .Iso.ret s₁
          , sym (adjNatInC adj _ _) ∙ cong (_♯ adj) (cong snd cp.β)
            ∙ adj .adjIso .Iso.ret s₂))
        (λ r → cong (_♯ adj) (cp.intro≡ (ΣPathP
            (sym (adjNatInC' adj r _) , sym (adjNatInC' adj r _))))
          ∙ adj .adjIso .Iso.ret r))
      where
      cp = cps (a .fst , b .fst)
      module cp = UniversalElementNotation cp

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {E : Category ℓE ℓE'}
  (F : Functor C E) (G : Functor D E) where

  CommaLegπ : Functorᴰ G (∫Cᴰsl (Commaᴰ F G)) (∫Cᴰsl (Commaᴰ F Id))
  CommaLegπ .Functorᴰ.F-obᴰ x = x
  CommaLegπ .Functorᴰ.F-homᴰ φ = φ
  CommaLegπ .Functorᴰ.F-idᴰ =
    ∫CᴰslGraph≡ (CommaRelator F Id) (G .Functor.F-id) refl
  CommaLegπ .Functorᴰ.F-seqᴰ _ _ =
    ∫CᴰslGraph≡ (CommaRelator F Id) (G .Functor.F-seq _ _) refl

  module _ {B : Category ℓB ℓB'} (K : Functor B D) where
    private
      module Reindexed = ChosenReindNotation
        (reindexChosenReind (∫CᴰslReind (GraphReind (CommaRelator F G))) K)
      module Composed = ChosenReindNotation
        (∫CᴰslReind (GraphReind (CommaRelator F (G ∘F K))))

    _ : ∀ {b} → Reindexed.ob[ b ] ≡ Composed.ob[ b ]
    _ = refl

    _ : ∀ {b b'} {h : B [ b , b' ]} {x y}
      → Reindexed.Hom[ h ][ x , y ] ≡ Composed.Hom[ h ][ x , y ]
    _ = refl

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {E : Category ℓE ℓE'}
  (F : Functor C E) (G : Functor D E) {U : Functor E C} (adj : F ⊣ U)
  (pb : Pullbacks C)
  {A : D .Category.ob} (-×A : BinProductsWith D A)
  (pres : preservesProvidedBinProductsWith (U ∘F G) -×A) where
  private
    module C = Category C
    module D = Category D
    module E = Category E
    module ×A = BinProductsWithNotation -×A
    V = U ∘F G
    module KP (Δ : D.ob) = UniversalElementNotation
      (preservesUniversalElement→UniversalElement
        (preservesBinProdCones V Δ A) (-×A Δ) (pres Δ))

  module _ {Δ Γ} (c : Categoryᴰ.ob[ ∫Cᴰsl (Commaᴰ F G) ] Δ)
    (γ : D [ Δ , Γ ]) where
    private
      π₁Δ = V ⟪ ×A.π₁ {Δ} ⟫
      π₂Δ = V ⟪ ×A.π₂ {Δ} ⟫
      π₁Γ = V ⟪ ×A.π₁ {Γ} ⟫
      π₂Γ = V ⟪ ×A.π₂ {Γ} ⟫

      module Lc = PullbackNotation (pb (_♭ adj (c .snd)) π₁Δ)
      module Q = PullbackNotation
        (pb (_♭ adj (c .snd E.⋆ G ⟪ γ ⟫)) π₁Γ)

      cγ : _♭ adj (c .snd E.⋆ G ⟪ γ ⟫) ≡ _♭ adj (c .snd) C.⋆ V ⟪ γ ⟫
      cγ = adjNatInD adj (c .snd) (G ⟪ γ ⟫)

      Fγ : C [ V ⟅ Δ ×A.×a ⟆ , V ⟅ Γ ×A.×a ⟆ ]
      Fγ = V ⟪ (×A.π₁ D.⋆ γ) ×A.,p ×A.π₂ ⟫

      RQ : C [ Lc.vert , Q.vert ]
      RQ = comparison (CommaRelator F G) (CommaPullbacks F G adj pb)
        -×A c γ .fst

      RQπ₁ : RQ C.⋆ Q.pbπ₁ ≡ Lc.pbπ₁
      RQπ₁ = Q.pbβ₁

      RQπ₂ : RQ C.⋆ Q.pbπ₂ ≡ Lc.pbπ₂ C.⋆ Fγ
      RQπ₂ = Q.pbβ₂ ∙ adjNatInD adj _ _
        ∙ cong (C._⋆ U ⟪ G ⟪ _ ⟫ ⟫) (adj .adjIso .Iso.sec Lc.pbπ₂)

      pairQ : C [ Q.vert , V ⟅ Δ ×A.×a ⟆ ]
      pairQ = KP.intro Δ (Q.pbπ₁ C.⋆ _♭ adj (c .snd) , Q.pbπ₂ C.⋆ π₂Γ)

      QR : C [ Q.vert , Lc.vert ]
      QR = Lc.pbIntro Q.pbπ₁ pairQ (sym (cong fst (KP.β Δ)))

      Fγπ₁ : Fγ C.⋆ π₁Γ ≡ π₁Δ C.⋆ V ⟪ γ ⟫
      Fγπ₁ = sym (V .Functor.F-seq _ _) ∙ cong (V ⟪_⟫) ×A.×β₁
        ∙ V .Functor.F-seq _ _

      Fγπ₂ : Fγ C.⋆ π₂Γ ≡ π₂Δ
      Fγπ₂ = sym (V .Functor.F-seq _ _) ∙ cong (V ⟪_⟫) ×A.×β₂

      pairQFγ : pairQ C.⋆ Fγ ≡ Q.pbπ₂
      pairQFγ = KP.extensionality Γ (ΣPathP
        ( C.⋆Assoc _ _ _
          ∙ cong (pairQ C.⋆_) Fγπ₁
          ∙ sym (C.⋆Assoc _ _ _)
          ∙ cong (C._⋆ V ⟪ γ ⟫) (cong fst (KP.β Δ))
          ∙ C.⋆Assoc _ _ _
          ∙ cong (Q.pbπ₁ C.⋆_) (sym cγ)
          ∙ Q.pbCommutes
        , C.⋆Assoc _ _ _
          ∙ cong (pairQ C.⋆_) Fγπ₂
          ∙ cong snd (KP.β Δ)))

      RQR : RQ C.⋆ QR ≡ C.id
      RQR = Lc.pbExtensionality
        ( C.⋆Assoc _ _ _
        ∙ cong (RQ C.⋆_) Lc.pbβ₁
        ∙ RQπ₁
        ∙ sym (C.⋆IdL _))
        ( C.⋆Assoc _ _ _
        ∙ cong (RQ C.⋆_) Lc.pbβ₂
        ∙ KP.extensionality Δ (ΣPathP
          ( C.⋆Assoc _ _ _
            ∙ cong (RQ C.⋆_) (cong fst (KP.β Δ))
            ∙ sym (C.⋆Assoc _ _ _)
            ∙ cong (C._⋆ _♭ adj (c .snd)) RQπ₁
            ∙ Lc.pbCommutes
          , C.⋆Assoc _ _ _
            ∙ cong (RQ C.⋆_) (cong snd (KP.β Δ))
            ∙ sym (C.⋆Assoc _ _ _)
            ∙ cong (C._⋆ π₂Γ) RQπ₂
            ∙ C.⋆Assoc _ _ _
            ∙ cong (Lc.pbπ₂ C.⋆_) Fγπ₂))
        ∙ sym (C.⋆IdL _))

      QRQ : QR C.⋆ RQ ≡ C.id
      QRQ = Q.pbExtensionality
        ( C.⋆Assoc _ _ _
        ∙ cong (QR C.⋆_) RQπ₁
        ∙ Lc.pbβ₁
        ∙ sym (C.⋆IdL _))
        ( C.⋆Assoc _ _ _
        ∙ cong (QR C.⋆_) RQπ₂
        ∙ sym (C.⋆Assoc _ _ _)
        ∙ cong (C._⋆ Fγ) Lc.pbβ₂
        ∙ pairQFγ
        ∙ sym (C.⋆IdL _))

    BeckChevalleyComma : isIso C RQ
    BeckChevalleyComma .isIso.inv = QR
    BeckChevalleyComma .isIso.sec = QRQ
    BeckChevalleyComma .isIso.ret = RQR

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {E : Category ℓE ℓE'}
  (F : Functor C E) (G : Functor D E) {U : Functor E C} (adj : F ⊣ U)
  (pb : Pullbacks C) where
  private
    R = CommaRelator F G
    bps = RightAdjointBinProducts R (CommaRightAdjoint F G adj) pb
      (CommaIntro⋆ F G adj) (_♯ adj) (CommaTranspose≡ F G adj)

  AllLRⱽComma : AllLRⱽ (CommaLegReind F G)
  AllLRⱽComma = AllLRⱽ∫CᴰslGraph R bps

  ExponentialsⱽComma : SliceExponentials C pb
    → Exponentialsⱽ (CommaLegReind F G) AllLRⱽComma
  ExponentialsⱽComma exps = Exponentialⱽ∫CᴰslGraph R bps
    (RightAdjointExponentials R (CommaRightAdjoint F G adj) pb
      (CommaIntro⋆ F G adj) (_♯ adj) (CommaTranspose≡ F G adj)
      (CommaIntroElt F G adj) exps)

module _ {C : Category ℓC ℓC'} (EC : CartesianCategory ℓE ℓE')
  (F : Functor C (CartesianCategory.C EC))
  {U : Functor (CartesianCategory.C EC) C} (adj : F ⊣ U)
  (pb : Pullbacks C) (exps : SliceExponentials C pb)
  (Π : DependentProducts C pb) where
  private
    module EC = CartesianCategory EC
    R = CommaRelator F Id
    ue = CommaRightAdjoint F Id adj
    pbs = CommaPullbacks F Id adj pb
    bps = RightAdjointBinProducts R ue pb (CommaIntro⋆ F Id adj) (_♯ adj)
      (CommaTranspose≡ F Id adj)

  UniversalQuantifiersComma : UniversalQuantifiers
    (CommaLegReind F Id) EC.bp (isFibrationComma F Id adj pb)
  UniversalQuantifiersComma =
    UniversalQuantifiers∫CᴰslGraph R EC.bp pbs
    (λ A c γ → BeckChevalleyComma F Id adj pb (λ c → EC.bp (c , A))
      (λ c' → RightAdjointPreservesBinProducts adj EC.bp c' A) c γ)
    (λ Aᴰ → RightAdjointDependentProducts R ue pb
      (CommaIntro⋆ F Id adj) (λ g → U ⟪ g ⟫)
      (CommaRightAdjointHom≡ F Id adj) (CommaUhom⋆ F Id adj)
      (_♯ adj) (CommaTranspose≡ F Id adj) (CommaIntroElt F Id adj)
      Π EC.π₁ Aᴰ)

  CartesianClosedCategoryⱽComma : CartesianClosedCategoryⱽ EC _ _
  CartesianClosedCategoryⱽComma .CartesianClosedCategoryⱽ.CCⱽ =
    CartesianCategoryⱽComma F Id adj pb
  CartesianClosedCategoryⱽComma .CartesianClosedCategoryⱽ.lrⱽ =
    AllLRⱽComma F Id adj pb
  CartesianClosedCategoryⱽComma .CartesianClosedCategoryⱽ.expⱽ =
    ExponentialsⱽComma F Id adj pb exps
  CartesianClosedCategoryⱽComma .CartesianClosedCategoryⱽ.forallⱽ =
    UniversalQuantifiersComma

  module _ (init : Initial' C) (cps : BinCoProducts C) where
    BiCartesianClosedCategoryⱽComma : BiCartesianClosedCategoryⱽ EC _ _
    BiCartesianClosedCategoryⱽComma .BiCartesianClosedCategoryⱽ.CCCⱽ =
      CartesianClosedCategoryⱽComma
    BiCartesianClosedCategoryⱽComma .BiCartesianClosedCategoryⱽ.initⱽ =
      InitialsⱽComma F Id adj init
    BiCartesianClosedCategoryⱽComma .BiCartesianClosedCategoryⱽ.bcpⱽ =
      BinCoProductsⱽComma F Id adj cps
    BiCartesianClosedCategoryⱽComma
      .BiCartesianClosedCategoryⱽ.opcartesianLifts =
      isOpfibrationComma F Id adj
