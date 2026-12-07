{-# OPTIONS --lossy-unification #-}
{-
  The projection reindex Dᴰ G → Dᴰ reflects universal quantifiers if G preserves the projections
-}
module Cubical.Categories.Displayed.Instances.Reindex.UniversalQuantifier where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.More
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.TotalCategory
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Pullback
open import Cubical.Categories.Limits.Pullback.More
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation as NT
open import Cubical.Categories.NaturalTransformation.More as NT
open import Cubical.Categories.Presheaf.Morphism.Alt hiding (_∘ˡ_)
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Morphism

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Sets.Base hiding (_[-][-,_])
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Functor.More
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.Terminal as 𝟙ᴰ
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.NaturalTransformation.More
open import Cubical.Categories.Displayed.Instances.Reindex.Base as Base
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.Properties
open import Cubical.Categories.Displayed.Instances.Reindex.UniversalProperties
open import Cubical.Categories.Displayed.Instances.Reindex.Fibration
open import Cubical.Categories.Displayed.Instances.BinProduct.More
open import Cubical.Categories.Displayed.Instances.Graph.Presheaf
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.UniversalQuantifier
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.NaturalTransformation.Cartesian

private
  variable
    ℓB ℓB' ℓBᴰ ℓBᴰ' ℓC ℓC' ℓCᴰ ℓCᴰ' ℓD ℓD' ℓDᴰ ℓDᴰ' ℓE ℓE' ℓEᴰ ℓEᴰ' : Level

open Functor
open PshHom
open PshIso
open NatIso
open NatTrans
open isIso

-- π : F ⇒ C on C
-- π' : F' ⇒ D on D
-- G : C → D
-- swap : GF≅F'G
-- swap ⋆ π' ≡ G ⟪ π ⟫

module _
  {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (F : Functor C C)
  (π : NatTrans F Id)
  (F' : Functor D D)
  (π' : NatTrans F' Id)
  (G : Functor C D)
  (swap : NatIso (G ∘F F) (F' ∘F G))
  (swapπ'≡Gπ : (∀ Γ → (swap .trans ⟦ Γ ⟧ ⋆⟨ D ⟩ π' ⟦ G ⟅ Γ ⟆ ⟧) ≡ G ⟪ π ⟦ Γ ⟧ ⟫))
  (Dᴰ : Categoryᴰ D ℓDᴰ ℓDᴰ')
  (cartLifts : isFibration Dᴰ)
  where

  private
    module C = Category C
    module D = Category D
    module Dᴰ = Fibers Dᴰ
    module cartLifts = FibrationNotation Dᴰ cartLifts
    π-Quad : QuadrableTrans F Id (reindex Dᴰ G)
    π-Quad = π , ((λ x yᴰ → reindexCartesianLift Dᴰ G (π ⟦ x ⟧) yᴰ
                          (cartLifts yᴰ (G ⟅ F ⟅ x ⟆ ⟆) (G ⟪ π ⟦ x ⟧ ⟫))))
    π'-Quad : QuadrableTrans F' Id Dᴰ
    π'-Quad = (π' , λ x yᴰ → cartLifts yᴰ (F' ⟅ x ⟆) (π' ⟦ x ⟧))

  opaque
    π'≡swap⁻Gπ : ∀ Δ → π' ⟦ G ⟅ Δ ⟆ ⟧ ≡ swap .nIso Δ .inv D.⋆ G ⟪ π ⟦ Δ ⟧ ⟫
    π'≡swap⁻Gπ Δ = invMoveL {C = D} (isIso→areInv (swap .nIso Δ)) (swapπ'≡Gπ Δ)

  module _ {Γ : C.ob} where
    private
      LHS-F = ((Idᴰ /Fⱽ yoRec (D [-, G ⟅ F ⟅ Γ ⟆ ⟆ ]) (swap .nIso Γ .inv))
              ∘F wkF π'-Quad (G ⟅ Γ ⟆))
              ∘F reindex-π-/ Dᴰ G Γ
      RHS-F = reindex-π-/ Dᴰ G (F ⟅ Γ ⟆) ∘F wkF π-Quad Γ

    opaque
      unfolding hSetReasoning.reind
      ∀F-commute-lemma : NatIso LHS-F RHS-F
      ∀F-commute-lemma =
        /NatIso the-ni the-niᴰ
          (λ (_ , _ , γ) → sym $ symNatIso swap .trans .N-hom γ)
        where
        the-ni : NatIso (Fst ∘F LHS-F) (Fst ∘F RHS-F)
        the-ni .trans .N-ob (Δ , _ , _) = symNatIso swap .trans ⟦ Δ ⟧
        the-ni .trans .N-hom _ = symNatIso swap .trans .N-hom _
        the-ni .nIso _ = symNatIso swap .nIso _

        the-niᴰ :
          NatIsoᴰ the-ni
            (Fstⱽ Dᴰ (Element (D [-, G ⟅ F ⟅ Γ ⟆ ⟆ ]))
            ∘Fⱽᴰ 𝟙ᴰ.recᴰ (compSectionFunctor Snd LHS-F))
            (Fstⱽ Dᴰ (Element (D [-, G ⟅ F ⟅ Γ ⟆ ⟆ ]))
            ∘Fⱽᴰ 𝟙ᴰ.recᴰ (compSectionFunctor Snd RHS-F))
        the-niᴰ .NatIsoᴰ.transᴰ .NatTransᴰ.N-obᴰ {Δ , Δᴰ , _} _ =
          -- todo: use tri-filler
          cartLifts.sq-filler Dᴰ.idᴰ (D.⋆IdR _ ∙ π'≡swap⁻Gπ Δ)
        the-niᴰ .NatIsoᴰ.transᴰ .NatTransᴰ.N-homᴰ
            {x = (Θ , Θᴰ , _)}{y = (Δ , Δᴰ , _)}{f = (δ , δᴰ , _)} _ =
            Dᴰ.rectify $ Dᴰ.≡out $
              _ , (cartLifts.sq-filler δᴰ _ Dᴰ.⋆ᴰ cartLifts.sq-filler Dᴰ.idᴰ _)
                ≡⟨ cartLifts.sq-collapse _ _
                  ∙ cartLifts.cong-introᴰ (symNatIso swap .trans .N-hom δ)
                       (Dᴰ.cong-reind _ _ Dᴰ.⟨⟩⋆⟨ Dᴰ.⋆IdR (_ , δᴰ)
                                                  ∙ sym (Dᴰ.⋆IdL (_ , δᴰ)) ⟩)
                  ∙ sym (cartLifts.sq-collapse _ _) ⟩
              _ ,
              cartLifts.sq-filler Dᴰ.idᴰ _
              Dᴰ.⋆ᴰ cartLifts.sq-filler δᴰ (sym $ (G ∘ʳ π) .N-hom δ)
                ≡⟨ Dᴰ.⟨⟩⋆⟨ cartLifts.cong-introᴰ refl
                            (Dᴰ.cong-reind _ _
                            (Dᴰ.⟨ cartLifts.⟨ Dᴰ.reind-filler _ ⟩⋆πⱽ
                             ∙ Dᴰ.reind-filler _ ⟩⋆⟨⟩
                             ∙ Dᴰ.reind-filler _
                             ∙ Dᴰ.reind-filler _)) ⟩ ⟩
              _ , (cartLifts.sq-filler _ _ Dᴰ.⋆ᴰ _)
              ∎
        the-niᴰ .NatIsoᴰ.nIsoᴰ {x = Δ , Δᴰ , γ} _ =
          isisoᴰ (cartLifts.sq-filler Dᴰ.idᴰ (D.⋆IdR _ ∙ sym (swapπ'≡Gπ Δ)))
            (Dᴰ.rectify $ Dᴰ.≡out $
              _ , (cartLifts.sq-filler _ _ Dᴰ.⋆ᴰ cartLifts.sq-filler _ _) ≡⟨ cartLifts.sq-collapse _ _
                ∙ cartLifts.cong-introᴰ (swap .nIso Δ .ret) (Dᴰ.cong-reind _ (D.⋆IdR _) Dᴰ.⟨⟩⋆⟨ Dᴰ.⋆IdL _ ⟩)
                ∙ cartLifts.sq-id refl ⟩ D.id , Dᴰ.idᴰ ∎)
            (Dᴰ.rectify $ Dᴰ.≡out $
              cartLifts.sq-collapse _ _
              ∙ cartLifts.cong-introᴰ (swap .nIso Δ .sec) (Dᴰ.cong-reind _ (D.⋆IdR _) Dᴰ.⟨⟩⋆⟨ Dᴰ.⋆IdL _ ⟩)
              ∙ cartLifts.sq-id refl)

  module _ {Γ : C.ob}(Aᴰ : Dᴰ.ob[ G ⟅ F ⟅ Γ ⟆ ⟆ ])
    (∀Aᴰ : ∀FOb {F = F'}{Cᴰ = Dᴰ} π'-Quad (swap .nIso Γ .inv cartLifts.* Aᴰ))
    where
    reflects∀Fs : ∀FOb π-Quad Aᴰ
    reflects∀Fs .fst = ∀Aᴰ .fst
    reflects∀Fs .snd =
      -- reindex Dᴰ G [-][-, ∀Aᴰ .fst ]
      reindexRepresentableIsoⱽ Dᴰ G Γ (∀Aᴰ .fst)
      -- reindexPsh (G , Id , G-hom) $ Dᴰ [-][-, ∀Aᴰ .fst ]
      -- reindPsh-square
      ⋆PshIsoⱽ reindPshIso (reindex-π-/ Dᴰ G Γ)
        (∀Aᴰ .snd
        ⋆PshIsoⱽ (reindPshIso _ $ cartLifts Aᴰ (F' ⟅ G ⟅ Γ ⟆ ⟆) (swap .nIso Γ .inv) .snd)
        ⋆PshIsoⱽ reindPsh∘F≅ (wkF π'-Quad (G ⟅ Γ ⟆)) (Idᴰ /Fⱽ yoRec (D [-, G ⟅ F ⟅ Γ ⟆ ⟆ ]) (swap .nIso Γ .inv)) (Dᴰ [-][-, Aᴰ ]))
      -- reindexPsh (G , Id , G-hom) $ reindPsh (wkF π'-Quad $ G ⟅ Γ ⟆) $ reindPsh (Id , Id , swap Γ) $ Dᴰ [-][-, Aᴰ ]
      ⋆PshIsoⱽ reindPsh-square
        (reindex-π-/ Dᴰ G Γ) ((Idᴰ /Fⱽ yoRec (D [-, G ⟅ F ⟅ Γ ⟆ ⟆ ]) (swap .nIso Γ .inv)) ∘F wkF π'-Quad (G ⟅ Γ ⟆))
        (wkF π-Quad Γ) (reindex-π-/ Dᴰ G (Functor.F-ob F Γ)) (Dᴰ [-][-, Aᴰ ])
        ∀F-commute-lemma
      -- reindPsh (wk G ⟅ Γ ⟆) $ reindPsh (G , Id , G-hom) $ Dᴰ [-][-, Aᴰ ]
      ⋆PshIsoⱽ reindPshIso (wkF π-Quad Γ) (invPshIsoⱽ (reindexRepresentableIsoⱽ Dᴰ G (F ⟅ Γ ⟆) Aᴰ))
      -- reindPsh (wk G ⟅ Γ ⟆) $ reindex Dᴰ G [-][-, Aᴰ ]

open Category
module _
  {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (G : Functor C D)
  (Dᴰ : Categoryᴰ D ℓDᴰ ℓDᴰ')
  (cartLifts : isFibration Dᴰ)
  where
  private
    module D = Category D
    module Dᴰ = Fibers Dᴰ
    module cartLifts = FibrationNotation Dᴰ cartLifts
  module _
    {A : C .ob}
    (-×A : BinProductsWith C A)
    (-×GA : BinProductsWith D (G ⟅ A ⟆))
    (G⟪-×A⟫≅G⟪-⟫×A : preservesProvidedBinProductsWith G -×A)
    where
    private
      module -×A = BinProductsWithNotation -×A
      module -×GA = BinProductsWithNotation -×GA
      swap = preservesProvidedBinProductsWith→preservesCartNatTrans G -×A -×GA G⟪-×A⟫≅G⟪-⟫×A
    reflectsUniversalQuantifiers : ∀ {Γ} (Aᴰ : Dᴰ.ob[ G ⟅ Γ -×A.×a ⟆ ])
      (∀Aᴰ : UniversalQuantifier Dᴰ (G ⟅ A ⟆) -×GA (λ Δ γ → cartLifts γ (Δ -×GA.×a) -×GA.π₁)
        (swap .fst .nIso Γ .inv cartLifts.* Aᴰ))
      → UniversalQuantifier (reindex Dᴰ G) A -×A (λ Δ Δᴰ → reindexCartesianLift Dᴰ G -×A.π₁ Δᴰ (cartLifts Δᴰ (F-ob G -×A.×ue.vertex) (F-hom G -×A.π₁))) Aᴰ
    reflectsUniversalQuantifiers =
      reflects∀Fs -×A.×aF -×A.π₁Nat -×GA.×aF -×GA.π₁Nat G (swap .fst) (swap .snd) Dᴰ cartLifts

  module _
    (bpC : BinProducts C)
    (bpD : BinProducts D)
    (G⟪×⟫≅G×G : preservesProvidedBinProducts G bpC )
    where
    hasUniversalQuantifiersReindex :
      UniversalQuantifiers Dᴰ bpD cartLifts
      → UniversalQuantifiers (reindex Dᴰ G) bpC (isFibrationReindex Dᴰ G cartLifts)
    hasUniversalQuantifiersReindex ∀s {Γ}{A} Aᴰ =
      reflectsUniversalQuantifiers
        (λ c → bpC (c , A))
        (λ d → bpD (d , G ⟅ A ⟆ ))
        (λ c' → G⟪×⟫≅G×G c' A)
        Aᴰ
        (∀s ((GΓ×GA.π₁ G⟪Γ×A⟫.,p GΓ×GA.π₂) cartLifts.* Aᴰ))
      where
        G⟪Γ×A⟫ : BinProduct D (G ⟅ Γ ⟆ , G ⟅ A ⟆)
        G⟪Γ×A⟫ = isUniversal→UniversalElement _ (G⟪×⟫≅G×G Γ A)

        module GΓ×GA = BinProductNotation (bpD (G ⟅ Γ ⟆ , G ⟅ A ⟆))
        module G⟪Γ×A⟫ = BinProductNotation G⟪Γ×A⟫

module _
  {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (F : Functor C C)
  (πF : NatTrans F Id)
  (F' : Functor D D)
  (π' : NatTrans F' Id)
  (G : Functor C D)
  (swap : NatIso (G ∘F F) (F' ∘F G))
  (swapπ'≡Gπ : (∀ Γ → (swap .trans ⟦ Γ ⟧ ⋆⟨ D ⟩ π' ⟦ G ⟅ Γ ⟆ ⟧)
    ≡ G ⟪ πF ⟦ Γ ⟧ ⟫))
  (Dᴰ : ChosenReindCategoryᴰ D ℓDᴰ ℓDᴰ')
  (cartLifts : isFibration (ChosenReindCategoryᴰ.Cᴰ Dᴰ))
  where

  private
    module C = Category C
    module D = Category D
    module CR = ChosenReindNotation Dᴰ
    module Dᴰ = Fibers CR.Cᴰ
    module cartLifts = FibrationNotation CR.Cᴰ cartLifts
    module R = ChosenReindNotation (reindexChosenReind Dᴰ G)
    π-Quad : QuadrableTrans F Id (R.Cᴰ)
    π-Quad = πF , (λ x yᴰ → reindexCartesianLiftChosenReind Dᴰ G (πF ⟦ x ⟧) yᴰ
                          (cartLifts yᴰ (G ⟅ F ⟅ x ⟆ ⟆) (G ⟪ πF ⟦ x ⟧ ⟫)))
    π'-Quad : QuadrableTrans F' Id CR.Cᴰ
    π'-Quad = (π' , λ x yᴰ → cartLifts yᴰ (F' ⟅ x ⟆) (π' ⟦ x ⟧))

    module _ {w x y z} {f : D [ w , x ]} {g : D [ w , y ]} {h : D [ x , z ]}
      {k : D [ y , z ]} {yᴰ : Dᴰ.ob[ y ]} {zᴰ : Dᴰ.ob[ z ]}
      (kᴰ : CR.Cᴰ [ k ][ yᴰ , zᴰ ]) (commutes : g D.⋆ k ≡ f D.⋆ h) where
      private
        module g*yᴰ = CartesianLiftNotation CR.Cᴰ (cartLifts yᴰ w g)
        module h*zᴰ = CartesianLiftNotation CR.Cᴰ (cartLifts zᴰ x h)
        e = D.⟨ D.⋆IdL g ⟩⋆⟨ refl ⟩ ∙ commutes

      sq-fillerᶜ : CR.Cᴰ [ f ][ cartLifts yᴰ w g .fst , cartLifts zᴰ x h .fst ]
      sq-fillerᶜ = h*zᴰ.introᴰ (CR.reind⟨ e ⟩ (g*yᴰ.πⱽ Dᴰ.⋆ᴰ kᴰ))

      sq-fillerᶜ≡ : sq-fillerᶜ ≡ cartLifts.sq-filler kᴰ commutes
      sq-fillerᶜ≡ = cong h*zᴰ.introᴰ
        (Dᴰ.rectifyOut (CR.reind-∫≡ e _ ∙ Dᴰ.reind-filler e))

  module _ {Γ : C.ob} where
    private
      LHS-F = ((Idᴰ /Fⱽ yoRec (D [-, G ⟅ F ⟅ Γ ⟆ ⟆ ]) (swap .nIso Γ .inv))
              ∘F wkF π'-Quad (G ⟅ Γ ⟆))
              ∘F reindex-π-/ChosenReind Dᴰ G Γ
      RHS-F = reindex-π-/ChosenReind Dᴰ G (F ⟅ Γ ⟆) ∘F wkF π-Quad Γ

    ∀F-commute-lemmaChosenReind : NatIso LHS-F RHS-F
    ∀F-commute-lemmaChosenReind =
      /NatIso the-ni the-niᴰ
        (λ (_ , _ , γ) → sym $ symNatIso swap .trans .N-hom γ)
      where
      the-ni : NatIso (Fst ∘F LHS-F) (Fst ∘F RHS-F)
      the-ni .trans .N-ob (Δ , _ , _) = symNatIso swap .trans ⟦ Δ ⟧
      the-ni .trans .N-hom _ = symNatIso swap .trans .N-hom _
      the-ni .nIso _ = symNatIso swap .nIso _

      the-niᴰ :
        NatIsoᴰ the-ni
          (Fstⱽ CR.Cᴰ (Element (D [-, G ⟅ F ⟅ Γ ⟆ ⟆ ]))
          ∘Fⱽᴰ 𝟙ᴰ.recᴰ (compSectionFunctor Snd LHS-F))
          (Fstⱽ CR.Cᴰ (Element (D [-, G ⟅ F ⟅ Γ ⟆ ⟆ ]))
          ∘Fⱽᴰ 𝟙ᴰ.recᴰ (compSectionFunctor Snd RHS-F))
      the-niᴰ .NatIsoᴰ.transᴰ .NatTransᴰ.N-obᴰ {Δ , Δᴰ , _} _ =
        sq-fillerᶜ Dᴰ.idᴰ
          (D.⋆IdR _ ∙ π'≡swap⁻Gπ F πF F' π' G swap swapπ'≡Gπ CR.Cᴰ
            cartLifts Δ)
      the-niᴰ .NatIsoᴰ.transᴰ .NatTransᴰ.N-homᴰ
          {x = (Θ , Θᴰ , _)}{y = (Δ , Δᴰ , _)}{f = (δ , δᴰ , _)} _ =
          Dᴰ.rectify $ Dᴰ.≡out $
            Dᴰ.⟨⟩⋆⟨ ΣPathP $ refl ,
              (sq-fillerᶜ≡ Dᴰ.idᴰ (D.⋆IdR _ ∙ π'≡swap⁻Gπ F πF F' π' G swap
                swapπ'≡Gπ CR.Cᴰ cartLifts Δ)) ⟩
            ∙ cartLifts.sq-collapse _ _
            ∙ cartLifts.cong-introᴰ (symNatIso swap .trans .N-hom δ)
                (Dᴰ.cong-reind _ _ Dᴰ.⟨⟩⋆⟨ Dᴰ.⋆IdR (_ , δᴰ)
                                           ∙ sym (Dᴰ.⋆IdL (_ , δᴰ)) ⟩)
            ∙ sym (cartLifts.sq-collapse Dᴰ.idᴰ δᴰ)
            ∙ Dᴰ.⟨ sym (ΣPathP $ refl ,
                (sq-fillerᶜ≡ Dᴰ.idᴰ (D.⋆IdR _ ∙ π'≡swap⁻Gπ F πF F' π' G swap
                  swapπ'≡Gπ CR.Cᴰ cartLifts Θ))) ⟩⋆⟨
                cartLifts.cong-introᴰ refl
                  (sym (Dᴰ.reind-filler (D.⟨ D.⋆IdL _ ⟩⋆⟨ refl ⟩
                    ∙ sym ((G ∘ʳ πF) .N-hom δ)))
                  ∙ Dᴰ.⟨ sym cartLifts.⟨ CR.reind-∫≡ _ _ ⟩⋆πⱽ
                       ∙ sym (CR.reind-∫≡ _ _) ⟩⋆⟨⟩
                  ∙ sym (CR.reind-∫≡ _ _)
                  ∙ cong (λ p → G ⟪ p .fst ⟫ , p .snd) (R.F.reind-filler _)
                  ∙ sym (CR.reind-∫≡ _ _)) ⟩
      the-niᴰ .NatIsoᴰ.nIsoᴰ {x = Δ , Δᴰ , γ} _ =
        isisoᴰ (sq-fillerᶜ Dᴰ.idᴰ (D.⋆IdR _ ∙ sym (swapπ'≡Gπ Δ)))
          (Dᴰ.rectify $ Dᴰ.≡out $
            cong (_ ,_) (cong₂ Dᴰ._⋆ᴰ_ (sq-fillerᶜ≡ _ _) (sq-fillerᶜ≡ _ _))
            ∙ cartLifts.sq-collapse _ _
            ∙ cartLifts.cong-introᴰ (swap .nIso Δ .ret)
                (Dᴰ.cong-reind _ (D.⋆IdR _) Dᴰ.⟨⟩⋆⟨ Dᴰ.⋆IdL _ ⟩)
            ∙ cartLifts.sq-id refl)
          (Dᴰ.rectify $ Dᴰ.≡out $
            cong (_ ,_) (cong₂ Dᴰ._⋆ᴰ_ (sq-fillerᶜ≡ _ _) (sq-fillerᶜ≡ _ _))
            ∙ cartLifts.sq-collapse _ _
            ∙ cartLifts.cong-introᴰ (swap .nIso Δ .sec)
                (Dᴰ.cong-reind _ (D.⋆IdR _) Dᴰ.⟨⟩⋆⟨ Dᴰ.⋆IdL _ ⟩)
            ∙ cartLifts.sq-id refl)

  module _ {Γ : C.ob} (Aᴰ : Dᴰ.ob[ G ⟅ F ⟅ Γ ⟆ ⟆ ])
    (∀Aᴰ : ∀FOb {F = F'} {Cᴰ = CR.Cᴰ} π'-Quad
      (swap .nIso Γ .inv cartLifts.* Aᴰ))
    where
    reflects∀FsChosenReind : ∀FOb π-Quad Aᴰ
    reflects∀FsChosenReind .fst = ∀Aᴰ .fst
    reflects∀FsChosenReind .snd =
      reindexRepresentableIsoⱽChosenReind Dᴰ G Γ (∀Aᴰ .fst)
      ⋆PshIsoⱽ reindPshIso (reindex-π-/ChosenReind Dᴰ G Γ)
        (∀Aᴰ .snd
        ⋆PshIsoⱽ (reindPshIso _ $
          cartLifts Aᴰ (F' ⟅ G ⟅ Γ ⟆ ⟆) (swap .nIso Γ .inv) .snd)
        ⋆PshIsoⱽ reindPsh∘F≅ (wkF π'-Quad (G ⟅ Γ ⟆))
          (Idᴰ /Fⱽ yoRec (D [-, G ⟅ F ⟅ Γ ⟆ ⟆ ]) (swap .nIso Γ .inv))
          (CR.Cᴰ [-][-, Aᴰ ]))
      ⋆PshIsoⱽ reindPsh-squareChosenReind Dᴰ
        (reindex-π-/ChosenReind Dᴰ G Γ)
        ((Idᴰ /Fⱽ yoRec (D [-, G ⟅ F ⟅ Γ ⟆ ⟆ ]) (swap .nIso Γ .inv))
          ∘F wkF π'-Quad (G ⟅ Γ ⟆))
        (wkF π-Quad Γ) (reindex-π-/ChosenReind Dᴰ G (Functor.F-ob F Γ)) Aᴰ
        ∀F-commute-lemmaChosenReind
      ⋆PshIsoⱽ reindPshIso (wkF π-Quad Γ)
        (invPshIsoⱽ (reindexRepresentableIsoⱽChosenReind Dᴰ G (F ⟅ Γ ⟆) Aᴰ))

module _
  {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (G : Functor C D)
  (Dᴰ : ChosenReindCategoryᴰ D ℓDᴰ ℓDᴰ')
  (cartLifts : isFibration (ChosenReindCategoryᴰ.Cᴰ Dᴰ))
  where
  private
    module CR = ChosenReindNotation Dᴰ
    module R = ChosenReindNotation (reindexChosenReind Dᴰ G)
    module Dᴰ = Fibers CR.Cᴰ
    module cartLifts = FibrationNotation CR.Cᴰ cartLifts
  module _
    {A : Category.ob C}
    (-×A : BinProductsWith C A)
    (-×GA : BinProductsWith D (G ⟅ A ⟆))
    (G⟪-×A⟫≅G⟪-⟫×A : preservesProvidedBinProductsWith G -×A)
    where
    private
      module -×A = BinProductsWithNotation -×A
      module -×GA = BinProductsWithNotation -×GA
      swap = preservesProvidedBinProductsWith→preservesCartNatTrans G -×A -×GA
        G⟪-×A⟫≅G⟪-⟫×A
    reflectsUniversalQuantifiersChosenReind : ∀ {Γ} (Aᴰ : Dᴰ.ob[ G ⟅ Γ -×A.×a ⟆
      ])
      (∀Aᴰ : UniversalQuantifier CR.Cᴰ (G ⟅ A ⟆) -×GA
        (λ Δ γ → cartLifts γ (Δ -×GA.×a) -×GA.π₁)
        (swap .fst .nIso Γ .inv cartLifts.* Aᴰ))
      → UniversalQuantifier (R.Cᴰ) A -×A
          (λ Δ Δᴰ → reindexCartesianLiftChosenReind Dᴰ G -×A.π₁ Δᴰ
            (cartLifts Δᴰ (F-ob G -×A.×ue.vertex) (F-hom G -×A.π₁)))
          Aᴰ
    reflectsUniversalQuantifiersChosenReind =
      reflects∀FsChosenReind -×A.×aF -×A.π₁Nat -×GA.×aF -×GA.π₁Nat G (swap .fst)
        (swap .snd) Dᴰ cartLifts

  module _
    (bpC : BinProducts C)
    (bpD : BinProducts D)
    (G⟪×⟫≅G×G : preservesProvidedBinProducts G bpC)
    where
    hasUniversalQuantifiersReindexChosenReind :
      UniversalQuantifiers CR.Cᴰ bpD cartLifts
      → UniversalQuantifiers (R.Cᴰ) bpC
          (isFibrationReindexChosenReind Dᴰ G cartLifts)
    hasUniversalQuantifiersReindexChosenReind ∀s {Γ} {A} Aᴰ =
      reflectsUniversalQuantifiersChosenReind
        (λ c → bpC (c , A))
        (λ d → bpD (d , G ⟅ A ⟆))
        (λ c' → G⟪×⟫≅G×G c' A)
        Aᴰ
        (∀s ((GΓ×GA.π₁ G⟪Γ×A⟫.,p GΓ×GA.π₂) cartLifts.* Aᴰ))
      where
        G⟪Γ×A⟫ : BinProduct D (G ⟅ Γ ⟆ , G ⟅ A ⟆)
        G⟪Γ×A⟫ = isUniversal→UniversalElement _ (G⟪×⟫≅G×G Γ A)

        module GΓ×GA = BinProductNotation (bpD (G ⟅ Γ ⟆ , G ⟅ A ⟆))
        module G⟪Γ×A⟫ = BinProductNotation G⟪Γ×A⟫
