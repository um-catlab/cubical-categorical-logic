{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Exponentials.Preservation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation hiding (_⇒_)
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.CartesianClosed.Base
open import Cubical.Categories.Exponentials.Small
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.More
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Presheaf.Constructions.Exponential
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import
  Cubical.Categories.Presheaf.Constructions.BinProduct.LocalRepresentability

open PshIso

private
  variable
    ℓC ℓC' ℓD ℓD' : Level

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (F : Functor C D)
  {c : C .Category.ob}
  (-×c : BinProductsWith C c)
  (-×Fc : BinProductsWith D (F ⟅ c ⟆))
  (F-×c : preservesProvidedBinProductsWith F -×c)
  where

  ExponentialComparison : ∀ d → PshHet F
    (((C [-, c ]) , -×c) ⇒PshSmall (C [-, d ]))
    (((D [-, F ⟅ c ⟆ ]) , -×Fc) ⇒PshSmall (D [-, F ⟅ d ⟆ ]))
  ExponentialComparison d =
    reindPshHom (LRPsh→Functor ((C [-, c ]) , -×c)) (Functor→PshHet F d)
    ⋆PshHom reindPsh-tri _ F _ (D [-, F ⟅ d ⟆ ])
      (symNatIso (presLR→NatIso F ((C [-, c ]) , -×c) ((D [-, F ⟅ c ⟆ ]) , -×Fc)
        (Functor→PshHet F c) F-×c)) .trans
    ⋆PshHom invPshIso (reindPsh∘F≅ F (LRPsh→Functor ((D [-, F ⟅ c ⟆ ]) , -×Fc))
      (D [-, F ⟅ d ⟆ ])) .trans

  preservesExponential : ∀ {d} → Exponential C c d -×c → Type _
  preservesExponential {d} = preservesUniversalElement (ExponentialComparison d)

  private
    module C = Category C
    module D = Category D
    module -×c = BinProductsWithNotation -×c
    module -×Fc = BinProductsWithNotation -×Fc
    module F⟨-×c⟩ Γ = BinProductNotation
      (preservesUniversalElement→UniversalElement
        (preservesBinProdCones F Γ c) (-×c Γ) (F-×c Γ))

  module _ {d} (exp : Exponential C c d -×c) where
    private
      module exp = ExponentialNotation -×c exp

    comparisonElement : ExponentialComparison d .PshHom.N-ob exp.vert exp.app
      ≡ F⟨-×c⟩.×ue.intro exp.vert (-×Fc.π₁ , -×Fc.π₂) D.⋆ F ⟪ exp.app ⟫
    comparisonElement = D.⟨ D.⋆IdL _
      ∙ F⟨-×c⟩.×ue.intro⟨ exp.vert ⟩ (ΣPathP (D.⋆IdL _ , D.⋆IdL _)) ⟩⋆⟨ refl ⟩

    module _ (pres : preservesExponential exp) where
      private
        module FExp = UniversalElementNotation
          (preservesUniversalElement→UniversalElement (ExponentialComparison d)
            exp pres)

      curryInjective : ∀ {Γ} {g g' : D [ F ⟅ Γ ⟆ , F ⟅ exp.vert ⟆ ]}
        {h h' : D [ F ⟅ Γ -×c.×a ⟆ , F ⟅ exp.vert -×c.×a ⟆ ]}
        → h D.⋆ F ⟪ -×c.π₁ ⟫ ≡ F ⟪ -×c.π₁ ⟫ D.⋆ g
        → h D.⋆ F ⟪ -×c.π₂ ⟫ ≡ F ⟪ -×c.π₂ ⟫
        → h' D.⋆ F ⟪ -×c.π₁ ⟫ ≡ F ⟪ -×c.π₁ ⟫ D.⋆ g'
        → h' D.⋆ F ⟪ -×c.π₂ ⟫ ≡ F ⟪ -×c.π₂ ⟫
        → h D.⋆ F ⟪ exp.app ⟫ ≡ h' D.⋆ F ⟪ exp.app ⟫
        → g ≡ g'
      curryInjective {Γ} {g} {g'} {h} {h'} p₁ p₂ p₁' p₂' q =
        FExp.extensionality
          (D.⟨ refl ⟩⋆⟨ comparisonElement ⟩
          ∙ sym (D.⋆IdL _)
          ∙ D.⟨ sym comparison⋆pairing ⟩⋆⟨ refl ⟩
          ∙ D.⋆Assoc _ _ _
          ∙ D.⟨ refl ⟩⋆⟨ key g h p₁ p₂ ∙ q ∙ sym (key g' h' p₁' p₂') ⟩
          ∙ sym (D.⋆Assoc _ _ _)
          ∙ D.⟨ comparison⋆pairing ⟩⋆⟨ refl ⟩
          ∙ D.⋆IdL _
          ∙ D.⟨ refl ⟩⋆⟨ sym comparisonElement ⟩)
        where
        pairing : D [ F ⟅ Γ -×c.×a ⟆ , F ⟅ Γ ⟆ -×Fc.×a ]
        pairing = F ⟪ -×c.π₁ ⟫ -×Fc.,p F ⟪ -×c.π₂ ⟫

        comparison : D [ F ⟅ Γ ⟆ -×Fc.×a , F ⟅ Γ -×c.×a ⟆ ]
        comparison = F⟨-×c⟩.×ue.intro Γ (-×Fc.π₁ , -×Fc.π₂)

        comparison⋆pairing : comparison D.⋆ pairing ≡ D.id
        comparison⋆pairing = -×Fc.,p-extensionality
          (D.⋆Assoc _ _ _ ∙ D.⟨ refl ⟩⋆⟨ -×Fc.×β₁ ⟩
            ∙ cong fst (F⟨-×c⟩.×ue.β Γ) ∙ sym (D.⋆IdL _))
          (D.⋆Assoc _ _ _ ∙ D.⟨ refl ⟩⋆⟨ -×Fc.×β₂ ⟩
            ∙ cong snd (F⟨-×c⟩.×ue.β Γ) ∙ sym (D.⋆IdL _))

        key : ∀ g h
          → h D.⋆ F ⟪ -×c.π₁ ⟫ ≡ F ⟪ -×c.π₁ ⟫ D.⋆ g
          → h D.⋆ F ⟪ -×c.π₂ ⟫ ≡ F ⟪ -×c.π₂ ⟫
          → pairing D.⋆ ((-×Fc.π₁ D.⋆ g -×Fc.,p -×Fc.π₂)
              D.⋆ (F⟨-×c⟩.×ue.intro exp.vert (-×Fc.π₁ , -×Fc.π₂)
                D.⋆ F ⟪ exp.app ⟫))
            ≡ h D.⋆ F ⟪ exp.app ⟫
        key g h e₁ e₂ =
          sym (D.⋆Assoc _ _ _) ∙ sym (D.⋆Assoc _ _ _)
          ∙ D.⟨ F⟨-×c⟩.×ue.extensionality exp.vert (ΣPathP
              ( D.⋆Assoc _ _ _
                ∙ D.⟨ refl ⟩⋆⟨ cong fst (F⟨-×c⟩.×ue.β exp.vert) ⟩
                ∙ D.⋆Assoc _ _ _ ∙ D.⟨ refl ⟩⋆⟨ -×Fc.×β₁ ⟩
                ∙ sym (D.⋆Assoc _ _ _) ∙ D.⟨ -×Fc.×β₁ ⟩⋆⟨ refl ⟩ ∙ sym e₁
              , D.⋆Assoc _ _ _
                ∙ D.⟨ refl ⟩⋆⟨ cong snd (F⟨-×c⟩.×ue.β exp.vert) ⟩
                ∙ D.⋆Assoc _ _ _ ∙ D.⟨ refl ⟩⋆⟨ -×Fc.×β₂ ⟩
                ∙ -×Fc.×β₂ ∙ sym e₂)) ⟩⋆⟨ refl ⟩

module _ (C : CartesianClosedCategory ℓC ℓC') (D : CartesianCategory ℓD ℓD')
  (F : CartesianFunctor (C .CartesianClosedCategory.CC)
    (D .CartesianCategory.C))
  where
  private
    module C = CartesianClosedCategory C
    module D = CartesianCategory D

  preservesExponentials : Type _
  preservesExponentials = ∀ c d → preservesExponential (F .fst)
    (λ Γ → C.bp (Γ , c)) (λ X → D.bp (X , F .fst ⟅ c ⟆))
    (λ Γ → F .snd Γ c) (C.exps c d)

module _ (C : CartesianClosedCategory ℓC ℓC') where
  private
    module C = CartesianClosedCategory C

  IdCartesianFunctor : CartesianFunctor C.CC C.C
  IdCartesianFunctor .fst = Id
  IdCartesianFunctor .snd c c' = C.bp (c , c') .UniversalElement.universal

  IdPreservesTerminal : preservesTerminal' Id C.term
  IdPreservesTerminal = C.term .UniversalElement.universal

  IdPreservesExponentials : preservesExponentials C C.CC IdCartesianFunctor
  IdPreservesExponentials c d = veryStrictlyPreservesUniversalElement
    (ExponentialComparison Id (λ Γ → C.bp (Γ , c)) (λ Γ → C.bp (Γ , c))
      (λ Γ → IdCartesianFunctor .snd Γ c) d)
    (C.exps c d) (C.exps c d .UniversalElement.element)
    (C.exps c d .UniversalElement.universal)
    (sym (C.⋆IdL _) ∙ cong (C._⋆ C.exps c d .UniversalElement.element)
      (UniversalElementNotation.weak-η (C.bp (_ , c))
        ∙ sym (C.⋆IdL _)
        ∙ cong (C.id C.⋆_) (UniversalElementNotation.intro⟨_⟩ (C.bp (_ , c))
            (sym (ΣPathP (C.⋆IdL _ , C.⋆IdL _))))))
