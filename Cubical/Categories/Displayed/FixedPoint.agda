-- Displayed and vertical fixed points
--
-- These are "displayed diagrammatic concepts", maybe the properties
-- we prove here can be generalized?

-- TODO: split this into base and properties
module Cubical.Categories.Displayed.FixedPoint where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.More

import Cubical.Data.Equality as Eq

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.FixedPoint
open import Cubical.Categories.NaturalTransformation

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Functor.More
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.NaturalTransformation.More
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.Cartesian
open import Cubical.Categories.Displayed.Instances.Reindex.Fibration

open Category
open Functor
open Functorᴰ
open NatTrans
open NatTransᴰ

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' ℓD ℓD' ℓDᴰ ℓDᴰ' : Level

module _ {C : Category ℓC ℓC'} (Cᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module C = Category C
    module Cᴰ = ChosenReindNotation Cᴰ
  fixed-pointᴰ : ∀ {𝟙 x}{f : C [ x , x ]}
    → fixed-point C 𝟙 f
    → (𝟙ᴰ : Cᴰ.ob[ 𝟙 ])
    → {xᴰ : Cᴰ.ob[ x ]}
    → Cᴰ.Hom[ f ][ xᴰ , xᴰ ] → Type _
  fixed-pointᴰ {𝟙} {x} {f} (fix⟨f⟩ , fix⟨f⟩f≡fix⟨f⟩) 𝟙ᴰ {xᴰ} fᴰ =
    Σ[ fixᴰ⟨fᴰ⟩ ∈ Cᴰ.Hom[ fix⟨f⟩ ][ 𝟙ᴰ , xᴰ ] ]
    ((fixᴰ⟨fᴰ⟩ Cᴰ.⋆ᴰ fᴰ) Cᴰ.≡[ fix⟨f⟩f≡fix⟨f⟩ ] fixᴰ⟨fᴰ⟩)

  fixed-pointⱽ : (y : C.ob) (𝟙ⱽ : Cᴰ.ob[ y ]) {xⱽ : Cᴰ.ob[ y ]} →
                  Cᴰ.v[ y ] [ xⱽ , xⱽ ] → Type ℓCᴰ'
  fixed-pointⱽ = λ (y : C .ob) → fixed-point Cᴰ.v[ y ]

  module _ (EqId⋆ : ∀ {x} → C.id {x} C.⋆ C.id Eq.≡ C.id) (y : C.ob) (𝟙ⱽ : Cᴰ.ob[ y ]) {xⱽ : Cᴰ.ob[ y ]}
    (fⱽ : Cᴰ.v[ y ] [ xⱽ , xⱽ ]) where
    fixed-pointⱽEq : Type _
    fixed-pointⱽEq = fixed-point (Cᴰ.F.Eqv[ EqId⋆ ] y) 𝟙ⱽ fⱽ

    fixed-pointⱽEq→ⱽ : fixed-pointⱽEq → fixed-pointⱽ y 𝟙ⱽ fⱽ
    fixed-pointⱽEq→ⱽ fix⟨fⱽ⟩ .fst = fix⟨fⱽ⟩ .fst
    fixed-pointⱽEq→ⱽ fix⟨fⱽ⟩ .snd = Cᴰ.rectifyOut
      (Cᴰ.reind-∫≡ _ _ ∙ Cᴰ.F.reindEq-filler _ ∙ Cᴰ.≡in (fix⟨fⱽ⟩ .snd))

  -- TODO: this is probably a way better definition to use in practice bc of the lack of reind
  fixed-pointⱽ' : (y : C.ob) (𝟙ⱽ : Cᴰ.ob[ y ]) {xⱽ : Cᴰ.ob[ y ]} →
                  Cᴰ.v[ y ] [ xⱽ , xⱽ ] → Type ℓCᴰ'
  fixed-pointⱽ' y = fixed-pointᴰ (id-fixed-point C y)

  -- -- TODO: is this one even better?
  -- module _ (y : C.ob) (𝟙ⱽ : Cᴰ.ob[ y ]) {xⱽ : Cᴰ.ob[ y ]} (id~ : singl (C .id {x = y})) (fⱽ : Cᴰ.Hom[ id~ .fst ][ xⱽ , xⱽ ]) where
  --   fixed-pointⱽ'' : Type ℓCᴰ'
  --   fixed-pointⱽ'' = fixed-pointᴰ (id~-fixed-point C y id~) 𝟙ⱽ fⱽ

  --   fixed-pointⱽ''→ⱽ : fixed-pointⱽ y 𝟙 fⱽ
  --   fixed-pointⱽ''→ⱽ = ?


  module _ (y : C.ob) (𝟙ⱽ : Cᴰ.ob[ y ]) {xⱽ : Cᴰ.ob[ y ]} (fⱽ : Cᴰ.v[ y ] [ xⱽ , xⱽ ]) where
    fixed-pointⱽ'→ⱽ : fixed-pointⱽ' y 𝟙ⱽ fⱽ → fixed-pointⱽ y 𝟙ⱽ fⱽ
    fixed-pointⱽ'→ⱽ fpⱽ' .fst = fpⱽ' .fst
    fixed-pointⱽ'→ⱽ fpⱽ' .snd = Cᴰ.rectifyOut
      (Cᴰ.reind-∫≡ _ _ ∙ (Cᴰ.≡in $ fpⱽ' .snd))

module _ {C : Category ℓC ℓC'} (Cᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module C = Category C
    module Cᴰ = ChosenReindNotation Cᴰ

  -- Theorem: To construct a displayed fixed point it is
  -- sufficient to have a vertical fixed point for a cartesian
  -- lift of the fixed point in the base.
  module _ {𝟙 x}{f : C [ x , x ]}
      (fix⟨f⟩ : fixed-point C 𝟙 f)
      (𝟙ᴰ : Cᴰ.ob[ 𝟙 ])
      {xᴰ : Cᴰ.ob[ x ]}
      (fᴰ : Cᴰ.Hom[ f ][ xᴰ , xᴰ ])
      (fix⟨f⟩*xᴰ : CartesianLift Cᴰ (fix⟨f⟩ .fst) xᴰ) where
    private module fix⟨f⟩*xᴰ = CartesianLiftNotation Cᴰ fix⟨f⟩*xᴰ
    fixed-pointⱽ→ᴰ :
      fixed-pointⱽ Cᴰ 𝟙 𝟙ᴰ {xⱽ = fix⟨f⟩*xᴰ .fst}
        (fix⟨f⟩*xᴰ.introᴰ (Cᴰ.reind (C.⟨ C.⋆IdL _ ⟩⋆⟨ refl ⟩
            ∙ fix⟨f⟩ .snd ∙ sym (C.⋆IdL _))
          (fix⟨f⟩*xᴰ.πⱽ Cᴰ.⋆ᴰ fᴰ)))
      → fixed-pointᴰ Cᴰ fix⟨f⟩ 𝟙ᴰ fᴰ
    fixed-pointⱽ→ᴰ fixⱽ⟨f⟩ .fst =
      Cᴰ.reind (C.⋆IdL _) $ fixⱽ⟨f⟩ .fst fix⟨f⟩*xᴰ.⋆πⱽ
    fixed-pointⱽ→ᴰ fixⱽ⟨f⟩ .snd = Cᴰ.rectifyOut
      (Cᴰ.⟨ Cᴰ.reind-∫≡ _ _ ⟩⋆⟨⟩
      ∙ (Cᴰ.⟨ fix⟨f⟩*xᴰ.⋆πⱽ≡⋆ᴰπⱽ _ ⟩⋆⟨⟩ ∙ Cᴰ.⋆Assoc _ _ _)
      ∙ Cᴰ.⟨⟩⋆⟨ sym (Cᴰ.reind-∫≡ _ _) ∙ (sym $ fix⟨f⟩*xᴰ.βᴰ _) ⟩
      ∙ sym fix⟨f⟩*xᴰ.⋆πⱽ-natural
      ∙ fix⟨f⟩*xᴰ.⟨ sym (Cᴰ.reind-∫≡ _ _) ∙ (Cᴰ.≡in $ fixⱽ⟨f⟩ .snd) ⟩⋆πⱽ
      ∙ sym (Cᴰ.reind-∫≡ _ _))

-- Guarded fixed point version of the theorem
--
-- Maybe possible to generalize to where ▷ⱽ is displayed over ▷ in the
-- base (with the current being the trivial case where ▷ = Id)
record GuardedLogic (C : Category ℓC ℓC') (ℓCᴰ ℓCᴰ' : Level) : Type (ℓ-suc (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓCᴰ ℓCᴰ'))) where
  field
    chosenReindCᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ'
  open ChosenReindCategoryᴰ chosenReindCᴰ public using (Cᴰ)
  field
    ▷ⱽ : Functorⱽ Cᴰ Cᴰ
    next : NatTransᴰ (idTrans Id) Idᴰ ▷ⱽ
    isFibCᴰ : isFibration chosenReindCᴰ
    termⱽ : Terminalsⱽ chosenReindCᴰ
  module C = Category C
  module Cᴰ = ChosenReindNotation chosenReindCᴰ

  field
    gfpⱽ :
    -- ⋆ⱽ here is killing me
      ∀ {A : C.ob} {Aᴰ : Cᴰ.ob[ A ]} (f : Cᴰ.v[ A ] [ ▷ⱽ .F-obᴰ Aᴰ , Aᴰ ])
        → fixed-pointⱽ chosenReindCᴰ A (termⱽ A .fst) (next .N-obᴰ Aᴰ Cᴰ.⋆ⱽ f)

  module _
    𝟙 A Aᴰ
    (δ : C [ A , A ])
    (M : C [ A , A ])
    (θᴰ : Cᴰ.Hom[ δ ][ ▷ⱽ .F-obᴰ Aᴰ , Aᴰ ])
    (Mᴰ : Cᴰ.Hom[ M ][ Aᴰ , Aᴰ ])
    (gfix⟨M⟩ : fixed-point C 𝟙 (δ C.⋆ M))
    where
    private
      module isFibCᴰ = FibrationNotation chosenReindCᴰ isFibCᴰ
    module _ where
      private
        vfix⟨M⟩ = gfpⱽ (isFibCᴰ.introⱽ
          (Cᴰ.reind (C.⟨ C.⋆IdL _ ⟩⋆⟨ refl ⟩ ∙ gfix⟨M⟩ .snd)
          (▷ⱽ .F-homᴰ isFibCᴰ.πⱽ Cᴰ.⋆ᴰ (θᴰ Cᴰ.⋆ᴰ Mᴰ))))
      gfixⱽ→ᴰ : fixed-pointᴰ chosenReindCᴰ gfix⟨M⟩ (termⱽ 𝟙 .fst)
        ((next .N-obᴰ Aᴰ Cᴰ.⋆ⱽᴰ θᴰ) Cᴰ.⋆ᴰ Mᴰ)
      gfixⱽ→ᴰ = fixed-pointⱽ→ᴰ chosenReindCᴰ gfix⟨M⟩ (termⱽ 𝟙 .fst)
        ((next .N-obᴰ Aᴰ Cᴰ.⋆ⱽᴰ θᴰ) Cᴰ.⋆ᴰ Mᴰ)
        (isFibCᴰ Aᴰ 𝟙 (gfix⟨M⟩ .fst))
        ( vfix⟨M⟩ .fst
        , cong (vfix⟨M⟩ .fst Cᴰ.⋆ⱽ_)
            (Cᴰ.rectifyOut
              (isFibCᴰ.introᴰ≡' (sym (C.⋆IdL C.id))
                (Cᴰ.reind-∫≡ _ _
                ∙ Cᴰ.⟨⟩⋆⟨ Cᴰ.⟨ Cᴰ.reind-∫≡ _ _ ⟩⋆⟨⟩ ∙ Cᴰ.⋆Assoc _ _ _ ⟩
                ∙ sym (Cᴰ.⋆Assoc _ _ _)
                ∙ Cᴰ.⟨ ∫NT next .N-hom _ ⟩⋆⟨⟩
                ∙ Cᴰ.⋆Assoc _ _ _
                ∙ Cᴰ.⟨⟩⋆⟨ sym (Cᴰ.reind-∫≡ _ _) ∙ sym (Cᴰ.⋆IdL _)
                    ∙ sym (isFibCᴰ.βᴰ _) ⟩
                ∙ sym isFibCᴰ.⋆πⱽ-natural)
              ∙ sym (Cᴰ.reind-∫≡ _ _)))
          ∙ vfix⟨M⟩ .snd)

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (Dᴰ : ChosenReindCategoryᴰ D ℓDᴰ ℓDᴰ') (F : Functor C D)
  where
  private
    module C = Category C
    module CR = ChosenReindNotation Dᴰ

  reindexFixed-pointⱽ : ∀ {x} {𝟙ⱽ xⱽ : CR.ob[ F ⟅ x ⟆ ]}
    {fⱽ : CR.Hom[ F ⟪ C.id ⟫ ][ xⱽ , xⱽ ]}
    → fixed-pointⱽ Dᴰ (F ⟅ x ⟆) 𝟙ⱽ (CR.reind (F .F-id) fⱽ)
    → fixed-pointⱽ (reindexChosenReind Dᴰ F) x 𝟙ⱽ fⱽ
  reindexFixed-pointⱽ fix .fst = CR.reind (sym (F .F-id)) (fix .fst)
  reindexFixed-pointⱽ {fⱽ = fⱽ} fix .snd = CR.rectifyOut
    (CR.reind-∫≡ _ _
    ∙ CR.reind-∫≡ _ _
    ∙ CR.⟨ CR.reind-∫≡ _ _ ⟩⋆⟨ sym (CR.reind-∫≡ _ fⱽ) ⟩
    ∙ sym (CR.reind-∫≡ _ _)
    ∙ cong (_ ,_) (fix .snd)
    ∙ sym (CR.reind-∫≡ _ _))

  module _ {𝟙 x : C.ob} {𝟙ᴰ : CR.ob[ F ⟅ 𝟙 ⟆ ]} {xᴰ : CR.ob[ F ⟅ x ⟆ ]}
    {f : C [ x , x ]}
    (fix⟨f⟩ : fixed-point C 𝟙 f)
    (fᴰ : CR.Hom[ F ⟪ f ⟫ ][ xᴰ , xᴰ ])
    where
    reindexFixed-pointᴰ :
      fixed-pointᴰ Dᴰ (F-hom-fixed-point F fix⟨f⟩) 𝟙ᴰ fᴰ
      → fixed-pointᴰ (reindexChosenReind Dᴰ F) fix⟨f⟩ 𝟙ᴰ fᴰ
    reindexFixed-pointᴰ fixᴰ⟨fᴰ⟩ .fst = fixᴰ⟨fᴰ⟩ .fst
    reindexFixed-pointᴰ fixᴰ⟨fᴰ⟩ .snd = CR.rectifyOut
      (CR.reind-∫≡ _ _ ∙ CR.F.≡in (fixᴰ⟨fᴰ⟩ .snd))

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} (F : Functor C D)
  (L : GuardedLogic D ℓDᴰ ℓDᴰ')
  where
  private
    module L = GuardedLogic L
    module CR = ChosenReindNotation L.chosenReindCᴰ

  open GuardedLogic
  open NatTransᴰ

  reindexGuardedLogic : GuardedLogic C ℓDᴰ ℓDᴰ'
  reindexGuardedLogic .chosenReindCᴰ =
    reindexChosenReind L.chosenReindCᴰ F
  reindexGuardedLogic .▷ⱽ =
    introFⱽ L.chosenReindCᴰ F (L.▷ⱽ ∘Fⱽᴰ π L.chosenReindCᴰ F)
  reindexGuardedLogic .next .N-obᴰ xᴰ =
    CR.reind (sym (F .F-id)) (L.next .N-obᴰ xᴰ)
  reindexGuardedLogic .next .N-homᴰ {f = f} fᴰ =
    CR.rectifyOut {e' = cong (F ⟪_⟫) (idTrans (Id {C = C}) .N-hom f)}
      (CR.reind-∫≡ _ _ ∙ CR.⟨ refl ⟩⋆⟨ CR.reind-∫≡ _ _ ⟩
      ∙ L.Cᴰ.≡in (L.next .N-homᴰ fᴰ)
      ∙ sym (CR.reind-∫≡ _ _ ∙ CR.⟨ CR.reind-∫≡ _ _ ⟩⋆⟨ refl ⟩))
  reindexGuardedLogic .isFibCᴰ =
    isFibrationReindex L.chosenReindCᴰ F L.isFibCᴰ
  reindexGuardedLogic .termⱽ =
    TerminalsⱽReindex L.chosenReindCᴰ F L.termⱽ
  reindexGuardedLogic .gfpⱽ {A} {Aᴰ} f =
    reindexFixed-pointⱽ L.chosenReindCᴰ F
    ( fp .fst
    , cong (fp .fst L.Cᴰ.⋆ⱽ_)
        (CR.rectifyOut
          (CR.reind-∫≡ _ _
          ∙ CR.reind-∫≡ _ _
          ∙ CR.reind-∫≡ _ _
          ∙ CR.⟨ CR.reind-∫≡ _ _ ⟩⋆⟨ sym (CR.reind-∫≡ _ f) ⟩
          ∙ sym (CR.reind-∫≡ _ _)))
      ∙ fp .snd)
    where
    fp = L.gfpⱽ (CR.reind (F .F-id) f)
