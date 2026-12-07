{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Presheaf.Uncurried.Representable where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Dependent
open import Cubical.Foundations.Equiv.Dependent.More
open Cubical.Foundations.Equiv.Dependent.More public using (substReindOver)
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Foundations.More hiding (_≡[_]_; rectify)
open import Cubical.Foundations.HLevels.More

open import Cubical.Data.Unit
open import Cubical.Data.Sigma
import Cubical.Data.Equality as Eq

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.TotalCategory
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Constructions
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable hiding (Elements)
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.More

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Functor.More
open import Cubical.Categories.Displayed.BinProduct
open import Cubical.Categories.Displayed.Instances.Functor.Base
open import Cubical.Categories.Displayed.Instances.Sets.Base as Curried hiding (_[-][-,_])
open import Cubical.Categories.Displayed.Instances.BinProduct.More
open import Cubical.Categories.Displayed.Instances.Graph.Presheaf
import Cubical.Categories.Displayed.Presheaf.Base as Curried
  hiding (Presheafᴰ; Presheafⱽ; module PresheafᴰNotation)
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base

private
  variable
    ℓ ℓ' ℓᴰ ℓᴰ' : Level
    ℓA ℓB ℓAᴰ ℓBᴰ : Level
    ℓC ℓC' ℓCᴰ ℓCᴰ' : Level
    ℓD ℓD' ℓDᴰ ℓDᴰ' : Level
    ℓP ℓQ ℓR ℓPᴰ ℓPᴰ' ℓQᴰ ℓQᴰ' ℓRᴰ : Level

open Category
open Functor
open Functorᴰ
open PshHom
open PshIso
open NatTrans
open NatIso
open Iso
open isIsoOver

module _ {C : Category ℓC ℓC'}{x : C .ob} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module Cᴰ = Fibers Cᴰ
  _[-][-,_] : Cᴰ.ob[ x ] → Presheafⱽ x Cᴰ ℓCᴰ'
  _[-][-,_] xᴰ .F-ob (Γ , Γᴰ , f) = ( Cᴰ [ f ][ Γᴰ , xᴰ ]) , Cᴰ.isSetHomᴰ
  _[-][-,_] xᴰ .F-hom {x = z , zᴰ , f}{y = y , yᴰ , g} (γ , γᴰ , γ⋆f≡g) fᴰ =
    Cᴰ.reind γ⋆f≡g $ γᴰ Cᴰ.⋆ᴰ fᴰ
  _[-][-,_] xᴰ .F-id =
    funExt λ fᴰ → Cᴰ.rectifyOut $ Cᴰ.reind-filler⁻ _ ∙ Cᴰ.⋆IdL _
  _[-][-,_] xᴰ .F-seq (γ , γᴰ , _) (σ , σᴰ , _) =
    funExt λ fᴰ → Cᴰ.rectifyOut $
      Cᴰ.reind-filler⁻ _
      ∙ Cᴰ.⋆Assoc _ _ _
      ∙ Cᴰ.⟨⟩⋆⟨ Cᴰ.reind-filler _ ⟩
      ∙ Cᴰ.reind-filler _

  ∫Repr-iso : ∀ {xᴰ}
    → PshIso (PresheafᴰNotation.∫ Cᴰ (C [-, x ]) (_[-][-,_] xᴰ))
             ((∫C Cᴰ) [-, x , xᴰ ])
  ∫Repr-iso {xᴰ} .trans .N-ob (y , yᴰ) (f , fᴰ) = f , fᴰ
  ∫Repr-iso {xᴰ} .trans .N-hom = λ _ _ _ _ → sym $ Cᴰ.reind-filler _
  ∫Repr-iso {xᴰ} .nIso (y , yᴰ) .fst (f , fᴰ) = f , fᴰ
  ∫Repr-iso {xᴰ} .nIso (y , yᴰ) .snd .fst _ = refl
  ∫Repr-iso {xᴰ} .nIso (y , yᴰ) .snd .snd _ = refl

module _ {C : Category ℓC ℓC'}{x : C .ob}
  (Cᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module Cᴰ = ChosenReindNotation Cᴰ

  ChosenRepr : Cᴰ.ob[ x ] → Presheafⱽ x Cᴰ.Cᴰ ℓCᴰ'
  ChosenRepr xᴰ .F-ob (Γ , Γᴰ , f) = ( Cᴰ.Cᴰ [ f ][ Γᴰ , xᴰ ]) , Cᴰ.isSetHomᴰ
  ChosenRepr xᴰ .F-hom (γ , γᴰ , γ⋆f≡g) fᴰ = Cᴰ.reind⟨ γ⋆f≡g ⟩ (γᴰ Cᴰ.⋆ᴰ fᴰ)
  ChosenRepr xᴰ .F-id =
    funExt λ fᴰ → Cᴰ.rectifyOut $ Cᴰ.reind-∫≡ _ _ ∙ Cᴰ.⋆IdL _
  ChosenRepr xᴰ .F-seq (γ , γᴰ , _) (σ , σᴰ , _) =
    funExt λ fᴰ → Cᴰ.rectifyOut $
      Cᴰ.reind-∫≡ _ _
      ∙ Cᴰ.⋆Assoc _ _ _
      ∙ Cᴰ.F.⟨⟩⋆⟨ sym (Cᴰ.reind-∫≡ _ _) ⟩
      ∙ sym (Cᴰ.reind-∫≡ _ _)

  Repr≅ChosenRepr : ∀ xᴰ → PshIsoⱽ (_[-][-,_] Cᴰ.Cᴰ xᴰ) (ChosenRepr xᴰ)
  Repr≅ChosenRepr xᴰ = Isos→PshIso (λ _ → idIso) λ _ _ _ fᴰ →
    Cᴰ.rectifyOut (Cᴰ.F.reind-filler⁻ _ ∙ sym (Cᴰ.reind-∫≡ _ _))

  reindPsh-squareChosenReind : ∀ {ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆}
    {B : Category ℓ₁ ℓ₂} {C' : Category ℓ₃ ℓ₄} {D' : Category ℓ₅ ℓ₆}
    (F : Functor B C') (G : Functor C' (Cᴰ.Cᴰ / (C [-, x ])))
    (H : Functor B D') (K : Functor D' (Cᴰ.Cᴰ / (C [-, x ])))
    (xᴰ : Cᴰ.ob[ x ]) (α : NatIso (G ∘F F) (K ∘F H))
    → PshIso (reindPsh F (reindPsh G (_[-][-,_] Cᴰ.Cᴰ xᴰ)))
        (reindPsh H (reindPsh K (_[-][-,_] Cᴰ.Cᴰ xᴰ)))
  reindPsh-squareChosenReind F G H K xᴰ α =
    reindPshIso F (reindPshIso G (Repr≅ChosenRepr xᴰ))
    ⋆PshIso reindPsh-square F G H K (ChosenRepr xᴰ) α
    ⋆PshIso reindPshIso H (reindPshIso K (invPshIso (Repr≅ChosenRepr xᴰ)))

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
  module _ {P : Presheaf C ℓP} (Pᴰ : Presheafᴰ P Cᴰ ℓPᴰ) where
    private
      module P = PresheafNotation P
      module Pᴰ = PresheafᴰNotation Cᴰ P Pᴰ
    yoRecᴰ : ∀ {x}{xᴰ}{p : P.p[ x ]} (pᴰ : Pᴰ.p[ p ][ xᴰ ]) → PshHomᴰ (yoRec P p) (Cᴰ [-][-, xᴰ ]) Pᴰ
    yoRecᴰ pᴰ .N-ob (Γ , Γᴰ , f) fᴰ = fᴰ Pᴰ.⋆ᴰ pᴰ
    yoRecᴰ pᴰ .N-hom _ _ _ _ =
      Pᴰ.rectifyOut $
        Pᴰ.⟨ Cᴰ.reind-filler⁻ _ ⟩⋆⟨⟩
        ∙ Pᴰ.⋆Assocᴰ _ _ _
        ∙ (sym $ Pᴰ.⋆ᴰ-reind _ _ _)

  module _ {x : C .ob} (Pⱽ : Presheafⱽ x Cᴰ ℓPᴰ) where
    private
      module Pⱽ = PresheafᴰNotation Cᴰ (C [-, x ]) Pⱽ

    yoRecⱽ : ∀ {xᴰ} → Pⱽ.p[ C.id ][ xᴰ ] → PshHomⱽ (Cᴰ [-][-, xᴰ ]) Pⱽ
    yoRecⱽ pⱽ .N-ob (Γ , Γᴰ , f) gᴰ = Pⱽ .F-hom (f , gᴰ , C.⋆IdR _) pⱽ
    yoRecⱽ pⱽ .N-hom (Γ , Γᴰ , f) (Δ , Δᴰ , g) (h , hᴰ , h⋆g≡f) gᴰ =
      congS (λ z → Pⱽ .F-hom z pⱽ)
        (ΣPathP ((sym h⋆g≡f) ,
                 (ΣPathP ((Cᴰ.rectify $ Cᴰ.≡out $ sym $ Cᴰ.reind-filler _) ,
                 isProp→PathP (λ _ → C.isSetHom _ _) _ _))))
      ∙ funExt⁻ (Pⱽ .F-seq (g , gᴰ , C.⋆IdR g) (h , hᴰ , h⋆g≡f)) pⱽ

    yoRecⱽ-UMP :
      ∀ {xᴰ}
      → Iso (PshHomⱽ (Cᴰ [-][-, xᴰ ]) Pⱽ) (Pⱽ.p[ C.id ][ xᴰ ])
    yoRecⱽ-UMP .fun α = α .N-ob _ Cᴰ.idᴰ
    yoRecⱽ-UMP .inv = yoRecⱽ
    yoRecⱽ-UMP .sec pⱽ = Pⱽ.rectifyOut (Pⱽ.formal-reind-filler _ _)
    yoRecⱽ-UMP {xᴰ} .ret α = makePshHomPath (funExt (λ /ob@(Γ , Γᴰ , f) → funExt (λ fᴰ →
      Pⱽ.rectifyOut $ (Pⱽ.⋆ᴰ-reind _ _ _) ∙ sym (∫PshHomⱽ α .N-hom _ _ _ _)
        ∙ congN-obⱽ α ((sym $ Cᴰ.reind-filler _) ∙ Cᴰ.⋆IdR _))))
      where ∫α = ∫PshHomⱽ α

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ')
         (x : C .Category.ob) (Pⱽ : Presheafⱽ x Cᴰ ℓPᴰ) where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    module Pⱽ = PresheafᴰNotation Cᴰ (C [-, x ]) Pⱽ

  Representableⱽ : Type _
  Representableⱽ = Σ[ xᴰ ∈ Cᴰ.ob[ x ] ] PshIsoⱽ (Cᴰ [-][-, xᴰ ]) Pⱽ

  ∫Representableⱽ : Representableⱽ → RepresentationPshIso (PresheafᴰNotation.∫ Cᴰ (C [-, x ]) Pⱽ)
  ∫Representableⱽ (xᴰ , repr) .fst = x , xᴰ
  ∫Representableⱽ (xᴰ , repr) .snd =
    invPshIso (∫Repr-iso Cᴰ) ⋆PshIso ∫PshIsoⱽ repr

  record UniversalElementⱽ'
    : Type (ℓ-max ℓC $ ℓ-max ℓC' $ ℓ-max ℓCᴰ $ ℓ-max ℓCᴰ' $ ℓPᴰ) where
    field
      vertexⱽ : Cᴰ.ob[ x ]
      elementⱽ : Pⱽ.p[ C.id ][ vertexⱽ ]
      universalⱽ : isPshIsoⱽ {P = C [-, x ]} (Cᴰ [-][-, vertexⱽ ]) Pⱽ (yoRecⱽ Pⱽ elementⱽ)

    toPshIsoⱽ : PshIsoⱽ (Cᴰ [-][-, vertexⱽ ]) Pⱽ
    toPshIsoⱽ .trans = yoRecⱽ Pⱽ elementⱽ
    toPshIsoⱽ .nIso = universalⱽ

    REPRⱽ : Representableⱽ
    REPRⱽ .fst = vertexⱽ
    REPRⱽ .snd = toPshIsoⱽ

  module RepresentableⱽNotation (reprⱽ : Representableⱽ) where
    vertexⱽ : Cᴰ.ob[ x ]
    vertexⱽ = reprⱽ .fst

    _⋆elementⱽ : ∀ {Γ Γᴰ} {f : C [ Γ , x ]}
      → Cᴰ [ f ][ Γᴰ , vertexⱽ ] → Pⱽ.p[ f ][ Γᴰ ]
    fᴰ ⋆elementⱽ = reprⱽ .snd .trans .N-ob (_ , _ , _) fᴰ

    elementⱽ : Pⱽ.p[ C.id ][ vertexⱽ ]
    elementⱽ = Cᴰ.idᴰ ⋆elementⱽ

    introⱽ : ∀ {Γ Γᴰ} {f : C [ Γ , x ]}
      → Pⱽ.p[ f ][ Γᴰ ] → Cᴰ [ f ][ Γᴰ , vertexⱽ ]
    introⱽ = reprⱽ .snd .nIso (_ , _ , _) .fst

    opaque
      cong-introⱽ : ∀ {Γ Γᴰ} {f f' : C [ Γ , x ]}
        {pᴰ : Pⱽ.p[ f ][ Γᴰ ]} {p'ᴰ : Pⱽ.p[ f' ][ Γᴰ ]}
        → pᴰ Pⱽ.∫≡ p'ᴰ
        → introⱽ pᴰ Cᴰ.∫≡ introⱽ p'ᴰ
      cong-introⱽ pᴰ≡p'ᴰ i = pᴰ≡p'ᴰ i .fst , introⱽ (pᴰ≡p'ᴰ i .snd)

      ⟨_⟩⋆elementⱽ : ∀ {Γ Γᴰ} {f f' : C [ Γ , x ]}
        {fᴰ : Cᴰ [ f ][ Γᴰ , vertexⱽ ]} {f'ᴰ : Cᴰ [ f' ][ Γᴰ , vertexⱽ ]}
        → fᴰ Cᴰ.∫≡ f'ᴰ
        → (fᴰ ⋆elementⱽ) Pⱽ.∫≡ (f'ᴰ ⋆elementⱽ)
      ⟨ fᴰ≡f'ᴰ ⟩⋆elementⱽ i = fᴰ≡f'ᴰ i .fst , (fᴰ≡f'ᴰ i .snd) ⋆elementⱽ

      ⋆elementⱽ-natural : ∀ {Δ Γ Δᴰ Γᴰ} {γ : C [ Δ , Γ ]} {f : C [ Γ , x ]}
        (γᴰ : Cᴰ [ γ ][ Δᴰ , Γᴰ ]) (fᴰ : Cᴰ [ f ][ Γᴰ , vertexⱽ ])
        → ((γᴰ Cᴰ.⋆ᴰ fᴰ) ⋆elementⱽ) Pⱽ.∫≡ (γᴰ Pⱽ.⋆ᴰ (fᴰ ⋆elementⱽ))
      ⋆elementⱽ-natural γᴰ fᴰ =
        ⟨ Cᴰ.reind-filler _ ⟩⋆elementⱽ
        ∙ Pⱽ.≡in (reprⱽ .snd .trans .N-hom _ _ (_ , γᴰ , refl) fᴰ)

      ⋆elementⱽ≡⋆ᴰelementⱽ : ∀ {Γ Γᴰ} {f : C [ Γ , x ]}
        (fᴰ : Cᴰ [ f ][ Γᴰ , vertexⱽ ])
        → (fᴰ ⋆elementⱽ) Pⱽ.∫≡ (fᴰ Pⱽ.⋆ᴰ elementⱽ)
      ⋆elementⱽ≡⋆ᴰelementⱽ fᴰ =
        ⟨ sym $ Cᴰ.⋆IdR _ ⟩⋆elementⱽ ∙ ⋆elementⱽ-natural fᴰ Cᴰ.idᴰ

      ∫βⱽ : ∀ {Γ Γᴰ} {f : C [ Γ , x ]} (pᴰ : Pⱽ.p[ f ][ Γᴰ ])
        → (introⱽ pᴰ ⋆elementⱽ) Pⱽ.∫≡ pᴰ
      ∫βⱽ pᴰ = Pⱽ.≡in $ reprⱽ .snd .nIso (_ , _ , _) .snd .fst pᴰ

      ∫βⱽ' : ∀ {Γ Γᴰ} {f : C [ Γ , x ]} (pᴰ : Pⱽ.p[ f ][ Γᴰ ])
        → (introⱽ pᴰ Pⱽ.⋆ᴰ elementⱽ) Pⱽ.∫≡ pᴰ
      ∫βⱽ' pᴰ = sym (⋆elementⱽ≡⋆ᴰelementⱽ _) ∙ ∫βⱽ pᴰ

      ∫ηⱽ : ∀ {Γ Γᴰ} {f : C [ Γ , x ]} (fᴰ : Cᴰ [ f ][ Γᴰ , vertexⱽ ])
        → fᴰ Cᴰ.∫≡ introⱽ (fᴰ ⋆elementⱽ)
      ∫ηⱽ fᴰ = Cᴰ.≡in $ sym $ reprⱽ .snd .nIso (_ , _ , _) .snd .snd fᴰ

      ∫ηⱽ' : ∀ {Γ Γᴰ} {f : C [ Γ , x ]} (fᴰ : Cᴰ [ f ][ Γᴰ , vertexⱽ ])
        → fᴰ Cᴰ.∫≡ introⱽ (fᴰ Pⱽ.⋆ᴰ elementⱽ)
      ∫ηⱽ' fᴰ = ∫ηⱽ fᴰ ∙ cong-introⱽ (⋆elementⱽ≡⋆ᴰelementⱽ fᴰ)

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ')
         (P : Presheaf C ℓP) (Pᴰ : Presheafᴰ P Cᴰ ℓPᴰ) where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    module P = PresheafNotation P
    module Pᴰ = PresheafᴰNotation Cᴰ P Pᴰ
  open UniversalElementNotation

  isUniversalᴰ : ∀ (ue : UniversalElement C P) {vᴰ} (eᴰ : Pᴰ.p[ ue .element ][ vᴰ ]) → Type _
  isUniversalᴰ ue {vᴰ = vᴰ} eᴰ = isPshIsoᴰ (asPshIso ue) (Cᴰ [-][-, vᴰ ]) Pᴰ (yoRecᴰ {P = P} Pᴰ eᴰ)

  UniversalElementᴰ : UniversalElement C P → Type _
  UniversalElementᴰ ue =
    Σ[ vᴰ ∈ _ ] Σ[ eᴰ ∈ Pᴰ.p[ ue .element ][ vᴰ ] ] isUniversalᴰ ue eᴰ

  Representableᴰ : (RepresentationPshIso P) → Type _
  Representableᴰ (x , yx≅P) =
    Σ[ xᴰ ∈ Cᴰ.ob[ x ] ] PshIsoᴰ yx≅P (Cᴰ [-][-, xᴰ ]) Pᴰ

  module UniversalElementᴰNotation {ue : UniversalElement C P} (ueᴰ : UniversalElementᴰ ue) where
    module ue = UniversalElementNotation ue
    vertexᴰ = ueᴰ .fst
    elementᴰ = ueᴰ .snd .fst
    asReprᴰ : Representableᴰ (ue .vertex , asPshIso ue)
    asReprᴰ = vertexᴰ , (yoRecᴰ {P = P} Pᴰ  elementᴰ) , (ueᴰ .snd .snd)

    introᴰ : ∀ {Γ Γᴰ}
        → {p : P.p[ Γ ]}
        → (pᴰ : Pᴰ.p[ p ][ Γᴰ ])
        → Cᴰ [ ue.intro p ][ Γᴰ , ueᴰ .fst ]
    introᴰ = ueᴰ .snd .snd _ _ .inv _

    opaque
      cong-introᴰ :
        ∀ {Γ Γᴰ}
        → {p p' : P.p[ Γ ]} {pᴰ : Pᴰ.p[ p ][ Γᴰ ]}{p'ᴰ : Pᴰ.p[ p' ][ Γᴰ ]}
        → pᴰ Pᴰ.∫≡ p'ᴰ
        → introᴰ pᴰ Cᴰ.∫≡ introᴰ p'ᴰ
      cong-introᴰ pᴰ≡p'ᴰ i =
        (ue.intro (pᴰ≡p'ᴰ i .fst))
        , (introᴰ {p = pᴰ≡p'ᴰ i .fst} (pᴰ≡p'ᴰ i .snd))

      βᴰ : ∀ {Γ Γᴰ}{p : P.p[ Γ ]}
        → (pᴰ : Pᴰ.p[ p ][ Γᴰ ])
        → (introᴰ pᴰ Pᴰ.⋆ᴰ ueᴰ .snd .fst) Pᴰ.≡[ ue.β ] pᴰ
      βᴰ {Γ}{Γᴰ}{p} pᴰ = Pᴰ.rectify $ ueᴰ .snd .snd Γ Γᴰ .rightInv p pᴰ

      ∫βᴰ : ∀ {Γ Γᴰ}{p : P.p[ Γ ]}
        → (pᴰ : Pᴰ.p[ p ][ Γᴰ ])
        → (introᴰ pᴰ Pᴰ.⋆ᴰ ueᴰ .snd .fst) Pᴰ.∫≡ pᴰ
      ∫βᴰ pᴰ = Pᴰ.≡in $ βᴰ pᴰ

      ηᴰ : ∀ {Γ Γᴰ}{f : C [ Γ , ue.vertex ]}
        → (fᴰ : Cᴰ [ f ][ Γᴰ , ueᴰ .fst ])
        → fᴰ Cᴰ.≡[ ue.η ] introᴰ (fᴰ Pᴰ.⋆ᴰ ueᴰ .snd .fst)
      ηᴰ {Γ}{Γᴰ}{f} fᴰ = symP $ Cᴰ.rectify $ ueᴰ .snd .snd Γ Γᴰ .leftInv f fᴰ
      ∫ηᴰ : ∀ {Γ Γᴰ}{f : C [ Γ , ue.vertex ]}
        → (fᴰ : Cᴰ [ f ][ Γᴰ , ueᴰ .fst ])
        → fᴰ Cᴰ.∫≡ introᴰ (fᴰ Pᴰ.⋆ᴰ ueᴰ .snd .fst)
      ∫ηᴰ fᴰ = Cᴰ.≡in $ ηᴰ fᴰ

    ∫ue : UniversalElement (∫C Cᴰ) Pᴰ.∫
    ∫ue .UniversalElement.vertex = ue.vertex , ueᴰ .fst
    ∫ue .UniversalElement.element = ue.element , ueᴰ .snd .fst
    ∫ue .UniversalElement.universal (Γ , Γᴰ) = isIsoToIsEquiv
      ( (λ (p , pᴰ) → ue.intro p , introᴰ pᴰ)
      , (λ (p , pᴰ) → ∫βᴰ pᴰ)
      , (λ (p , pᴰ) → sym $ ∫ηᴰ pᴰ)
      )
    open UniversalElementNotation ∫ue

  module RepresentableᴰNotation {x : C.ob} {yx≅P : PshIso (C [-, x ]) P}
    (reprᴰ : Representableᴰ (x , yx≅P)) where
    private
      α = yx≅P .trans
      ∫αᴰ = ∫PshHomᴰ {α = α} (reprᴰ .snd .fst)

    vertexᴰ : Cᴰ.ob[ x ]
    vertexᴰ = reprᴰ .fst

    _⋆elementᴰ : ∀ {Γ Γᴰ} {f : C [ Γ , x ]}
      → Cᴰ [ f ][ Γᴰ , vertexᴰ ]
      → Pᴰ.p[ α .N-ob Γ f ][ Γᴰ ]
    fᴰ ⋆elementᴰ = reprᴰ .snd .fst .N-ob (_ , _ , _) fᴰ

    elementᴰ : Pᴰ.p[ α .N-ob x C.id ][ vertexᴰ ]
    elementᴰ = Cᴰ.idᴰ ⋆elementᴰ

    introᴰ : ∀ {Γ Γᴰ} {p : P.p[ Γ ]}
      → Pᴰ.p[ p ][ Γᴰ ]
      → Cᴰ [ yx≅P .nIso Γ .fst p ][ Γᴰ , vertexᴰ ]
    introᴰ = reprᴰ .snd .snd _ _ .inv _

    opaque
      cong-introᴰ : ∀ {Γ Γᴰ} {p p' : P.p[ Γ ]}
        {pᴰ : Pᴰ.p[ p ][ Γᴰ ]} {p'ᴰ : Pᴰ.p[ p' ][ Γᴰ ]}
        → pᴰ Pᴰ.∫≡ p'ᴰ
        → introᴰ pᴰ Cᴰ.∫≡ introᴰ p'ᴰ
      cong-introᴰ pᴰ≡p'ᴰ i =
        yx≅P .nIso _ .fst (pᴰ≡p'ᴰ i .fst)
        , introᴰ {p = pᴰ≡p'ᴰ i .fst} (pᴰ≡p'ᴰ i .snd)

      ⟨_⟩⋆elementᴰ : ∀ {Γ Γᴰ} {f f' : C [ Γ , x ]}
        {fᴰ : Cᴰ [ f ][ Γᴰ , vertexᴰ ]} {f'ᴰ : Cᴰ [ f' ][ Γᴰ , vertexᴰ ]}
        → fᴰ Cᴰ.∫≡ f'ᴰ
        → (fᴰ ⋆elementᴰ) Pᴰ.∫≡ (f'ᴰ ⋆elementᴰ)
      ⟨ fᴰ≡f'ᴰ ⟩⋆elementᴰ i =
        α .N-ob _ (fᴰ≡f'ᴰ i .fst) , (fᴰ≡f'ᴰ i .snd) ⋆elementᴰ

      ⋆elementᴰ-natural : ∀ {Δ Γ Δᴰ Γᴰ} {γ : C [ Δ , Γ ]} {f : C [ Γ , x ]}
        (γᴰ : Cᴰ [ γ ][ Δᴰ , Γᴰ ]) (fᴰ : Cᴰ [ f ][ Γᴰ , vertexᴰ ])
        → ((γᴰ Cᴰ.⋆ᴰ fᴰ) ⋆elementᴰ) Pᴰ.∫≡ (γᴰ Pᴰ.⋆ᴰ (fᴰ ⋆elementᴰ))
      ⋆elementᴰ-natural γᴰ fᴰ =
        ⟨ Cᴰ.reind-filler _ ⟩⋆elementᴰ
        ∙ ∫αᴰ .N-hom _ _ (_ , γᴰ) (_ , fᴰ)

      ⋆elementᴰ≡⋆ᴰelementᴰ : ∀ {Γ Γᴰ} {f : C [ Γ , x ]}
        (fᴰ : Cᴰ [ f ][ Γᴰ , vertexᴰ ])
        → (fᴰ ⋆elementᴰ) Pᴰ.∫≡ (fᴰ Pᴰ.⋆ᴰ elementᴰ)
      ⋆elementᴰ≡⋆ᴰelementᴰ fᴰ =
        ⟨ sym $ Cᴰ.⋆IdR _ ⟩⋆elementᴰ ∙ ⋆elementᴰ-natural fᴰ Cᴰ.idᴰ

      ∫βᴰ : ∀ {Γ Γᴰ} {p : P.p[ Γ ]} (pᴰ : Pᴰ.p[ p ][ Γᴰ ])
        → (introᴰ pᴰ ⋆elementᴰ) Pᴰ.∫≡ pᴰ
      ∫βᴰ pᴰ = Pᴰ.≡in $ reprᴰ .snd .snd _ _ .rightInv _ pᴰ

      ∫βᴰ' : ∀ {Γ Γᴰ} {p : P.p[ Γ ]} (pᴰ : Pᴰ.p[ p ][ Γᴰ ])
        → (introᴰ pᴰ Pᴰ.⋆ᴰ elementᴰ) Pᴰ.∫≡ pᴰ
      ∫βᴰ' pᴰ = sym (⋆elementᴰ≡⋆ᴰelementᴰ _) ∙ ∫βᴰ pᴰ

      ∫ηᴰ : ∀ {Γ Γᴰ} {f : C [ Γ , x ]} (fᴰ : Cᴰ [ f ][ Γᴰ , vertexᴰ ])
        → fᴰ Cᴰ.∫≡ introᴰ (fᴰ ⋆elementᴰ)
      ∫ηᴰ fᴰ = Cᴰ.≡in $ symP $ reprᴰ .snd .snd _ _ .leftInv _ fᴰ

      ∫ηᴰ' : ∀ {Γ Γᴰ} {f : C [ Γ , x ]} (fᴰ : Cᴰ [ f ][ Γᴰ , vertexᴰ ])
        → fᴰ Cᴰ.∫≡ introᴰ (fᴰ Pᴰ.⋆ᴰ elementᴰ)
      ∫ηᴰ' fᴰ = ∫ηᴰ fᴰ ∙ cong-introᴰ (⋆elementᴰ≡⋆ᴰelementᴰ fᴰ)

  -- Could be more compositional but too lazy
  Representableᴰ→UniversalElementᴰOverUE :
    ⦃ rP : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} → ReindOver (λ p → Pᴰ.p[ p ][ Γᴰ ]) ⦄
    → (ue : UniversalElement C P)
    → Representableᴰ (ue .vertex , asPshIso ue)
    → UniversalElementᴰ ue
  Representableᴰ→UniversalElementᴰOverUE ⦃ rP ⦄ ue yᴰxᴰ≅Pᴰ =
    vertexᴰ , rP.reind⟨ P.⋆IdL _ ⟩ elementᴰ , univ
    where
    module rP {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} = ReindOver (rP {Γ} {Γᴰ})
    open RepresentableᴰNotation yᴰxᴰ≅Pᴰ
    univ : isUniversalᴰ ue (rP.reind⟨ P.⋆IdL _ ⟩ elementᴰ)
    univ Γ Γᴰ .inv = yᴰxᴰ≅Pᴰ .snd .snd Γ Γᴰ .inv
    univ Γ Γᴰ .rightInv p pᴰ = Pᴰ.rectify $ Pᴰ.≡out $
      Pᴰ.⟨⟩⋆⟨ sym $ rP.reind-filler _ _ ⟩ ∙ ∫βᴰ' pᴰ
    univ Γ Γᴰ .leftInv f fᴰ = Cᴰ.rectify $ Cᴰ.≡out $
      cong-introᴰ (Pᴰ.⟨⟩⋆⟨ sym $ rP.reind-filler _ _ ⟩) ∙ sym (∫ηᴰ' fᴰ)

  Representableⱽ→UniversalElementᴰ :
    ⦃ rP : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} → ReindOver (λ p → Pᴰ.p[ p ][ Γᴰ ]) ⦄
    → (ue : UniversalElement C P)
    → Representableⱽ Cᴰ (ue .vertex) (reindPshᴰNatTrans (yoRec P (ue .element)) Pᴰ)
    → UniversalElementᴰ ue
  Representableⱽ→UniversalElementᴰ ⦃ rP ⦄ ue reprⱽ =
    Representableᴰ→UniversalElementᴰOverUE ⦃ rP ⦄ ue
      (reprⱽ .fst , FiberwisePshIsoᴰ→PshIsoᴰ ⦃ rP ⦄ (reprⱽ .snd))

  UniversalElementᴰ→PshIsoᴰ :
    (ue : UniversalElement C P) (ueᴰ : UniversalElementᴰ ue)
    → PshIsoᴰ (asPshIso ue) (Cᴰ [-][-, ueᴰ .fst ]) Pᴰ
  UniversalElementᴰ→PshIsoᴰ ue ueᴰ = yoRecᴰ {P = P} Pᴰ (ueᴰ .snd .fst) , (ueᴰ .snd .snd)

  UniversalElementᴰ→FiberwisePshIsoᴰ :
    (ue : UniversalElement C P) (ueᴰ : UniversalElementᴰ ue)
    → FiberwisePshIsoᴰ (asPshIso ue .trans) (Cᴰ [-][-, ueᴰ .fst ]) Pᴰ
  UniversalElementᴰ→FiberwisePshIsoᴰ ue ueᴰ = PshIsoᴰ→FiberwisePshIsoᴰ (UniversalElementᴰ→PshIsoᴰ ue ueᴰ)
module _ {C : Category ℓC ℓC'}{D : Category ℓD ℓD'}
  {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}{Dᴰ : Categoryᴰ D ℓDᴰ ℓDᴰ'}
  {F : Functor C D} (Fᴰ : Functorᴰ F Cᴰ Dᴰ)
  where
  private
    module Cᴰ = Fibers Cᴰ
    module Dᴰ = Fibers Dᴰ
  Functorᴰ→PshHetᴰ : ∀ {x} (xᴰ : Cᴰ.ob[ x ])
    → PshHomⱽ (Cᴰ [-][-, xᴰ ]) (reindPsh (Fᴰ /FᴰYo x) (Dᴰ [-][-, Fᴰ .F-obᴰ xᴰ ]))
  Functorᴰ→PshHetᴰ xᴰ .N-ob (Γ , Γᴰ , f) fᴰ = Fᴰ .F-homᴰ fᴰ
  Functorᴰ→PshHetᴰ xᴰ .N-hom (Δ , Δᴰ , f) (Γ , Γᴰ , f') (γ , γᴰ , γf≡f') f'ᴰ = Dᴰ.rectify $ Dᴰ.≡out $
    cong (∫F Fᴰ .F-hom) (sym $ Cᴰ.reind-filler _)
    ∙ ∫F Fᴰ .F-seq _ _
    ∙ Dᴰ.reind-filler _

  FFFunctorᴰ→PshIsoᴰ : ∀ {x} (xᴰ : Cᴰ.ob[ x ])
    → FullyFaithfulᴰ Fᴰ → PshIsoⱽ (Cᴰ [-][-, xᴰ ]) (reindPsh (Fᴰ /FᴰYo x) (Dᴰ [-][-, Fᴰ .F-obᴰ xᴰ ]))
  FFFunctorᴰ→PshIsoᴰ xᴰ FFFᴰ = pshiso (Functorᴰ→PshHetᴰ xᴰ)
    (λ (Γ , Γᴰ , f) → (FFFᴰ f Γᴰ xᴰ .fst) , FFFᴰ f Γᴰ xᴰ .snd)

  --                Fᴰ / F-hom
  -- Cᴰ / C [-, x ] ---> Dᴰ / D [-, F x ]
  --    |                  |
  --    | Cᴰ / (_⋆ f)      | Dᴰ / (_⋆ F f)
  --    |                  |
  -- Cᴰ / C [-, y ] ---> Dᴰ / D [-, F y ]
  --                Fᴰ / F-hom
  reindexRepresentable-seq : ∀ {x y f}
    → NatIso ((Idᴰ /Fⱽ yoRec (D [-, F-ob F y ]) (F ⟪ f ⟫)) ∘F (Fᴰ /Fᴰ Functor→PshHet F x))
             ((Fᴰ /Fᴰ Functor→PshHet F y) ∘F (Idᴰ /Fⱽ yoRec (C [-, y ]) f))
  reindexRepresentable-seq = /NatIso
    -- TODO: eqToNatIso didn't type check even though it did interactively
    (record { trans = natTrans (λ _ → D .id) (λ _ → idTrans Id .N-hom _) ; nIso = λ _ → idNatIso Id .nIso _ })
    (record { transᴰ = record { N-obᴰ = λ _ → Dᴰ.idᴰ ; N-homᴰ = λ _ → Dᴰ.rectify $ Dᴰ.≡out $ Dᴰ.⋆IdR _ ∙ sym (Dᴰ.⋆IdL _) } ; nIsoᴰ = λ _ → idᴰCatIsoᴰ Dᴰ .snd })
    λ _ → D .⋆IdL _ ∙ F .F-seq _ _

module _ {C : Category ℓC ℓC'}{Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {x}
  {Pⱽ : Presheafⱽ x Cᴰ ℓPᴰ}{Qⱽ : Presheafⱽ x Cᴰ ℓQᴰ}
  where
  _◁PshIsoⱽ_ : Representableⱽ Cᴰ x Pⱽ → PshIsoⱽ Pⱽ Qⱽ → Representableⱽ Cᴰ x Qⱽ
  (xᴰ , α) ◁PshIsoⱽ β = (xᴰ , (α ⋆PshIso β))
  infix 8 _◁PshIsoⱽ_

module _ {C : Category ℓC ℓC'}{Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {P : Presheaf C ℓP}
  {Pᴰ : Presheafᴰ P Cᴰ ℓPᴰ}
  {ue : UniversalElement C P}
  {Qᴰ : Presheafᴰ P Cᴰ ℓQᴰ}
  where
  _◁UEᴰⱽ_ : UniversalElementᴰ Cᴰ P Pᴰ ue → PshIsoⱽ Pᴰ Qᴰ → UniversalElementᴰ Cᴰ P Qᴰ ue
  ueᴰ ◁UEᴰⱽ β = Representableⱽ→UniversalElementᴰ Cᴰ P Qᴰ ue
    ((ueᴰ .fst) , (UniversalElementᴰ→FiberwisePshIsoᴰ Cᴰ P Pᴰ ue ueᴰ ⋆PshIsoⱽ reindPshIso _ β))
  infix 8 _◁UEᴰⱽ_

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') (x : C .ob) where
  private
    module Cᴰ = Fibers Cᴰ
  _⟨_⟩[-][-,_] : Cᴰ.ob[ x ] → Presheafⱽ x Cᴰ ℓCᴰ'
  _⟨_⟩[-][-,_] xᴰ = Cᴰ [-][-, xᴰ ]
