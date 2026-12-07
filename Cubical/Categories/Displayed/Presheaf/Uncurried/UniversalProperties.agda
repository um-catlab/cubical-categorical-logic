{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.Dependent.More
open import Cubical.Foundations.More

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.TotalCategory using (∫C)
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Profunctor.General
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Constructions.BinProduct hiding (π₁; π₂)
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Presheaf.Constructions.Unit
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.More
open import Cubical.Categories.Presheaf.StrictHom hiding (π₁; π₂)
open import Cubical.Categories.Presheaf.Morphism.Alt

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Functor.More
open import Cubical.Categories.Displayed.Instances.Opposite
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable

private
  variable
    ℓ ℓ' ℓᴰ ℓᴰ' : Level
    ℓA ℓB ℓAᴰ ℓBᴰ : Level
    ℓC ℓC' ℓCᴰ ℓCᴰ' ℓCᴰᴰ ℓCᴰᴰ' : Level
    ℓD ℓD' ℓDᴰ ℓDᴰ' : Level
    ℓP ℓQ ℓR ℓPᴰ ℓPᴰ' ℓQᴰ ℓQᴰ' ℓRᴰ : Level

open isIso
open PshHom
open PshIso
open UniversalElementNotation

open UniversalElement
module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ

  Terminalⱽ : ∀ (x : C.ob) → Type _
  Terminalⱽ x = Representableⱽ Cᴰ x UnitPshᴰ

  Terminalsⱽ : Type _
  Terminalsⱽ = ∀ x → Terminalⱽ x

  TerminalᴰSpec : Presheafᴰ UnitPsh Cᴰ ℓ-zero
  TerminalᴰSpec = UnitPshᴰ

  Terminalᴰ : ∀ (term : Terminal' C) → Type _
  Terminalᴰ = UniversalElementᴰ Cᴰ UnitPsh UnitPshᴰ

  module TerminalᴰNotation {term : Terminal' C} (termᴰ : Terminalᴰ term) = UniversalElementᴰNotation Cᴰ _ _ termᴰ

  Terminalⱽ→ᴰ : ∀ (term : Terminal' C) → Terminalⱽ (term .vertex) → Terminalᴰ term
  Terminalⱽ→ᴰ term termⱽ =
    Representableⱽ→UniversalElementᴰ Cᴰ UnitPsh UnitPshᴰ substReindOver term
    (termⱽ .fst , termⱽ .snd ⋆PshIso (invPshIso $ reindPsh-Unit _))

  BinProductⱽSpec : ∀ {x} → (xᴰ yᴰ : Cᴰ.ob[ x ]) → Presheafⱽ x Cᴰ (ℓ-max ℓCᴰ' ℓCᴰ')
  BinProductⱽSpec {x} xᴰ yᴰ = (Cᴰ [-][-, xᴰ ]) ×ⱽPsh (Cᴰ [-][-, yᴰ ])

  BinProductⱽ : ∀ {x} → (xᴰ yᴰ : Cᴰ.ob[ x ]) → Type _
  BinProductⱽ {x} xᴰ yᴰ = Representableⱽ Cᴰ x ((Cᴰ [-][-, xᴰ ]) ×ⱽPsh (Cᴰ [-][-, yᴰ ]))

  BinProductsWithⱽ : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) → Type _
  BinProductsWithⱽ {x} xᴰ = ∀ Γᴰ → BinProductⱽ Γᴰ xᴰ

  BinProductsⱽ : Type _
  BinProductsⱽ = ∀ {x} xᴰ yᴰ → BinProductⱽ {x} xᴰ yᴰ

  module BinProductⱽNotation {x} {Aᴰ Bᴰ : Cᴰ.ob[ x ]}
    (bpⱽ : BinProductⱽ Aᴰ Bᴰ) where
    vert : Cᴰ.ob[ x ]
    vert = bpⱽ .fst

    private
      bp-ue = RepresentationPshIso→UniversalElement _
        (∫Representableⱽ Cᴰ _ _ bpⱽ)
      module ue = UniversalElementNotation bp-ue
      module spec = PresheafNotation
        (PresheafᴰNotation.∫ Cᴰ (C [-, x ]) (BinProductⱽSpec Aᴰ Bᴰ))

    π₁ : Cᴰ [ C.id ][ vert , Aᴰ ]
    π₁ = ue.element .snd .fst

    π₂ : Cᴰ [ C.id ][ vert , Bᴰ ]
    π₂ = ue.element .snd .snd

    infixr 4 _,ⱽ_
    _,ⱽ_ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ Γ , x ]}
      → Cᴰ [ f ][ Γᴰ , Aᴰ ] → Cᴰ [ f ][ Γᴰ , Bᴰ ]
      → Cᴰ [ f ][ Γᴰ , vert ]
    _,ⱽ_ {f = f} fᴰ gᴰ = ue.intro (f , fᴰ , gᴰ) .snd

    ×βⱽ₁ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ Γ , x ]}
      {fᴰ : Cᴰ [ f ][ Γᴰ , Aᴰ ]} {gᴰ : Cᴰ [ f ][ Γᴰ , Bᴰ ]}
      → ((fᴰ ,ⱽ gᴰ) Cᴰ.⋆ᴰ π₁) Cᴰ.≡[ C.⋆IdR f ] fᴰ
    ×βⱽ₁ = Cᴰ.rectify $ Cᴰ.≡out $
      Cᴰ.reind-filler _ ∙ (Cᴰ.≡in $ PathPΣ (PathPΣ ue.β .snd) .fst)

    ×βⱽ₂ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ Γ , x ]}
      {fᴰ : Cᴰ [ f ][ Γᴰ , Aᴰ ]} {gᴰ : Cᴰ [ f ][ Γᴰ , Bᴰ ]}
      → ((fᴰ ,ⱽ gᴰ) Cᴰ.⋆ᴰ π₂) Cᴰ.≡[ C.⋆IdR f ] gᴰ
    ×βⱽ₂ = Cᴰ.rectify $ Cᴰ.≡out $
      Cᴰ.reind-filler _ ∙ (Cᴰ.≡in $ PathPΣ (PathPΣ ue.β .snd) .snd)

    ×ηⱽ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ Γ , x ]}
      {hᴰ : Cᴰ [ f ][ Γᴰ , vert ]}
      → hᴰ Cᴰ.≡[ cong fst ue.η ]
          (ue.intro ((f , hᴰ) spec.⋆ ue.element) .snd)
    ×ηⱽ = PathPΣ ue.η .snd

  BinProductᴰ'Spec : ∀ {A B} → (A×B : BinProduct C (A , B)) (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ])
    → Presheafⱽ (A×B .vertex) Cᴰ _
  BinProductᴰ'Spec {A}{B} A×B Aᴰ Bᴰ =
    reindPshᴰNatTrans (yoRec (C [-, A ]) (A×B .element .fst)) (Cᴰ [-][-, Aᴰ ]) ×ⱽPsh
    reindPshᴰNatTrans (yoRec (C [-, B ]) (A×B .element .snd)) (Cᴰ [-][-, Bᴰ ])

  BinProductᴰ' : ∀ {A B} → (A×B : BinProduct C (A , B)) (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ]) → Type _
  BinProductᴰ' {A}{B} A×B Aᴰ Bᴰ = Representableⱽ Cᴰ (A×B .vertex) (BinProductᴰ'Spec A×B Aᴰ Bᴰ)

  BinProductᴰSpec : ∀ {A B} → (A×B : BinProduct C (A , B)) (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ])
    → Presheafᴰ ((C [-, A ]) ×Psh (C [-, B ])) Cᴰ (ℓ-max ℓCᴰ' ℓCᴰ')
  BinProductᴰSpec {A}{B} A×B Aᴰ Bᴰ = (Cᴰ [-][-, Aᴰ ]) ×ᴰPshStrict (Cᴰ [-][-, Bᴰ ])

  BinProductᴰ : ∀ {A B} → (A×B : BinProduct C (A , B)) (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ]) → Type _
  BinProductᴰ {A}{B} A×B Aᴰ Bᴰ = UniversalElementᴰ Cᴰ _ (BinProductᴰSpec A×B Aᴰ Bᴰ) A×B

  BinProductsWithᴰ : ∀ {A} (-×A : BinProductsWith C A) (Aᴰ : Cᴰ.ob[ A ]) → Type _
  BinProductsWithᴰ -×A Aᴰ = ∀ {B} (Bᴰ : Cᴰ.ob[ B ]) → BinProductᴰ (-×A B) Bᴰ Aᴰ

  BinProductsᴰ : (bp : BinProducts C) → Type _
  BinProductsᴰ bp = ∀ {A B} (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ]) → BinProductᴰ (bp (A , B)) Aᴰ Bᴰ

  BinProductᴰ'Spec≅BinProductᴰSpec :
    ∀ {A B} (bp : BinProduct C (A , B)) (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ])
    → FiberwisePshIsoᴰ (asPshIso bp .trans)
        (BinProductᴰ'Spec bp Aᴰ Bᴰ)
        (BinProductᴰSpec bp Aᴰ Bᴰ)
  BinProductᴰ'Spec≅BinProductᴰSpec {A} {B} bp Aᴰ Bᴰ =
    Isos→PshIso (λ _ → idIso) λ _ _ _ (aᴰ , bᴰ) →
      ΣPathP ( Cᴰ.rectifyOut (Cᴰ.reind-filler⁻ _ ∙ Cᴰ.reind-filler _)
             , Cᴰ.rectifyOut (Cᴰ.reind-filler⁻ _ ∙ Cᴰ.reind-filler _))

  BinProductⱽ→ᴰ : ∀ {A B} (bp : BinProduct C (A , B)) (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ])
    → BinProductᴰ' bp Aᴰ Bᴰ
    → BinProductᴰ bp Aᴰ Bᴰ
  BinProductⱽ→ᴰ bp Aᴰ Bᴰ (Aᴰ×ᴰBᴰ , repr) =
    Representableⱽ→UniversalElementᴰ Cᴰ ((C [-, _ ]) ×Psh (C [-, _ ]))
      ((Cᴰ [-][-, Aᴰ ]) ×ᴰPshStrict (Cᴰ [-][-, Bᴰ ])) substReindOver bp
      (Aᴰ×ᴰBᴰ , repr ⋆PshIsoⱽ BinProductᴰ'Spec≅BinProductᴰSpec bp Aᴰ Bᴰ)

  Terminalⱽ→ᴰChosenReind : ∀ (term : Terminal' C) → Terminalⱽ (term .vertex)
    → Terminalᴰ term
  Terminalⱽ→ᴰChosenReind term termⱽ =
    Representableⱽ→UniversalElementᴰ Cᴰ UnitPsh UnitPshᴰ
      (record { reind⟨_⟩ = λ _ x → x
              ; reind-filler = λ e _ → ΣPathP (e , refl) })
      term
      (termⱽ .fst , termⱽ .snd ⋆PshIso (invPshIso $ reindPsh-Unit _))

  BinProductⱽ+π*→ᴰ : ∀ {A B} (bp : BinProduct C (A , B)) (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ])
    → (π₁*Aᴰ : CartesianLift Cᴰ (BinProductNotation.π₁ bp) Aᴰ)
    → (π₂*Bᴰ : CartesianLift Cᴰ (BinProductNotation.π₂ bp) Bᴰ)
    → BinProductⱽ (π₁*Aᴰ .fst) (π₂*Bᴰ .fst)
    → BinProductᴰ bp Aᴰ Bᴰ
  BinProductⱽ+π*→ᴰ bp Aᴰ Bᴰ π₁*Aᴰ π₂*Bᴰ bpᴰ = BinProductⱽ→ᴰ _ Aᴰ Bᴰ
    (bpᴰ ◁PshIsoⱽ ×PshIso (π₁*Aᴰ .snd) (π₂*Bᴰ .snd))

  module BinProductᴰNotation {A B Aᴰ Bᴰ} (A×B : BinProduct C (A , B)) (Aᴰ×ᴰBᴰ : BinProductᴰ A×B Aᴰ Bᴰ) where
    private
      module A×B = UniversalElementNotation A×B
    open UniversalElementᴰNotation Cᴰ _ _ Aᴰ×ᴰBᴰ public

    πᴰ₁ : Cᴰ [ ue.element .fst ][ Aᴰ×ᴰBᴰ .fst , Aᴰ ]
    πᴰ₁ = Aᴰ×ᴰBᴰ .snd .fst .fst

    πᴰ₂ : Cᴰ [ ue.element .snd ][ Aᴰ×ᴰBᴰ .fst , Bᴰ ]
    πᴰ₂ = Aᴰ×ᴰBᴰ .snd .fst .snd

    ×βᴰ₁ : ∀ {Γ Γᴰ}
      {f : C [ Γ , A ]}
      {g : C [ Γ , B ]}
      (fᴰ : Cᴰ [ f ][ Γᴰ , Aᴰ ])
      (gᴰ : Cᴰ [ g ][ Γᴰ , Bᴰ ])
      → (introᴰ (fᴰ , gᴰ) Cᴰ.⋆ᴰ πᴰ₁) Cᴰ.≡[ PathPΣ (A×B.β {p = (f , g)}) .fst ] fᴰ
    ×βᴰ₁ {Γ}{Γᴰ}{f}{g} fᴰ gᴰ = Cᴰ.rectify $ Cᴰ.≡out $
      Cᴰ.reind-filler _ ∙ (Cᴰ.≡in $ PathPΣ (βᴰ {p = (f , g)} (fᴰ , gᴰ)) .fst)

    ×βᴰ₂ : ∀ {Γ Γᴰ}
      {f : C [ Γ , A ]}
      {g : C [ Γ , B ]}
      (fᴰ : Cᴰ [ f ][ Γᴰ , Aᴰ ])
      (gᴰ : Cᴰ [ g ][ Γᴰ , Bᴰ ])
      → (introᴰ (fᴰ , gᴰ) Cᴰ.⋆ᴰ πᴰ₂) Cᴰ.≡[ PathPΣ (A×B.β {p = (f , g)}) .snd ] gᴰ
    ×βᴰ₂ {Γ}{Γᴰ}{f}{g} fᴰ gᴰ = Cᴰ.rectify $ Cᴰ.≡out $
      Cᴰ.reind-filler _ ∙ (Cᴰ.≡in $ PathPΣ (βᴰ {p = (f , g)} (fᴰ , gᴰ)) .snd)

    ×ηᴰ : ∀ {Γ Γᴰ}
      → {f : C [ Γ , A×B .vertex ]}
      → (fᴰ : Cᴰ [ f ][ Γᴰ , Aᴰ×ᴰBᴰ .fst ])
      → fᴰ Cᴰ.≡[ A×B.η {f = f} ] introᴰ ((fᴰ Cᴰ.⋆ᴰ πᴰ₁) , (fᴰ Cᴰ.⋆ᴰ πᴰ₂))
    ×ηᴰ {Γ} {Γᴰ} {f} fᴰ = Cᴰ.rectify $ Cᴰ.≡out $
      Cᴰ.≡in (ηᴰ {f = f} fᴰ)
      ∙ cong (∫PshIsoᴰ (asReprᴰ .snd) .nIso _ .fst)
          (ΣPathPᴰ
              (sym $ Cᴰ.reind-filler _)
              (sym $ Cᴰ.reind-filler _))

  module BinProductsᴰNotation (bp : BinProducts C) (bpᴰ : BinProductsᴰ bp) where
    _×ᴰ_ : ∀ {A B} (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ]) → Cᴰ.ob[ bp (A , B) .vertex ]
    Aᴰ ×ᴰ Bᴰ = bpᴰ Aᴰ Bᴰ .fst

    private
      module BPNotation {A : C.ob}{B : C.ob} {Aᴰ : Cᴰ.ob[ A ]}{Bᴰ : Cᴰ.ob[ B ]}
        = BinProductᴰNotation (bp (A , B)) (bpᴰ Aᴰ Bᴰ)
    open BPNotation public

module _ {C : Category ℓC ℓC'} (Cᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module Cᴰ = ChosenReindNotation Cᴰ

  BinProductⱽ→ᴰChosenReind : ∀ {A B} (bp : BinProduct C (A , B))
    (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ])
    → BinProductᴰ' Cᴰ.Cᴰ bp Aᴰ Bᴰ
    → BinProductᴰ Cᴰ.Cᴰ bp Aᴰ Bᴰ
  BinProductⱽ→ᴰChosenReind bp Aᴰ Bᴰ (Aᴰ×ᴰBᴰ , repr) =
    Representableⱽ→UniversalElementᴰ Cᴰ.Cᴰ ((C [-, _ ]) ×Psh (C [-, _ ]))
      ((Cᴰ.Cᴰ [-][-, Aᴰ ]) ×ᴰPshStrict (Cᴰ.Cᴰ [-][-, Bᴰ ]))
      (record
        { reind⟨_⟩ = λ e ab →
            Cᴰ.reind⟨ cong fst e ⟩ (ab .fst)
            , Cᴰ.reind⟨ cong snd e ⟩ (ab .snd)
        ; reind-filler = λ e ab → ΣPathP (e , λ i →
            Cᴰ.reind-filler (cong fst e) (ab .fst) i
            , Cᴰ.reind-filler (cong snd e) (ab .snd) i) })
      bp
      (Aᴰ×ᴰBᴰ , repr ⋆PshIsoⱽ BinProductᴰ'Spec≅BinProductᴰSpec Cᴰ.Cᴰ bp Aᴰ Bᴰ)

  BinProductⱽ+π*→ᴰChosenReind : ∀ {A B} (bp : BinProduct C (A , B))
    (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ])
    → (π₁*Aᴰ : CartesianLift Cᴰ.Cᴰ (BinProductNotation.π₁ bp) Aᴰ)
    → (π₂*Bᴰ : CartesianLift Cᴰ.Cᴰ (BinProductNotation.π₂ bp) Bᴰ)
    → BinProductⱽ Cᴰ.Cᴰ (π₁*Aᴰ .fst) (π₂*Bᴰ .fst)
    → BinProductᴰ Cᴰ.Cᴰ bp Aᴰ Bᴰ
  BinProductⱽ+π*→ᴰChosenReind bp Aᴰ Bᴰ π₁*Aᴰ π₂*Bᴰ bpᴰ =
    BinProductⱽ→ᴰChosenReind _ Aᴰ Bᴰ
      (bpᴰ ◁PshIsoⱽ ×PshIso (π₁*Aᴰ .snd) (π₂*Bᴰ .snd))

module _ {C : Category ℓC ℓC'}
  {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  (Cᴰᴰ : Categoryᴰ (∫C Cᴰ) ℓCᴰᴰ ℓCᴰᴰ') where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    module Cᴰᴰ = Fibers Cᴰᴰ
    module ∫Cᴰ = Category (∫C Cᴰ)

  Terminalⱽᴰ : ∀ {x} → (termⱽ : Terminalⱽ Cᴰ x)
    → Type _
  Terminalⱽᴰ {x} termⱽ =
    Representableᴰ Cᴰᴰ _ UnitPshᴰ (∫Representableⱽ Cᴰ x UnitPshᴰ termⱽ)

  Terminalⱽ→ⱽᴰ : ∀ {x} (termⱽ : Terminalⱽ Cᴰ x)
    → Terminalⱽ Cᴰᴰ (x , termⱽ .fst)
    → Terminalⱽᴰ termⱽ
  Terminalⱽ→ⱽᴰ termⱽ termⱽⱽ .fst = termⱽⱽ .fst
  Terminalⱽ→ⱽᴰ termⱽ termⱽⱽ .snd =
    FiberwisePshIsoᴰ→PshIsoᴰ substReindOver
      (termⱽⱽ .snd ⋆PshIso
        invPshIso (reindPsh-Unit (Idᴰ /Fⱽ
          (∫Representableⱽ Cᴰ _ UnitPshᴰ termⱽ .snd .trans))))

  module TerminalⱽᴰNotation {x} (termⱽ : Terminalⱽ Cᴰ x)
    (termⱽᴰ : Terminalⱽᴰ termⱽ) where
    private
      module R = RepresentableᴰNotation Cᴰᴰ _ UnitPshᴰ termⱽᴰ

      !ⱽ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} (f : C [ Γ , x ])
        → Cᴰ [ f ][ Γᴰ , termⱽ .fst ]
      !ⱽ f = termⱽ .snd .nIso (_ , _ , f) .fst tt

    open R public using (vertexᴰ)

    !ⱽᴰ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {Γᴰᴰ : Cᴰᴰ.ob[ Γ , Γᴰ ]}
      {f : C [ Γ , x ]}
      → Cᴰᴰ [ f , !ⱽ f ][ Γᴰᴰ , vertexᴰ ]
    !ⱽᴰ = R.introᴰ tt

    opaque
      !ηⱽᴰ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {Γᴰᴰ : Cᴰᴰ.ob[ Γ , Γᴰ ]}
        {f : C [ Γ , x ]} {fᴰ : Cᴰ [ f ][ Γᴰ , termⱽ .fst ]}
        (fᴰᴰ : Cᴰᴰ [ f , fᴰ ][ Γᴰᴰ , vertexᴰ ])
        → fᴰᴰ Cᴰᴰ.∫≡ !ⱽᴰ {f = f}
      !ηⱽᴰ fᴰᴰ = R.∫ηᴰ fᴰᴰ

      !ηⱽᴰ-on : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {Γᴰᴰ : Cᴰᴰ.ob[ Γ , Γᴰ ]}
        {f : C [ Γ , x ]} {fᴰ : Cᴰ [ f ][ Γᴰ , termⱽ .fst ]}
        (η : Path ∫Cᴰ.Hom[ (Γ , Γᴰ) , (x , termⱽ .fst) ]
          (f , fᴰ) (f , !ⱽ f))
        (fᴰᴰ : Cᴰᴰ [ f , fᴰ ][ Γᴰᴰ , vertexᴰ ])
        → PathP (λ i → Cᴰᴰ [ η i ][ Γᴰᴰ , vertexᴰ ]) fᴰᴰ (!ⱽᴰ {f = f})
      !ηⱽᴰ-on η fᴰᴰ = Cᴰᴰ.rectify {e' = η} $ Cᴰᴰ.≡out $ !ηⱽᴰ fᴰᴰ

  BinProductⱽᴰSpec : ∀ {x} {Aᴰ Bᴰ : Cᴰ.ob[ x ]}
    (bpⱽ : BinProductⱽ Cᴰ Aᴰ Bᴰ)
    (Aᴰᴰ : Cᴰᴰ.ob[ x , Aᴰ ]) (Bᴰᴰ : Cᴰᴰ.ob[ x , Bᴰ ])
    → Presheafᴰᴰ (BinProductⱽSpec Cᴰ Aᴰ Bᴰ) Cᴰᴰ _
  BinProductⱽᴰSpec bpⱽ Aᴰᴰ Bᴰᴰ =
    reindPshᴰNatTrans (∫Repr-iso Cᴰ .trans) (Cᴰᴰ [-][-, Aᴰᴰ ])
    ×ⱽᴰPsh
    reindPshᴰNatTrans (∫Repr-iso Cᴰ .trans) (Cᴰᴰ [-][-, Bᴰᴰ ])

  BinProductⱽᴰ : ∀ {x} {Aᴰ Bᴰ : Cᴰ.ob[ x ]}
    (bpⱽ : BinProductⱽ Cᴰ Aᴰ Bᴰ)
    (Aᴰᴰ : Cᴰᴰ.ob[ x , Aᴰ ]) (Bᴰᴰ : Cᴰᴰ.ob[ x , Bᴰ ]) → Type _
  BinProductⱽᴰ bpⱽ Aᴰᴰ Bᴰᴰ =
    Representableᴰ Cᴰᴰ _ (BinProductⱽᴰSpec bpⱽ Aᴰᴰ Bᴰᴰ)
      (∫Representableⱽ Cᴰ _ _ bpⱽ)

  BinProductⱽᴰ'Spec : ∀ {x} {Aᴰ Bᴰ : Cᴰ.ob[ x ]}
    (bpⱽ : BinProductⱽ Cᴰ Aᴰ Bᴰ)
    (Aᴰᴰ : Cᴰᴰ.ob[ x , Aᴰ ]) (Bᴰᴰ : Cᴰᴰ.ob[ x , Bᴰ ])
    → Presheafⱽ (x , BinProductⱽNotation.vert Cᴰ bpⱽ) Cᴰᴰ _
  BinProductⱽᴰ'Spec bpⱽ Aᴰᴰ Bᴰᴰ =
    CartesianLiftPshSpec ((∫C Cᴰ) [-, _ , _ ]) Cᴰᴰ
      (Cᴰᴰ [-][-, Aᴰᴰ ]) (C.id , BinProductⱽNotation.π₁ Cᴰ bpⱽ)
    ×ⱽPsh
    CartesianLiftPshSpec ((∫C Cᴰ) [-, _ , _ ]) Cᴰᴰ
      (Cᴰᴰ [-][-, Bᴰᴰ ]) (C.id , BinProductⱽNotation.π₂ Cᴰ bpⱽ)

  BinProductⱽ-π₁-natural : ∀ {x} {Aᴰ Bᴰ : Cᴰ.ob[ x ]}
    (bpⱽ : BinProductⱽ Cᴰ Aᴰ Bᴰ) → ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ Γ , x ]}
      (hᴰ : Cᴰ [ f ][ Γᴰ , (BinProductⱽNotation.vert Cᴰ bpⱽ) ])
      → Path (Σ[ g ∈ C [ Γ , x ] ] Cᴰ [ g ][ Γᴰ , Aᴰ ])
          (f C.⋆ C.id , hᴰ Cᴰ.⋆ᴰ (BinProductⱽNotation.π₁ Cᴰ bpⱽ))
          (f , bpⱽ .snd .trans .N-ob (Γ , Γᴰ , f) hᴰ .fst)
  BinProductⱽ-π₁-natural {x} {Aᴰ} {Bᴰ} bpⱽ hᴰ =
      Cᴰ.reind-filler _
      ∙ cong (λ (g , ab) → g , ab .fst)
          (sym (RepresentableⱽNotation.⋆elementⱽ≡⋆ᴰelementⱽ
            Cᴰ x (BinProductⱽSpec Cᴰ Aᴰ Bᴰ) bpⱽ hᴰ))
  BinProductⱽ-π₂-natural : ∀ {x} {Aᴰ Bᴰ : Cᴰ.ob[ x ]}
    (bpⱽ : BinProductⱽ Cᴰ Aᴰ Bᴰ) → ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ Γ , x ]}
      (hᴰ : Cᴰ [ f ][ Γᴰ , (BinProductⱽNotation.vert Cᴰ bpⱽ) ])
      → Path (Σ[ g ∈ C [ Γ , x ] ] Cᴰ [ g ][ Γᴰ , Bᴰ ])
          (f C.⋆ C.id , hᴰ Cᴰ.⋆ᴰ (BinProductⱽNotation.π₂ Cᴰ bpⱽ))
          (f , bpⱽ .snd .trans .N-ob (Γ , Γᴰ , f) hᴰ .snd)
  BinProductⱽ-π₂-natural {x} {Aᴰ} {Bᴰ} bpⱽ hᴰ =
      Cᴰ.reind-filler _
      ∙ cong (λ (g , ab) → g , ab .snd)
          (sym (RepresentableⱽNotation.⋆elementⱽ≡⋆ᴰelementⱽ
            Cᴰ x (BinProductⱽSpec Cᴰ Aᴰ Bᴰ) bpⱽ hᴰ))
  BinProductⱽᴰ'Spec≅BinProductⱽᴰSpec : ∀ {x}
    {Aᴰ Bᴰ : Cᴰ.ob[ x ]} (bpⱽ : BinProductⱽ Cᴰ Aᴰ Bᴰ)
    (Aᴰᴰ : Cᴰᴰ.ob[ x , Aᴰ ]) (Bᴰᴰ : Cᴰᴰ.ob[ x , Bᴰ ])
    → PshIsoⱽ (BinProductⱽᴰ'Spec bpⱽ Aᴰᴰ Bᴰᴰ)
        (reindPshᴰNatTrans
          (∫Representableⱽ Cᴰ _ _ bpⱽ .snd .trans)
          (BinProductⱽᴰSpec bpⱽ Aᴰᴰ Bᴰᴰ))
  BinProductⱽᴰ'Spec≅BinProductⱽᴰSpec {x = x} {Aᴰ = Aᴰ} {Bᴰ = Bᴰ}
    bpⱽ Aᴰᴰ Bᴰᴰ =
    ×PshIso
      (reindPshᴰNatTrans-factorStrict _ _ _ _ _
        (makePshHomPath $ funExt λ (Γ , Γᴰ) →
          funExt λ (f , hᴰ) → BinProductⱽ-π₁-natural bpⱽ hᴰ))
      (reindPshᴰNatTrans-factorStrict _ _ _ _ _
        (makePshHomPath $ funExt λ (Γ , Γᴰ) →
          funExt λ (f , hᴰ) → BinProductⱽ-π₂-natural bpⱽ hᴰ))
    ⋆PshIso invPshIso (reindPsh× _ _ _)

  BinProductⱽ+π*→ⱽᴰ : ∀ {x} {Aᴰ Bᴰ : Cᴰ.ob[ x ]}
    (bpⱽ : BinProductⱽ Cᴰ Aᴰ Bᴰ)
    (Aᴰᴰ : Cᴰᴰ.ob[ x , Aᴰ ]) (Bᴰᴰ : Cᴰᴰ.ob[ x , Bᴰ ])
    → (π₁*Aᴰᴰ : CartesianLift Cᴰᴰ
        (C.id , BinProductⱽNotation.π₁ Cᴰ bpⱽ) Aᴰᴰ)
    → (π₂*Bᴰᴰ : CartesianLift Cᴰᴰ
        (C.id , BinProductⱽNotation.π₂ Cᴰ bpⱽ) Bᴰᴰ)
    → BinProductⱽ Cᴰᴰ (π₁*Aᴰᴰ .fst) (π₂*Bᴰᴰ .fst)
    → BinProductⱽᴰ bpⱽ Aᴰᴰ Bᴰᴰ
  BinProductⱽ+π*→ⱽᴰ bpⱽ Aᴰᴰ Bᴰᴰ π₁*Aᴰᴰ π₂*Bᴰᴰ bpⱽⱽ .fst =
    bpⱽⱽ .fst
  BinProductⱽ+π*→ⱽᴰ bpⱽ Aᴰᴰ Bᴰᴰ π₁*Aᴰᴰ π₂*Bᴰᴰ bpⱽⱽ .snd =
    FiberwisePshIsoᴰ→PshIsoᴰ substReindOver
      (bpⱽⱽ .snd ⋆PshIso
        ×PshIso (π₁*Aᴰᴰ .snd) (π₂*Bᴰᴰ .snd)
      ⋆PshIso BinProductⱽᴰ'Spec≅BinProductⱽᴰSpec bpⱽ Aᴰᴰ Bᴰᴰ)

  module BinProductⱽᴰNotation {x} {Aᴰ Bᴰ : Cᴰ.ob[ x ]}
    (bpⱽ : BinProductⱽ Cᴰ Aᴰ Bᴰ)
    {Aᴰᴰ : Cᴰᴰ.ob[ x , Aᴰ ]} {Bᴰᴰ : Cᴰᴰ.ob[ x , Bᴰ ]}
    (bpⱽᴰ : BinProductⱽᴰ bpⱽ Aᴰᴰ Bᴰᴰ) where
    private
      module bpⱽ = BinProductⱽNotation Cᴰ bpⱽ
      module R = RepresentableᴰNotation Cᴰᴰ _
        (BinProductⱽᴰSpec bpⱽ Aᴰᴰ Bᴰᴰ) bpⱽᴰ
      module Spec = PresheafNotation
        (PresheafᴰNotation.∫ Cᴰ (C [-, x ]) (BinProductⱽSpec Cᴰ Aᴰ Bᴰ))
      module Specᴰ = PresheafᴰNotation Cᴰᴰ _
        (BinProductⱽᴰSpec bpⱽ Aᴰᴰ Bᴰᴰ)

      Aᴰᴰ-spec = reindPshᴰNatTrans (∫Repr-iso Cᴰ .trans) (Cᴰᴰ [-][-, Aᴰᴰ ])
      Bᴰᴰ-spec = reindPshᴰNatTrans (∫Repr-iso Cᴰ .trans) (Cᴰᴰ [-][-, Bᴰᴰ ])

      ∫π₁ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {Γᴰᴰ : Cᴰᴰ.ob[ Γ , Γᴰ ]}
        → Σ[ s ∈ Spec.p[ Γ , Γᴰ ] ] Specᴰ.p[ s ][ Γᴰᴰ ]
        → Cᴰᴰ.Hom[ ((Γ , Γᴰ) , Γᴰᴰ) , ((x , Aᴰ) , Aᴰᴰ) ]
      ∫π₁ ((f , fᴰ , gᴰ) , fᴰᴰ , gᴰᴰ) = (f , fᴰ) , fᴰᴰ

      ∫π₂ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {Γᴰᴰ : Cᴰᴰ.ob[ Γ , Γᴰ ]}
        → Σ[ s ∈ Spec.p[ Γ , Γᴰ ] ] Specᴰ.p[ s ][ Γᴰᴰ ]
        → Cᴰᴰ.Hom[ ((Γ , Γᴰ) , Γᴰᴰ) , ((x , Bᴰ) , Bᴰᴰ) ]
      ∫π₂ ((f , fᴰ , gᴰ) , fᴰᴰ , gᴰᴰ) = (f , gᴰ) , gᴰᴰ

    open R public using (vertexᴰ)

    πᴰ₁ : Cᴰᴰ [ C.id , bpⱽ.π₁ ][ vertexᴰ , Aᴰᴰ ]
    πᴰ₁ = R.elementᴰ .fst

    πᴰ₂ : Cᴰᴰ [ C.id , bpⱽ.π₂ ][ vertexᴰ , Bᴰᴰ ]
    πᴰ₂ = R.elementᴰ .snd

    infixr 4 _,ⱽᴰ_
    _,ⱽᴰ_ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {Γᴰᴰ : Cᴰᴰ.ob[ Γ , Γᴰ ]}
      {f : C [ Γ , x ]}
      {fᴰ : Cᴰ [ f ][ Γᴰ , Aᴰ ]} {gᴰ : Cᴰ [ f ][ Γᴰ , Bᴰ ]}
      → Cᴰᴰ [ f , fᴰ ][ Γᴰᴰ , Aᴰᴰ ] → Cᴰᴰ [ f , gᴰ ][ Γᴰᴰ , Bᴰᴰ ]
      → Cᴰᴰ [ f , (fᴰ bpⱽ.,ⱽ gᴰ) ][ Γᴰᴰ , vertexᴰ ]
    fᴰᴰ ,ⱽᴰ gᴰᴰ = R.introᴰ (fᴰᴰ , gᴰᴰ)

    opaque
      ×βⱽᴰ₁ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {Γᴰᴰ : Cᴰᴰ.ob[ Γ , Γᴰ ]}
        {f : C [ Γ , x ]}
        {fᴰ : Cᴰ [ f ][ Γᴰ , Aᴰ ]} {gᴰ : Cᴰ [ f ][ Γᴰ , Bᴰ ]}
        (fᴰᴰ : Cᴰᴰ [ f , fᴰ ][ Γᴰᴰ , Aᴰᴰ ]) (gᴰᴰ : Cᴰᴰ [ f , gᴰ ][ Γᴰᴰ , Bᴰᴰ ])
        → ((fᴰᴰ ,ⱽᴰ gᴰᴰ) Cᴰᴰ.⋆ᴰ πᴰ₁) Cᴰᴰ.∫≡ fᴰᴰ
      ×βⱽᴰ₁ fᴰᴰ gᴰᴰ =
        Cᴰᴰ.reind-filler _ ∙ cong ∫π₁ (R.∫βᴰ' (fᴰᴰ , gᴰᴰ))

      ×βⱽᴰ₂ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {Γᴰᴰ : Cᴰᴰ.ob[ Γ , Γᴰ ]}
        {f : C [ Γ , x ]}
        {fᴰ : Cᴰ [ f ][ Γᴰ , Aᴰ ]} {gᴰ : Cᴰ [ f ][ Γᴰ , Bᴰ ]}
        (fᴰᴰ : Cᴰᴰ [ f , fᴰ ][ Γᴰᴰ , Aᴰᴰ ]) (gᴰᴰ : Cᴰᴰ [ f , gᴰ ][ Γᴰᴰ , Bᴰᴰ ])
        → ((fᴰᴰ ,ⱽᴰ gᴰᴰ) Cᴰᴰ.⋆ᴰ πᴰ₂) Cᴰᴰ.∫≡ gᴰᴰ
      ×βⱽᴰ₂ fᴰᴰ gᴰᴰ =
        Cᴰᴰ.reind-filler _ ∙ cong ∫π₂ (R.∫βᴰ' (fᴰᴰ , gᴰᴰ))

      ×ηⱽᴰ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {Γᴰᴰ : Cᴰᴰ.ob[ Γ , Γᴰ ]}
        {f : C [ Γ , x ]} {hᴰ : Cᴰ [ f ][ Γᴰ , bpⱽ.vert ]}
        (hᴰᴰ : Cᴰᴰ [ f , hᴰ ][ Γᴰᴰ , vertexᴰ ])
        → hᴰᴰ Cᴰᴰ.∫≡ ((hᴰᴰ Cᴰᴰ.⋆ᴰ πᴰ₁) ,ⱽᴰ (hᴰᴰ Cᴰᴰ.⋆ᴰ πᴰ₂))
      ×ηⱽᴰ hᴰᴰ =
        R.∫ηᴰ hᴰᴰ
        ∙ R.cong-introᴰ
            (R.⋆elementᴰ≡⋆ᴰelementᴰ hᴰᴰ
            ∙ ×ⱽᴰPsh-∫≡ Aᴰᴰ-spec Bᴰᴰ-spec
                (Cᴰᴰ.reind-filler⁻ _) (Cᴰᴰ.reind-filler⁻ _))

      ×βⱽᴰ₁-on : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {Γᴰᴰ : Cᴰᴰ.ob[ Γ , Γᴰ ]}
        {f : C [ Γ , x ]}
        {fᴰ : Cᴰ [ f ][ Γᴰ , Aᴰ ]} {gᴰ : Cᴰ [ f ][ Γᴰ , Bᴰ ]}
        {π' : ∫Cᴰ.Hom[ (x , bpⱽ.vert) , (x , Aᴰ) ]}
        (π≡π' : Path ∫Cᴰ.Hom[ (x , bpⱽ.vert) , (x , Aᴰ) ]
          (C.id , bpⱽ.π₁) π')
        (β' : Path ∫Cᴰ.Hom[ (Γ , Γᴰ) , (x , Aᴰ) ]
          ((f , fᴰ bpⱽ.,ⱽ gᴰ) ∫Cᴰ.⋆ π') (f , fᴰ))
        (fᴰᴰ : Cᴰᴰ [ f , fᴰ ][ Γᴰᴰ , Aᴰᴰ ])
        (gᴰᴰ : Cᴰᴰ [ f , gᴰ ][ Γᴰᴰ , Bᴰᴰ ])
        → PathP (λ i → Cᴰᴰ [ β' i ][ Γᴰᴰ , Aᴰᴰ ])
            ((fᴰᴰ ,ⱽᴰ gᴰᴰ) Cᴰᴰ.⋆ᴰ Cᴰᴰ.reind π≡π' πᴰ₁) fᴰᴰ
      ×βⱽᴰ₁-on π≡π' β' fᴰᴰ gᴰᴰ = Cᴰᴰ.rectify {e' = β'} $ Cᴰᴰ.≡out $
        Cᴰᴰ.⟨⟩⋆⟨ Cᴰᴰ.reind-filler⁻ π≡π' ⟩ ∙ ×βⱽᴰ₁ fᴰᴰ gᴰᴰ

      ×βⱽᴰ₂-on : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {Γᴰᴰ : Cᴰᴰ.ob[ Γ , Γᴰ ]}
        {f : C [ Γ , x ]}
        {fᴰ : Cᴰ [ f ][ Γᴰ , Aᴰ ]} {gᴰ : Cᴰ [ f ][ Γᴰ , Bᴰ ]}
        {π' : ∫Cᴰ.Hom[ (x , bpⱽ.vert) , (x , Bᴰ) ]}
        (π≡π' : Path ∫Cᴰ.Hom[ (x , bpⱽ.vert) , (x , Bᴰ) ]
          (C.id , bpⱽ.π₂) π')
        (β' : Path ∫Cᴰ.Hom[ (Γ , Γᴰ) , (x , Bᴰ) ]
          ((f , fᴰ bpⱽ.,ⱽ gᴰ) ∫Cᴰ.⋆ π') (f , gᴰ))
        (fᴰᴰ : Cᴰᴰ [ f , fᴰ ][ Γᴰᴰ , Aᴰᴰ ])
        (gᴰᴰ : Cᴰᴰ [ f , gᴰ ][ Γᴰᴰ , Bᴰᴰ ])
        → PathP (λ i → Cᴰᴰ [ β' i ][ Γᴰᴰ , Bᴰᴰ ])
            ((fᴰᴰ ,ⱽᴰ gᴰᴰ) Cᴰᴰ.⋆ᴰ Cᴰᴰ.reind π≡π' πᴰ₂) gᴰᴰ
      ×βⱽᴰ₂-on π≡π' β' fᴰᴰ gᴰᴰ = Cᴰᴰ.rectify {e' = β'} $ Cᴰᴰ.≡out $
        Cᴰᴰ.⟨⟩⋆⟨ Cᴰᴰ.reind-filler⁻ π≡π' ⟩ ∙ ×βⱽᴰ₂ fᴰᴰ gᴰᴰ

      ×ηⱽᴰ-on : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {Γᴰᴰ : Cᴰᴰ.ob[ Γ , Γᴰ ]}
        {f : C [ Γ , x ]} {hᴰ : Cᴰ [ f ][ Γᴰ , bpⱽ.vert ]}
        {π₁' : Cᴰ [ C.id ][ bpⱽ.vert , Aᴰ ]}
        {π₂' : Cᴰ [ C.id ][ bpⱽ.vert , Bᴰ ]}
        (π₁≡π₁' : bpⱽ.π₁ ≡ π₁')
        (π₂≡π₂' : bpⱽ.π₂ ≡ π₂')
        (η' : Path ∫Cᴰ.Hom[ (Γ , Γᴰ) , (x , bpⱽ.vert) ]
          (f , hᴰ)
          (f C.⋆ C.id , (hᴰ Cᴰ.⋆ᴰ π₁') bpⱽ.,ⱽ (hᴰ Cᴰ.⋆ᴰ π₂')))
        (hᴰᴰ : Cᴰᴰ [ f , hᴰ ][ Γᴰᴰ , vertexᴰ ])
        → PathP (λ i → Cᴰᴰ [ η' i ][ Γᴰᴰ , vertexᴰ ]) hᴰᴰ
            ((hᴰᴰ Cᴰᴰ.⋆ᴰ Cᴰᴰ.reind (ΣPathP (refl , π₁≡π₁')) πᴰ₁) ,ⱽᴰ
             (hᴰᴰ Cᴰᴰ.⋆ᴰ Cᴰᴰ.reind (ΣPathP (refl , π₂≡π₂')) πᴰ₂))
      ×ηⱽᴰ-on π₁≡π₁' π₂≡π₂' η' hᴰᴰ = Cᴰᴰ.rectify {e' = η'} $ Cᴰᴰ.≡out $
        ×ηⱽᴰ hᴰᴰ
        ∙ R.cong-introᴰ (×ⱽᴰPsh-∫≡ Aᴰᴰ-spec Bᴰᴰ-spec
            Cᴰᴰ.⟨⟩⋆⟨ Cᴰᴰ.reind-filler (ΣPathP (refl , π₁≡π₁')) ⟩
            Cᴰᴰ.⟨⟩⋆⟨ Cᴰᴰ.reind-filler (ΣPathP (refl , π₂≡π₂')) ⟩)

  opaque
    BinProductⱽ+π*→ⱽᴰ-π₁ : ∀ {x} {Aᴰ Bᴰ : Cᴰ.ob[ x ]}
      (bpⱽ : BinProductⱽ Cᴰ Aᴰ Bᴰ)
      (Aᴰᴰ : Cᴰᴰ.ob[ x , Aᴰ ]) (Bᴰᴰ : Cᴰᴰ.ob[ x , Bᴰ ])
      (π₁*Aᴰᴰ : CartesianLift Cᴰᴰ
        (C.id , BinProductⱽNotation.π₁ Cᴰ bpⱽ) Aᴰᴰ)
      (π₂*Bᴰᴰ : CartesianLift Cᴰᴰ
        (C.id , BinProductⱽNotation.π₂ Cᴰ bpⱽ) Bᴰᴰ)
      (bpⱽⱽ : BinProductⱽ Cᴰᴰ (π₁*Aᴰᴰ .fst) (π₂*Bᴰᴰ .fst))
      → (BinProductⱽNotation.π₁ Cᴰᴰ bpⱽⱽ Cᴰᴰ.⋆ᴰ
          CartesianLiftNotation.πⱽ Cᴰᴰ π₁*Aᴰᴰ)
        Cᴰᴰ.∫≡ BinProductⱽᴰNotation.πᴰ₁ bpⱽ
          (BinProductⱽ+π*→ⱽᴰ bpⱽ Aᴰᴰ Bᴰᴰ π₁*Aᴰᴰ π₂*Bᴰᴰ bpⱽⱽ)
    BinProductⱽ+π*→ⱽᴰ-π₁ {x} {Aᴰ} {Bᴰ} bpⱽ Aᴰᴰ Bᴰᴰ π₁*Aᴰᴰ π₂*Bᴰᴰ bpⱽⱽ =
      sym (CartesianLiftNotation.⋆πⱽ≡⋆ᴰπⱽ Cᴰᴰ π₁*Aᴰᴰ
        (BinProductⱽNotation.π₁ Cᴰᴰ bpⱽⱽ))
      ∙ (λ i → π₁-factor i .N-ob (x , bpⱽ .fst) ∫Cᴰ.id ,
          reindPshᴰNatTrans-factorStrict-N-ob
            (∫Representableⱽ Cᴰ _ _ bpⱽ .snd .trans)
            (∫×ⱽπ₁Strict
              (reindPshᴰNatTrans (∫Repr-iso Cᴰ .trans)
                (Cᴰᴰ [-][-, Aᴰᴰ ]))
              (reindPshᴰNatTrans (∫Repr-iso Cᴰ .trans)
                (Cᴰᴰ [-][-, Bᴰᴰ ])))
            (∫Repr-iso Cᴰ .trans)
            (yoRec _ (C.id , BinProductⱽNotation.π₁ Cᴰ bpⱽ))
            (Cᴰᴰ [-][-, Aᴰᴰ ])
            π₁-factor
            ((x , bpⱽ .fst) , bpⱽⱽ .fst , ∫Cᴰ.id)
            (π₁*Aᴰᴰ .snd .trans .N-ob _
              (BinProductⱽNotation.π₁ Cᴰᴰ bpⱽⱽ)) i)
      where
      π₁-factor : yoRec (∫C Cᴰ [-, x , Aᴰ ])
        (C.id , BinProductⱽNotation.π₁ Cᴰ bpⱽ) ≡
        (∫Representableⱽ Cᴰ _ _ bpⱽ .snd .trans) ⋆PshHom
          (PshHomStrict→PshHom (∫×ⱽπ₁Strict
            (reindPshᴰNatTrans (∫Repr-iso Cᴰ .trans)
              (Cᴰᴰ [-][-, Aᴰᴰ ]))
            (reindPshᴰNatTrans (∫Repr-iso Cᴰ .trans)
              (Cᴰᴰ [-][-, Bᴰᴰ ]))) ⋆PshHom ∫Repr-iso Cᴰ .trans)
      π₁-factor = makePshHomPath $ funExt λ (Γ , Γᴰ) →
        funExt λ (f , hᴰ) → BinProductⱽ-π₁-natural bpⱽ hᴰ

    BinProductⱽ+π*→ⱽᴰ-π₂ : ∀ {x} {Aᴰ Bᴰ : Cᴰ.ob[ x ]}
      (bpⱽ : BinProductⱽ Cᴰ Aᴰ Bᴰ)
      (Aᴰᴰ : Cᴰᴰ.ob[ x , Aᴰ ]) (Bᴰᴰ : Cᴰᴰ.ob[ x , Bᴰ ])
      (π₁*Aᴰᴰ : CartesianLift Cᴰᴰ
        (C.id , BinProductⱽNotation.π₁ Cᴰ bpⱽ) Aᴰᴰ)
      (π₂*Bᴰᴰ : CartesianLift Cᴰᴰ
        (C.id , BinProductⱽNotation.π₂ Cᴰ bpⱽ) Bᴰᴰ)
      (bpⱽⱽ : BinProductⱽ Cᴰᴰ (π₁*Aᴰᴰ .fst) (π₂*Bᴰᴰ .fst))
      → (BinProductⱽNotation.π₂ Cᴰᴰ bpⱽⱽ Cᴰᴰ.⋆ᴰ
          CartesianLiftNotation.πⱽ Cᴰᴰ π₂*Bᴰᴰ)
        Cᴰᴰ.∫≡ BinProductⱽᴰNotation.πᴰ₂ bpⱽ
          (BinProductⱽ+π*→ⱽᴰ bpⱽ Aᴰᴰ Bᴰᴰ π₁*Aᴰᴰ π₂*Bᴰᴰ bpⱽⱽ)
    BinProductⱽ+π*→ⱽᴰ-π₂ {x} {Aᴰ} {Bᴰ} bpⱽ Aᴰᴰ Bᴰᴰ π₁*Aᴰᴰ π₂*Bᴰᴰ bpⱽⱽ =
      sym (CartesianLiftNotation.⋆πⱽ≡⋆ᴰπⱽ Cᴰᴰ π₂*Bᴰᴰ
        (BinProductⱽNotation.π₂ Cᴰᴰ bpⱽⱽ))
      ∙ (λ i → π₂-factor i .N-ob (x , bpⱽ .fst) ∫Cᴰ.id ,
          reindPshᴰNatTrans-factorStrict-N-ob
            (∫Representableⱽ Cᴰ _ _ bpⱽ .snd .trans)
            (∫×ⱽπ₂Strict
              (reindPshᴰNatTrans (∫Repr-iso Cᴰ .trans)
                (Cᴰᴰ [-][-, Aᴰᴰ ]))
              (reindPshᴰNatTrans (∫Repr-iso Cᴰ .trans)
                (Cᴰᴰ [-][-, Bᴰᴰ ])))
            (∫Repr-iso Cᴰ .trans)
            (yoRec _ (C.id , BinProductⱽNotation.π₂ Cᴰ bpⱽ))
            (Cᴰᴰ [-][-, Bᴰᴰ ])
            π₂-factor
            ((x , bpⱽ .fst) , bpⱽⱽ .fst , ∫Cᴰ.id)
            (π₂*Bᴰᴰ .snd .trans .N-ob _
              (BinProductⱽNotation.π₂ Cᴰᴰ bpⱽⱽ)) i)
      where
      π₂-factor : yoRec (∫C Cᴰ [-, x , Bᴰ ])
        (C.id , BinProductⱽNotation.π₂ Cᴰ bpⱽ) ≡
        (∫Representableⱽ Cᴰ _ _ bpⱽ .snd .trans) ⋆PshHom
          (PshHomStrict→PshHom (∫×ⱽπ₂Strict
            (reindPshᴰNatTrans (∫Repr-iso Cᴰ .trans)
              (Cᴰᴰ [-][-, Aᴰᴰ ]))
            (reindPshᴰNatTrans (∫Repr-iso Cᴰ .trans)
              (Cᴰᴰ [-][-, Bᴰᴰ ]))) ⋆PshHom ∫Repr-iso Cᴰ .trans)
      π₂-factor = makePshHomPath $ funExt λ (Γ , Γᴰ) →
        funExt λ (f , hᴰ) → BinProductⱽ-π₂-natural bpⱽ hᴰ

module _ {C : Category ℓC ℓC'}
  {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  (Cᴰᴰ : ChosenReindCategoryᴰ (∫C Cᴰ) ℓCᴰᴰ ℓCᴰᴰ') where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    module Cᴰᴰ = ChosenReindNotation Cᴰᴰ

  BinProductⱽᴰ'Spec≅BinProductⱽᴰSpecChosenReind : ∀ {x}
    {Aᴰ Bᴰ : Cᴰ.ob[ x ]} (bpⱽ : BinProductⱽ Cᴰ Aᴰ Bᴰ)
    (Aᴰᴰ : Cᴰᴰ.ob[ x , Aᴰ ]) (Bᴰᴰ : Cᴰᴰ.ob[ x , Bᴰ ])
    → PshIsoⱽ (BinProductⱽᴰ'Spec Cᴰᴰ.Cᴰ bpⱽ Aᴰᴰ Bᴰᴰ)
        (reindPshᴰNatTrans
          (∫Representableⱽ Cᴰ _ _ bpⱽ .snd .trans)
          (BinProductⱽᴰSpec Cᴰᴰ.Cᴰ bpⱽ Aᴰᴰ Bᴰᴰ))
  BinProductⱽᴰ'Spec≅BinProductⱽᴰSpecChosenReind bpⱽ Aᴰᴰ Bᴰᴰ = Isos→PshIso
    (λ (_ , _ , (f , hᴰ)) → iso
      (λ ab → Cᴰᴰ.reind⟨ BinProductⱽ-π₁-natural Cᴰᴰ.Cᴰ bpⱽ hᴰ ⟩ (ab .fst)
        , Cᴰᴰ.reind⟨ BinProductⱽ-π₂-natural Cᴰᴰ.Cᴰ bpⱽ hᴰ ⟩ (ab .snd))
      (λ ab → Cᴰᴰ.reind⟨ sym (BinProductⱽ-π₁-natural Cᴰᴰ.Cᴰ bpⱽ hᴰ) ⟩ (ab .fst)
        , Cᴰᴰ.reind⟨ sym (BinProductⱽ-π₂-natural Cᴰᴰ.Cᴰ bpⱽ hᴰ) ⟩ (ab .snd))
      (λ _ → ΣPathP
        ( Cᴰᴰ.rectifyOut (Cᴰᴰ.reind-∫≡ _ _ ∙ Cᴰᴰ.reind-∫≡ _ _)
        , Cᴰᴰ.rectifyOut (Cᴰᴰ.reind-∫≡ _ _ ∙ Cᴰᴰ.reind-∫≡ _ _)))
      (λ _ → ΣPathP
        ( Cᴰᴰ.rectifyOut (Cᴰᴰ.reind-∫≡ _ _ ∙ Cᴰᴰ.reind-∫≡ _ _)
        , Cᴰᴰ.rectifyOut (Cᴰᴰ.reind-∫≡ _ _ ∙ Cᴰᴰ.reind-∫≡ _ _))))
    λ _ _ _ _ → ΣPathP
      ( Cᴰᴰ.rectifyOut (Cᴰᴰ.reind-∫≡ _ _ ∙ Cᴰᴰ.F.reind-filler⁻ _
          ∙ Cᴰᴰ.F.⟨⟩⋆⟨ sym (Cᴰᴰ.reind-∫≡ _ _) ⟩ ∙ Cᴰᴰ.F.reind-filler _)
      , Cᴰᴰ.rectifyOut (Cᴰᴰ.reind-∫≡ _ _ ∙ Cᴰᴰ.F.reind-filler⁻ _
          ∙ Cᴰᴰ.F.⟨⟩⋆⟨ sym (Cᴰᴰ.reind-∫≡ _ _) ⟩ ∙ Cᴰᴰ.F.reind-filler _))

  BinProductⱽ+π*→ⱽᴰChosenReind : ∀ {x} {Aᴰ Bᴰ : Cᴰ.ob[ x ]}
    (bpⱽ : BinProductⱽ Cᴰ Aᴰ Bᴰ)
    (Aᴰᴰ : Cᴰᴰ.ob[ x , Aᴰ ]) (Bᴰᴰ : Cᴰᴰ.ob[ x , Bᴰ ])
    → (π₁*Aᴰᴰ : CartesianLift Cᴰᴰ.Cᴰ
        (C.id , BinProductⱽNotation.π₁ Cᴰ bpⱽ) Aᴰᴰ)
    → (π₂*Bᴰᴰ : CartesianLift Cᴰᴰ.Cᴰ
        (C.id , BinProductⱽNotation.π₂ Cᴰ bpⱽ) Bᴰᴰ)
    → BinProductⱽ Cᴰᴰ.Cᴰ (π₁*Aᴰᴰ .fst) (π₂*Bᴰᴰ .fst)
    → BinProductⱽᴰ Cᴰᴰ.Cᴰ bpⱽ Aᴰᴰ Bᴰᴰ
  BinProductⱽ+π*→ⱽᴰChosenReind bpⱽ Aᴰᴰ Bᴰᴰ π₁*Aᴰᴰ π₂*Bᴰᴰ bpⱽⱽ .fst =
    bpⱽⱽ .fst
  BinProductⱽ+π*→ⱽᴰChosenReind bpⱽ Aᴰᴰ Bᴰᴰ π₁*Aᴰᴰ π₂*Bᴰᴰ bpⱽⱽ .snd =
    FiberwisePshIsoᴰ→PshIsoᴰ
      (record
        { reind⟨_⟩ = λ e ab →
            Cᴰᴰ.reind⟨ (λ i → e i .fst , e i .snd .fst) ⟩ (ab .fst)
            , Cᴰᴰ.reind⟨ (λ i → e i .fst , e i .snd .snd) ⟩ (ab .snd)
        ; reind-filler = λ e ab → ΣPathP (e , λ i →
            Cᴰᴰ.reind-filler (λ i → e i .fst , e i .snd .fst) (ab .fst) i
            , Cᴰᴰ.reind-filler (λ i → e i .fst , e i .snd .snd) (ab .snd) i)
        })
      (bpⱽⱽ .snd ⋆PshIso
        ×PshIso (π₁*Aᴰᴰ .snd) (π₂*Bᴰᴰ .snd)
      ⋆PshIso BinProductⱽᴰ'Spec≅BinProductⱽᴰSpecChosenReind bpⱽ Aᴰᴰ Bᴰᴰ)

  BinProductⱽ+π*→ⱽᴰChosenReind-π₁ : ∀ {x} {Aᴰ Bᴰ : Cᴰ.ob[ x ]}
    (bpⱽ : BinProductⱽ Cᴰ Aᴰ Bᴰ)
    (Aᴰᴰ : Cᴰᴰ.ob[ x , Aᴰ ]) (Bᴰᴰ : Cᴰᴰ.ob[ x , Bᴰ ])
    (π₁*Aᴰᴰ : CartesianLift Cᴰᴰ.Cᴰ
      (C.id , BinProductⱽNotation.π₁ Cᴰ bpⱽ) Aᴰᴰ)
    (π₂*Bᴰᴰ : CartesianLift Cᴰᴰ.Cᴰ
      (C.id , BinProductⱽNotation.π₂ Cᴰ bpⱽ) Bᴰᴰ)
    (bpⱽⱽ : BinProductⱽ Cᴰᴰ.Cᴰ (π₁*Aᴰᴰ .fst) (π₂*Bᴰᴰ .fst))
    → (BinProductⱽNotation.π₁ Cᴰᴰ.Cᴰ bpⱽⱽ Cᴰᴰ.⋆ᴰ
        CartesianLiftNotation.πⱽ Cᴰᴰ.Cᴰ π₁*Aᴰᴰ)
      Cᴰᴰ.∫≡ BinProductⱽᴰNotation.πᴰ₁ Cᴰᴰ.Cᴰ bpⱽ
        (BinProductⱽ+π*→ⱽᴰChosenReind bpⱽ Aᴰᴰ Bᴰᴰ π₁*Aᴰᴰ π₂*Bᴰᴰ bpⱽⱽ)
  BinProductⱽ+π*→ⱽᴰChosenReind-π₁ bpⱽ Aᴰᴰ Bᴰᴰ π₁*Aᴰᴰ π₂*Bᴰᴰ bpⱽⱽ =
    sym (CartesianLiftNotation.⋆πⱽ≡⋆ᴰπⱽ Cᴰᴰ.Cᴰ π₁*Aᴰᴰ
      (BinProductⱽNotation.π₁ Cᴰᴰ.Cᴰ bpⱽⱽ))
    ∙ sym (Cᴰᴰ.reind-∫≡ _ _)

  BinProductⱽ+π*→ⱽᴰChosenReind-π₂ : ∀ {x} {Aᴰ Bᴰ : Cᴰ.ob[ x ]}
    (bpⱽ : BinProductⱽ Cᴰ Aᴰ Bᴰ)
    (Aᴰᴰ : Cᴰᴰ.ob[ x , Aᴰ ]) (Bᴰᴰ : Cᴰᴰ.ob[ x , Bᴰ ])
    (π₁*Aᴰᴰ : CartesianLift Cᴰᴰ.Cᴰ
      (C.id , BinProductⱽNotation.π₁ Cᴰ bpⱽ) Aᴰᴰ)
    (π₂*Bᴰᴰ : CartesianLift Cᴰᴰ.Cᴰ
      (C.id , BinProductⱽNotation.π₂ Cᴰ bpⱽ) Bᴰᴰ)
    (bpⱽⱽ : BinProductⱽ Cᴰᴰ.Cᴰ (π₁*Aᴰᴰ .fst) (π₂*Bᴰᴰ .fst))
    → (BinProductⱽNotation.π₂ Cᴰᴰ.Cᴰ bpⱽⱽ Cᴰᴰ.⋆ᴰ
        CartesianLiftNotation.πⱽ Cᴰᴰ.Cᴰ π₂*Bᴰᴰ)
      Cᴰᴰ.∫≡ BinProductⱽᴰNotation.πᴰ₂ Cᴰᴰ.Cᴰ bpⱽ
        (BinProductⱽ+π*→ⱽᴰChosenReind bpⱽ Aᴰᴰ Bᴰᴰ π₁*Aᴰᴰ π₂*Bᴰᴰ bpⱽⱽ)
  BinProductⱽ+π*→ⱽᴰChosenReind-π₂ bpⱽ Aᴰᴰ Bᴰᴰ π₁*Aᴰᴰ π₂*Bᴰᴰ bpⱽⱽ =
    sym (CartesianLiftNotation.⋆πⱽ≡⋆ᴰπⱽ Cᴰᴰ.Cᴰ π₂*Bᴰᴰ
      (BinProductⱽNotation.π₂ Cᴰᴰ.Cᴰ bpⱽⱽ))
    ∙ sym (Cᴰᴰ.reind-∫≡ _ _)

module _ {C : Category ℓC ℓC'}
  {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  (Cᴰᴰ : Categoryᴰ (∫C Cᴰ) ℓCᴰᴰ ℓCᴰᴰ') where

  private
    module Cᴰ = Fibers Cᴰ
    module Cᴰᴰ = Fibers Cᴰᴰ
    module ∫Cᴰ = Category (∫C Cᴰ)

  Terminalⱽ^opᴰ→^opᴰᴰ : ∀ {x} {xᴰ : Cᴰ.ob[ x ]}
    → Terminalⱽ (Cᴰᴰ ^opᴰ) (x , xᴰ)
    → Terminalⱽ (Cᴰᴰ ^opᴰᴰ) (x , xᴰ)
  Terminalⱽ^opᴰ→^opᴰᴰ term .fst = term .fst
  Terminalⱽ^opᴰ→^opᴰᴰ term .snd =
    pshiso
      (pshhom (λ c → term .snd .trans .N-ob c) (λ _ _ _ _ → refl))
      (term .snd .nIso)

  CartesianLift^opᴰ→^opᴰᴰ : ∀ {x y : ∫Cᴰ.ob} {f : ∫Cᴰ.Hom[ y , x ]}
    {yᴰᴰ : Cᴰᴰ.ob[ y ]}
    → CartesianLift (Cᴰᴰ ^opᴰ) f yᴰᴰ
    → CartesianLift (Cᴰᴰ ^opᴰᴰ) f yᴰᴰ
  CartesianLift^opᴰ→^opᴰᴰ f*yᴰᴰ .fst = f*yᴰᴰ .fst
  CartesianLift^opᴰ→^opᴰᴰ f*yᴰᴰ .snd =
    pshiso
      (pshhom (λ c → f*yᴰᴰ .snd .trans .N-ob c)
        (λ c c' g p → f*yᴰᴰ .snd .trans .N-hom c c' g p))
      (f*yᴰᴰ .snd .nIso)

  BinProductⱽ^opᴰ→^opᴰᴰ : ∀ {x} {xᴰ : Cᴰ.ob[ x ]}
    {Aᴰᴰ Bᴰᴰ : Cᴰᴰ.ob[ x , xᴰ ]}
    → BinProductⱽ (Cᴰᴰ ^opᴰ) Aᴰᴰ Bᴰᴰ
    → BinProductⱽ (Cᴰᴰ ^opᴰᴰ) Aᴰᴰ Bᴰᴰ
  BinProductⱽ^opᴰ→^opᴰᴰ bp .fst = bp .fst
  BinProductⱽ^opᴰ→^opᴰᴰ bp .snd =
    pshiso
      (pshhom (λ c → bp .snd .trans .N-ob c)
        (λ c c' g p → bp .snd .trans .N-hom c c' g p))
      (bp .snd .nIso)

  Initialⱽᴰ : ∀ {x} → (initⱽ : Terminalⱽ (Cᴰ ^opᴰ) x) → Type _
  Initialⱽᴰ = Terminalⱽᴰ (Cᴰᴰ ^opᴰᴰ)

  module InitialⱽᴰNotation {x} (initⱽ : Terminalⱽ (Cᴰ ^opᴰ) x)
    (initⱽᴰ : Initialⱽᴰ initⱽ) =
    TerminalⱽᴰNotation (Cᴰᴰ ^opᴰᴰ) initⱽ initⱽᴰ renaming
      (!ⱽᴰ to ¡ⱽᴰ ; !ηⱽᴰ to ¡ηⱽᴰ ; !ηⱽᴰ-on to ¡ηⱽᴰ-on)

  BinCoProductⱽᴰ : ∀ {x} {Aᴰ Bᴰ : Categoryᴰ.ob[_] Cᴰ x}
    (bcpⱽ : BinProductⱽ (Cᴰ ^opᴰ) Aᴰ Bᴰ)
    (Aᴰᴰ : Categoryᴰ.ob[_] Cᴰᴰ (x , Aᴰ))
    (Bᴰᴰ : Categoryᴰ.ob[_] Cᴰᴰ (x , Bᴰ)) → Type _
  BinCoProductⱽᴰ = BinProductⱽᴰ (Cᴰᴰ ^opᴰᴰ)

  module BinCoProductⱽᴰNotation {x} {Aᴰ Bᴰ : Categoryᴰ.ob[_] Cᴰ x}
    (bcpⱽ : BinProductⱽ (Cᴰ ^opᴰ) Aᴰ Bᴰ)
    {Aᴰᴰ : Categoryᴰ.ob[_] Cᴰᴰ (x , Aᴰ)}
    {Bᴰᴰ : Categoryᴰ.ob[_] Cᴰᴰ (x , Bᴰ)}
    (bcpⱽᴰ : BinCoProductⱽᴰ bcpⱽ Aᴰᴰ Bᴰᴰ) =
    BinProductⱽᴰNotation (Cᴰᴰ ^opᴰᴰ) bcpⱽ bcpⱽᴰ renaming
      (πᴰ₁ to σᴰ₁ ; πᴰ₂ to σᴰ₂ ; _,ⱽᴰ_ to [_,ⱽᴰ_] ;
       ×βⱽᴰ₁ to +βⱽᴰ₁ ; ×βⱽᴰ₂ to +βⱽᴰ₂ ; ×ηⱽᴰ to +ηⱽᴰ ;
       ×βⱽᴰ₁-on to +βⱽᴰ₁-on ; ×βⱽᴰ₂-on to +βⱽᴰ₂-on ;
       ×ηⱽᴰ-on to +ηⱽᴰ-on)

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    Cᴰop = Cᴰ ^opᴰ
    module Cᴰop = Fibers Cᴰop

  Initialⱽ : ∀ (x : C.ob) → Type _
  Initialⱽ x = Terminalⱽ Cᴰop x

  Initialsⱽ : Type _
  Initialsⱽ = Terminalsⱽ Cᴰop

  Initialᴰ : ∀ (init : Terminal' (C ^op)) → Type _
  Initialᴰ = Terminalᴰ Cᴰop

  BinCoProductⱽ : ∀ {x} → (xᴰ yᴰ : Cᴰ.ob[ x ]) → Type _
  BinCoProductⱽ = BinProductⱽ Cᴰop

  BinCoProductsWithⱽ : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) → Type _
  BinCoProductsWithⱽ = BinProductsWithⱽ Cᴰop

  BinCoProductsⱽ : Type _
  BinCoProductsⱽ = BinProductsⱽ Cᴰop

  BinCoProductᴰ' : ∀ {A B} →
    (A+B : BinCoProduct C (A , B)) (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ]) → Type _
  BinCoProductᴰ' = BinProductᴰ' Cᴰop

  BinCoProductᴰ : ∀ {A B} → (A+B : BinCoProduct C (A , B)) (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ]) → Type _
  BinCoProductᴰ = BinProductᴰ Cᴰop

  BinCoProductsᴰ : (bcp : BinCoProducts C) → Type _
  BinCoProductsᴰ = BinProductsᴰ Cᴰop

  BinCoproductⱽ→ᴰ : ∀ {A B} (bcp : BinCoProduct C (A , B))
    (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ])
    → BinCoProductᴰ' bcp Aᴰ Bᴰ
    → BinCoProductᴰ bcp Aᴰ Bᴰ
  BinCoproductⱽ→ᴰ = BinProductⱽ→ᴰ Cᴰop

  module BinCoProductᴰNotation {A B Aᴰ Bᴰ} (A+B : BinCoProduct C (A , B))
    (Aᴰ+ᴰBᴰ : BinCoProductᴰ A+B Aᴰ Bᴰ) =
    BinProductᴰNotation Cᴰop A+B Aᴰ+ᴰBᴰ renaming
      (πᴰ₁ to σᴰ₁ ; πᴰ₂ to σᴰ₂)

  module BinCoProductsᴰNotation (bcp : BinCoProducts C) (bcpᴰ : BinCoProductsᴰ bcp)
    = BinProductsᴰNotation Cᴰop bcp bcpᴰ renaming (_×ᴰ_ to _+ᴰ_)
