-- Additive structure for unary CBPV categories.
{-# OPTIONS --lossy-unification --prop #-}
module Cubical.Categories.Displayed.CBPV.Unary.Additive where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.TotalCategory
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Instances.WalkingArrow
  renaming (WalkingArrow to KIND; Vertex to Kind; l to 𝒱; r to 𝒞)
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.Opposite
open import Cubical.Categories.Displayed.Instances.Reindex.Base
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.Cartesian
open import Cubical.Categories.Displayed.Instances.Reindex.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Eq.Conversion.CartesianV
import Cubical.Categories.Displayed.Presheaf.Uncurried.Eq.Base as EqPsh
open import Cubical.Categories.Displayed.CBPV.Unary.Base

open Functor
open Category

private
  variable
    ℓ ℓ' ℓ'' ℓᴰ ℓᴰ' ℓᴰᴰ ℓᴰᴰ' : Level
  module KindCat = Category KIND

module _ (C : CBPVCat ℓ ℓ') where
  private
    module C = Categoryᴰ C

  EqTerminalⱽ : (k : Kind) → Type _
  EqTerminalⱽ k = EqPsh.Reprⱽ
    (EqPsh.UnitⱽPsh {Cᴰ = C} {P = KIND [-, k ]})

  EqInitialⱽ : (k : Kind) → Type _
  EqInitialⱽ k = EqPsh.Reprⱽ
    (EqPsh.UnitⱽPsh {Cᴰ = C ^opᴰ} {P = (KIND ^op) [-, k ]})

  EqBinProductⱽ : ∀ {k} (A₁ A₂ : C.ob[ k ]) → Type _
  EqBinProductⱽ A₁ A₂ = EqPsh.Reprⱽ
    ((EqPsh._[-][-,_] C A₁) EqPsh.×ⱽPsh (EqPsh._[-][-,_] C A₂))

  EqBinCoProductⱽ : ∀ {k} (A₁ A₂ : C.ob[ k ]) → Type _
  EqBinCoProductⱽ A₁ A₂ = EqPsh.Reprⱽ
    ((EqPsh._[-][-,_] (C ^opᴰ) A₁) EqPsh.×ⱽPsh
     (EqPsh._[-][-,_] (C ^opᴰ) A₂))

AddCBPVCat : ∀ ℓ ℓ' → Type (ℓ-suc (ℓ-max ℓ ℓ'))
AddCBPVCat ℓ ℓ' =
  Σ[ C ∈ MultCBPVCat ℓ ℓ' ]
    Terminalⱽ (C .fst) 𝒱
  × (∀ (A₁ A₂ : ValueOb (C .fst)) → BinProductⱽ (C .fst) A₁ A₂)
  × Initialⱽ (C .fst) 𝒱
  × (∀ (A₁ A₂ : ValueOb (C .fst)) → BinCoProductⱽ (C .fst) A₁ A₂)
  × Terminalⱽ (C .fst) 𝒞
  × (∀ (B₁ B₂ : ComputationOb (C .fst)) → BinProductⱽ (C .fst) B₁ B₂)

AddCBPVCatᴰ : ∀ (C : AddCBPVCat ℓ ℓ') ℓᴰ ℓᴰ' → Type _
AddCBPVCatᴰ C ℓᴰ ℓᴰ' =
  Σ[ Cᴰ ∈ MultCBPVCatᴰ (C .fst) ℓᴰ ℓᴰ' ]
  let D = ChosenReindCategoryᴰ.Cᴰ (Cᴰ .fst) in
    Terminalⱽᴰ D (C .snd .fst)
  × (∀ A₁ A₂
      (A₁ᴰ : Categoryᴰ.ob[_] D (𝒱 , A₁))
      (A₂ᴰ : Categoryᴰ.ob[_] D (𝒱 , A₂))
      → BinProductⱽᴰ D (C .snd .snd .fst A₁ A₂) A₁ᴰ A₂ᴰ)
  × Initialⱽᴰ D (C .snd .snd .snd .fst)
  × (∀ A₁ A₂
      (A₁ᴰ : Categoryᴰ.ob[_] D (𝒱 , A₁))
      (A₂ᴰ : Categoryᴰ.ob[_] D (𝒱 , A₂))
      → BinCoProductⱽᴰ D (C .snd .snd .snd .snd .fst A₁ A₂) A₁ᴰ A₂ᴰ)
  × Terminalⱽᴰ D (C .snd .snd .snd .snd .snd .fst)
  × (∀ B₁ B₂
      (B₁ᴰ : Categoryᴰ.ob[_] D (𝒞 , B₁))
      (B₂ᴰ : Categoryᴰ.ob[_] D (𝒞 , B₂))
      → BinProductⱽᴰ D (C .snd .snd .snd .snd .snd .snd B₁ B₂) B₁ᴰ B₂ᴰ)

module AddCBPVCatᴰNotation
  (C : AddCBPVCat ℓ ℓ') (Cᴰ : AddCBPVCatᴰ C ℓᴰ ℓᴰ') where
  private
    Dᴰ = Cᴰ .fst .fst .ChosenReindCategoryᴰ.Cᴰ

  open TerminalⱽᴰNotation Dᴰ (C .snd .fst) (Cᴰ .snd .fst) public renaming
    (vertexᴰ to value-terminal-obᴰ ; !ⱽᴰ to value-terminal-introᴰ ;
     !ηⱽᴰ to value-terminal-ηᴰ ; !ηⱽᴰ-on to value-terminal-ηᴰ-on)

  module _ {A₁ A₂}
    (A₁ᴰ : Categoryᴰ.ob[_] Dᴰ (𝒱 , A₁))
    (A₂ᴰ : Categoryᴰ.ob[_] Dᴰ (𝒱 , A₂)) where
    open BinProductⱽᴰNotation Dᴰ (C .snd .snd .fst A₁ A₂)
      (Cᴰ .snd .snd .fst A₁ A₂ A₁ᴰ A₂ᴰ) public renaming
      (vertexᴰ to value-product-obᴰ ; πᴰ₁ to value-πᴰ₁ ; πᴰ₂ to value-πᴰ₂ ;
       _,ⱽᴰ_ to value-pairᴰ ; ×βⱽᴰ₁ to value-×βᴰ₁ ;
       ×βⱽᴰ₂ to value-×βᴰ₂ ; ×ηⱽᴰ to value-×ηᴰ ;
       ×βⱽᴰ₁-on to value-×βᴰ₁-on ; ×βⱽᴰ₂-on to value-×βᴰ₂-on ;
       ×ηⱽᴰ-on to value-×ηᴰ-on)

  open InitialⱽᴰNotation Dᴰ (C .snd .snd .snd .fst)
    (Cᴰ .snd .snd .snd .fst) public renaming
    (vertexᴰ to value-initial-obᴰ ; ¡ⱽᴰ to value-initial-elimᴰ ;
     ¡ηⱽᴰ to value-initial-ηᴰ ; ¡ηⱽᴰ-on to value-initial-ηᴰ-on)

  module _ {A₁ A₂}
    (A₁ᴰ : Categoryᴰ.ob[_] Dᴰ (𝒱 , A₁))
    (A₂ᴰ : Categoryᴰ.ob[_] Dᴰ (𝒱 , A₂)) where
    open BinCoProductⱽᴰNotation Dᴰ (C .snd .snd .snd .snd .fst A₁ A₂)
      (Cᴰ .snd .snd .snd .snd .fst A₁ A₂ A₁ᴰ A₂ᴰ) public renaming
      (vertexᴰ to value-coproduct-obᴰ ; σᴰ₁ to value-σᴰ₁ ; σᴰ₂ to value-σᴰ₂ ;
       [_,ⱽᴰ_] to value-copairᴰ ; +βⱽᴰ₁ to value-+βᴰ₁ ;
       +βⱽᴰ₂ to value-+βᴰ₂ ; +ηⱽᴰ to value-+ηᴰ ;
       +βⱽᴰ₁-on to value-+βᴰ₁-on ; +βⱽᴰ₂-on to value-+βᴰ₂-on ;
       +ηⱽᴰ-on to value-+ηᴰ-on)

  open TerminalⱽᴰNotation Dᴰ (C .snd .snd .snd .snd .snd .fst)
    (Cᴰ .snd .snd .snd .snd .snd .fst) public renaming
    (vertexᴰ to computation-terminal-obᴰ ; !ⱽᴰ to computation-terminal-introᴰ ;
     !ηⱽᴰ to computation-terminal-ηᴰ ;
     !ηⱽᴰ-on to computation-terminal-ηᴰ-on)

  module _ {B₁ B₂}
    (B₁ᴰ : Categoryᴰ.ob[_] Dᴰ (𝒞 , B₁))
    (B₂ᴰ : Categoryᴰ.ob[_] Dᴰ (𝒞 , B₂)) where
    open BinProductⱽᴰNotation Dᴰ (C .snd .snd .snd .snd .snd .snd B₁ B₂)
      (Cᴰ .snd .snd .snd .snd .snd .snd B₁ B₂ B₁ᴰ B₂ᴰ) public renaming
      (vertexᴰ to computation-product-obᴰ ; πᴰ₁ to computation-πᴰ₁ ;
       πᴰ₂ to computation-πᴰ₂ ; _,ⱽᴰ_ to computation-pairᴰ ;
       ×βⱽᴰ₁ to computation-×βᴰ₁ ; ×βⱽᴰ₂ to computation-×βᴰ₂ ;
       ×ηⱽᴰ to computation-×ηᴰ ;
       ×βⱽᴰ₁-on to computation-×βᴰ₁-on ;
       ×βⱽᴰ₂-on to computation-×βᴰ₂-on ;
       ×ηⱽᴰ-on to computation-×ηᴰ-on)

AddCBPVCatEq : ∀ ℓ ℓ' → Type (ℓ-suc (ℓ-max ℓ ℓ'))
AddCBPVCatEq ℓ ℓ' =
  Σ[ C ∈ MultCBPVCatEq ℓ ℓ' ]
    EqTerminalⱽ (C .fst) 𝒱
  × (∀ (A₁ A₂ : ValueOb (C .fst)) → EqBinProductⱽ (C .fst) A₁ A₂)
  × EqInitialⱽ (C .fst) 𝒱
  × (∀ (A₁ A₂ : ValueOb (C .fst)) →
      EqBinCoProductⱽ (C .fst) A₁ A₂)
  × EqTerminalⱽ (C .fst) 𝒞
  × (∀ (B₁ B₂ : ComputationOb (C .fst)) →
      EqBinProductⱽ (C .fst) B₁ B₂)

forgetAddEq : AddCBPVCatEq ℓ ℓ' → AddCBPVCat ℓ ℓ'
forgetAddEq C .fst = forgetEq (C .fst)
forgetAddEq C .snd .fst =
  EqTerminalⱽ→Terminalⱽ KINDAssoc (C .fst .fst) (C .snd .fst)
forgetAddEq C .snd .snd .fst A₁ A₂ =
  EqBinProductⱽ→BinProductⱽ KINDAssoc (C .fst .fst)
    (C .snd .snd .fst A₁ A₂)
forgetAddEq C .snd .snd .snd .fst =
  EqTerminalⱽ→Terminalⱽ KIND^opAssoc ((C .fst .fst) ^opᴰ)
    (C .snd .snd .snd .fst)
forgetAddEq C .snd .snd .snd .snd .fst A₁ A₂ =
  EqBinProductⱽ→BinProductⱽ KIND^opAssoc ((C .fst .fst) ^opᴰ)
    (C .snd .snd .snd .snd .fst A₁ A₂)
forgetAddEq C .snd .snd .snd .snd .snd .fst =
  EqTerminalⱽ→Terminalⱽ KINDAssoc (C .fst .fst)
    (C .snd .snd .snd .snd .snd .fst)
forgetAddEq C .snd .snd .snd .snd .snd .snd B₁ B₂ =
  EqBinProductⱽ→BinProductⱽ KINDAssoc (C .fst .fst)
    (C .snd .snd .snd .snd .snd .snd B₁ B₂)

module _ {C : CBPVCat ℓ ℓ'} (Cᴰ : CBPVCatᴰ C ℓᴰ ℓᴰ') where
  private
    module C = Categoryᴰ C
    module Cᴰ = Categoryᴰ Cᴰ

  -- Cartesian lifts are only required over vertical morphisms in the chosen
  -- CBPV fiber.  These are the morphisms containing product projections.
  hasVerticalCartesianLiftsAt : (k : Kind) → Type _
  hasVerticalCartesianLiftsAt k =
    ∀ {A B : C.ob[ k ]} (f : C.Hom[ KindCat.id ][ A , B ])
      (Bᴰ : Cᴰ.ob[ k , B ])
    → CartesianLift Cᴰ (_ , f) Bᴰ

  -- Dually, these are precisely the lifts needed for coproduct injections.
  hasVerticalOpcartesianLiftsAt : (k : Kind) → Type _
  hasVerticalOpcartesianLiftsAt k =
    ∀ {A B : C.ob[ k ]} (f : C.Hom[ KindCat.id ][ A , B ])
      (Aᴰ : Cᴰ.ob[ k , A ])
    → CartesianLift (Cᴰ ^opᴰ) (_ , f) Aᴰ

  ValueTerminalsⱽ : Type _
  ValueTerminalsⱽ = ∀ A → Terminalⱽ Cᴰ (𝒱 , A)

  ValueBinProductsⱽ : Type _
  ValueBinProductsⱽ =
    ∀ {A} (A₁ᴰ A₂ᴰ : Cᴰ.ob[ 𝒱 , A ])
    → BinProductⱽ Cᴰ A₁ᴰ A₂ᴰ

  ValueInitialsⱽ : Type _
  ValueInitialsⱽ = ∀ A → Initialⱽ Cᴰ (𝒱 , A)

  ValueBinCoProductsⱽ : Type _
  ValueBinCoProductsⱽ =
    ∀ {A} (A₁ᴰ A₂ᴰ : Cᴰ.ob[ 𝒱 , A ])
    → BinCoProductⱽ Cᴰ A₁ᴰ A₂ᴰ

  ComputationTerminalsⱽ : Type _
  ComputationTerminalsⱽ = ∀ B → Terminalⱽ Cᴰ (𝒞 , B)

  ComputationBinProductsⱽ : Type _
  ComputationBinProductsⱽ =
    ∀ {B} (B₁ᴰ B₂ᴰ : Cᴰ.ob[ 𝒞 , B ])
    → BinProductⱽ Cᴰ B₁ᴰ B₂ᴰ

AddCBPVCatⱽ : ∀ (C : CBPVCat ℓ ℓ') ℓᴰ ℓᴰ' → Type _
AddCBPVCatⱽ C ℓᴰ ℓᴰ' =
  Σ[ Cⱽ ∈ MultCBPVCatⱽ C ℓᴰ ℓᴰ' ]
  let D = ChosenReindCategoryᴰ.Cᴰ (Cⱽ .fst) in
    ValueTerminalsⱽ D
  × ValueBinProductsⱽ D
  × hasVerticalCartesianLiftsAt D 𝒱
  × ValueInitialsⱽ D
  × ValueBinCoProductsⱽ D
  × hasVerticalOpcartesianLiftsAt D 𝒱
  × ComputationTerminalsⱽ D
  × ComputationBinProductsⱽ D
  × hasVerticalCartesianLiftsAt D 𝒞

AddCBPVCatⱽ→ᴰ : {C : AddCBPVCat ℓ ℓ'}
  → AddCBPVCatⱽ (C .fst .fst) ℓᴰ ℓᴰ'
  → AddCBPVCatᴰ C ℓᴰ ℓᴰ'
AddCBPVCatⱽ→ᴰ Cⱽ .fst = MultCBPVCatⱽ→ᴰ (Cⱽ .fst)
AddCBPVCatⱽ→ᴰ {C = C} Cⱽ .snd .fst =
  Terminalⱽ→ⱽᴰ D value-terminal
    (Cⱽ .snd .fst (value-terminal .fst))
  where
  D = Cⱽ .fst .fst .ChosenReindCategoryᴰ.Cᴰ
  value-terminal = C .snd .fst
AddCBPVCatⱽ→ᴰ {C = C} Cⱽ .snd .snd .fst A₁ A₂ A₁ᴰ A₂ᴰ =
  BinProductⱽ+π*→ⱽᴰ D bp A₁ᴰ A₂ᴰ π₁*A₁ᴰ π₂*A₂ᴰ
    (Cⱽ .snd .snd .fst (π₁*A₁ᴰ .fst) (π₂*A₂ᴰ .fst))
  where
  D = Cⱽ .fst .fst .ChosenReindCategoryᴰ.Cᴰ
  bp = C .snd .snd .fst A₁ A₂
  module bp = BinProductⱽNotation (C .fst .fst) bp
  π₁*A₁ᴰ = Cⱽ .snd .snd .snd .fst bp.π₁ A₁ᴰ
  π₂*A₂ᴰ = Cⱽ .snd .snd .snd .fst bp.π₂ A₂ᴰ
AddCBPVCatⱽ→ᴰ {C = C} Cⱽ .snd .snd .snd .fst =
  Terminalⱽ→ⱽᴰ (D ^opᴰᴰ) value-initial
    (Terminalⱽ^opᴰ→^opᴰᴰ D
      (Cⱽ .snd .snd .snd .snd .fst (value-initial .fst)))
  where
  D = Cⱽ .fst .fst .ChosenReindCategoryᴰ.Cᴰ
  value-initial = C .snd .snd .snd .fst
AddCBPVCatⱽ→ᴰ {C = C} Cⱽ .snd .snd .snd .snd .fst
  A₁ A₂ A₁ᴰ A₂ᴰ =
  BinProductⱽ+π*→ⱽᴰ (D ^opᴰᴰ) bcp A₁ᴰ A₂ᴰ σ₁!A₁ᴰ σ₂!A₂ᴰ
    (BinProductⱽ^opᴰ→^opᴰᴰ D
      (Cⱽ .snd .snd .snd .snd .snd .fst (σ₁!A₁ᴰ .fst) (σ₂!A₂ᴰ .fst)))
  where
  D = Cⱽ .fst .fst .ChosenReindCategoryᴰ.Cᴰ
  bcp = C .snd .snd .snd .snd .fst A₁ A₂
  module bcp = BinProductⱽNotation ((C .fst .fst) ^opᴰ) bcp
  σ₁!A₁ᴰ = CartesianLift^opᴰ→^opᴰᴰ D
    (Cⱽ .snd .snd .snd .snd .snd .snd .fst bcp.π₁ A₁ᴰ)
  σ₂!A₂ᴰ = CartesianLift^opᴰ→^opᴰᴰ D
    (Cⱽ .snd .snd .snd .snd .snd .snd .fst bcp.π₂ A₂ᴰ)
AddCBPVCatⱽ→ᴰ {C = C} Cⱽ .snd .snd .snd .snd .snd .fst =
  Terminalⱽ→ⱽᴰ D computation-terminal
    (Cⱽ .snd .snd .snd .snd .snd .snd .snd .fst
      (computation-terminal .fst))
  where
  D = Cⱽ .fst .fst .ChosenReindCategoryᴰ.Cᴰ
  computation-terminal = C .snd .snd .snd .snd .snd .fst
AddCBPVCatⱽ→ᴰ {C = C} Cⱽ .snd .snd .snd .snd .snd .snd
  B₁ B₂ B₁ᴰ B₂ᴰ =
  BinProductⱽ+π*→ⱽᴰ D bp B₁ᴰ B₂ᴰ π₁*B₁ᴰ π₂*B₂ᴰ
    (Cⱽ .snd .snd .snd .snd .snd .snd .snd .snd .fst
      (π₁*B₁ᴰ .fst) (π₂*B₂ᴰ .fst))
  where
  D = Cⱽ .fst .fst .ChosenReindCategoryᴰ.Cᴰ
  bp = C .snd .snd .snd .snd .snd .snd B₁ B₂
  module bp = BinProductⱽNotation (C .fst .fst) bp
  π₁*B₁ᴰ = Cⱽ .snd .snd .snd .snd .snd .snd .snd .snd .snd
    bp.π₁ B₁ᴰ
  π₂*B₂ᴰ = Cⱽ .snd .snd .snd .snd .snd .snd .snd .snd .snd
    bp.π₂ B₂ᴰ

module _ {C : AddCBPVCat ℓ ℓ'}
  (Cⱽ : AddCBPVCatⱽ (C .fst .fst) ℓᴰ ℓᴰ')
  {A₁ A₂ : ValueOb (C .fst .fst)}
  (A₁ᴰ : Categoryᴰ.ob[_] (Cⱽ .fst .fst .ChosenReindCategoryᴰ.Cᴰ) (𝒱 , A₁))
  (A₂ᴰ : Categoryᴰ.ob[_] (Cⱽ .fst .fst .ChosenReindCategoryᴰ.Cᴰ) (𝒱 , A₂)) where
  private
    D = Cⱽ .fst .fst .ChosenReindCategoryᴰ.Cᴰ
    module Dop = Fibers (D ^opᴰᴰ)
    module DA = AddCBPVCatᴰNotation C (AddCBPVCatⱽ→ᴰ Cⱽ)
    bcp = C .snd .snd .snd .snd .fst A₁ A₂
    module bcp = BinProductⱽNotation ((C .fst .fst) ^opᴰ) bcp
    σ₁! = CartesianLift^opᴰ→^opᴰᴰ D
      (Cⱽ .snd .snd .snd .snd .snd .snd .fst bcp.π₁ A₁ᴰ)
    σ₂! = CartesianLift^opᴰ→^opᴰᴰ D
      (Cⱽ .snd .snd .snd .snd .snd .snd .fst bcp.π₂ A₂ᴰ)
    sumⱽ = BinProductⱽ^opᴰ→^opᴰᴰ D
      (Cⱽ .snd .snd .snd .snd .snd .fst (σ₁! .fst) (σ₂! .fst))

  opaque
    AddCBPVCatⱽ→ᴰ-σ₁ : DA.value-σᴰ₁ A₁ᴰ A₂ᴰ Dop.∫≡
      (BinProductⱽNotation.π₁ (D ^opᴰᴰ) sumⱽ Dop.⋆ᴰ
        CartesianLiftNotation.πⱽ (D ^opᴰᴰ) σ₁!)
    AddCBPVCatⱽ→ᴰ-σ₁ = sym (BinProductⱽ+π*→ⱽᴰ-π₁
      {C = KIND ^op} {Cᴰ = (C .fst .fst) ^opᴰ} (D ^opᴰᴰ)
      {x = 𝒱} {Aᴰ = A₁} {Bᴰ = A₂} bcp A₁ᴰ A₂ᴰ σ₁! σ₂! sumⱽ)

    AddCBPVCatⱽ→ᴰ-σ₂ : DA.value-σᴰ₂ A₁ᴰ A₂ᴰ Dop.∫≡
      (BinProductⱽNotation.π₂ (D ^opᴰᴰ) sumⱽ Dop.⋆ᴰ
        CartesianLiftNotation.πⱽ (D ^opᴰᴰ) σ₂!)
    AddCBPVCatⱽ→ᴰ-σ₂ = sym (BinProductⱽ+π*→ⱽᴰ-π₂
      {C = KIND ^op} {Cᴰ = (C .fst .fst) ^opᴰ} (D ^opᴰᴰ)
      {x = 𝒱} {Aᴰ = A₁} {Bᴰ = A₂} bcp A₁ᴰ A₂ᴰ σ₁! σ₂! sumⱽ)

module _
  {C : CBPVCat ℓ ℓ'} {D : CBPVCat ℓ'' ℓᴰ}
  (Dⱽ : AddCBPVCatⱽ D ℓᴰᴰ ℓᴰᴰ')
  (F : Functorⱽ C D)
  where
  private
    module F = Functorᴰ F
    Dᴰ = Dⱽ .fst .fst .ChosenReindCategoryᴰ.Cᴰ
    G = ∫F F

  reindexValueInitialⱽ : ValueInitialsⱽ (reindex Dᴰ G)
  reindexValueInitialⱽ A =
    reindexInitialⱽ G (𝒱 , A) (Dⱽ .snd .snd .snd .snd .fst (F.F-obᴰ A))

  reindexValueBinCoProductⱽ : ValueBinCoProductsⱽ (reindex Dᴰ G)
  reindexValueBinCoProductⱽ A₁ᴰ A₂ᴰ =
    reindexBinCoProductⱽ G A₁ᴰ A₂ᴰ
      (Dⱽ .snd .snd .snd .snd .snd .fst A₁ᴰ A₂ᴰ)

  reindexValueOpcartesianLifts :
    hasVerticalOpcartesianLiftsAt (reindex Dᴰ G) 𝒱
  reindexValueOpcartesianLifts f Aᴰ =
    reindexOpcartesianLift G (_ , f) Aᴰ
      (Dⱽ .snd .snd .snd .snd .snd .snd .fst (F.F-homᴰ f) Aᴰ)

  AddCBPVCatⱽReindex : AddCBPVCatⱽ C ℓᴰᴰ ℓᴰᴰ'
  AddCBPVCatⱽReindex .fst = MultCBPVCatⱽReindex (Dⱽ .fst) F
  AddCBPVCatⱽReindex .snd .fst A =
    reindexTerminalⱽ G (𝒱 , A) (Dⱽ .snd .fst (F.F-obᴰ A))
  AddCBPVCatⱽReindex .snd .snd .fst A₁ᴰ A₂ᴰ =
    reindexBinProductⱽ G A₁ᴰ A₂ᴰ (Dⱽ .snd .snd .fst A₁ᴰ A₂ᴰ)
  AddCBPVCatⱽReindex .snd .snd .snd .fst f Bᴰ =
    reindexCartesianLift Dᴰ G (_ , f) Bᴰ
      (Dⱽ .snd .snd .snd .fst (F.F-homᴰ f) Bᴰ)
  AddCBPVCatⱽReindex .snd .snd .snd .snd .fst = reindexValueInitialⱽ
  AddCBPVCatⱽReindex .snd .snd .snd .snd .snd .fst = reindexValueBinCoProductⱽ
  AddCBPVCatⱽReindex .snd .snd .snd .snd .snd .snd .fst =
    reindexValueOpcartesianLifts
  AddCBPVCatⱽReindex .snd .snd .snd .snd .snd .snd .snd .fst B =
    reindexTerminalⱽ G (𝒞 , B)
      (Dⱽ .snd .snd .snd .snd .snd .snd .snd .fst (F.F-obᴰ B))
  AddCBPVCatⱽReindex .snd .snd .snd .snd .snd .snd .snd .snd .fst B₁ᴰ B₂ᴰ =
    reindexBinProductⱽ G B₁ᴰ B₂ᴰ
      (Dⱽ .snd .snd .snd .snd .snd .snd .snd .snd .fst B₁ᴰ B₂ᴰ)
  AddCBPVCatⱽReindex .snd .snd .snd .snd .snd .snd .snd .snd .snd f Bᴰ =
    reindexCartesianLift Dᴰ G (_ , f) Bᴰ
      (Dⱽ .snd .snd .snd .snd .snd .snd .snd .snd .snd (F.F-homᴰ f) Bᴰ)

module _ {C : AddCBPVCat ℓ ℓ'}
  (Cⱽ : AddCBPVCatⱽ (C .fst .fst) ℓᴰ ℓᴰ')
  where
  private
    D = Cⱽ .fst .fst
    module D = ChosenReindNotation D

  AddCBPVCatⱽ→ᴰChosenReind : AddCBPVCatᴰ C ℓᴰ ℓᴰ'
  AddCBPVCatⱽ→ᴰChosenReind .fst = MultCBPVCatⱽ→ᴰChosenReind (Cⱽ .fst)
  AddCBPVCatⱽ→ᴰChosenReind .snd .fst = AddCBPVCatⱽ→ᴰ {C = C} Cⱽ .snd .fst
  AddCBPVCatⱽ→ᴰChosenReind .snd .snd .fst A₁ A₂ A₁ᴰ A₂ᴰ =
    BinProductⱽ+π*→ⱽᴰChosenReind D bp A₁ᴰ A₂ᴰ π₁*A₁ᴰ π₂*A₂ᴰ
      (Cⱽ .snd .snd .fst (π₁*A₁ᴰ .fst) (π₂*A₂ᴰ .fst))
    where
    bp = C .snd .snd .fst A₁ A₂
    module bp = BinProductⱽNotation (C .fst .fst) bp
    π₁*A₁ᴰ = Cⱽ .snd .snd .snd .fst bp.π₁ A₁ᴰ
    π₂*A₂ᴰ = Cⱽ .snd .snd .snd .fst bp.π₂ A₂ᴰ
  AddCBPVCatⱽ→ᴰChosenReind .snd .snd .snd .fst =
    AddCBPVCatⱽ→ᴰ {C = C} Cⱽ .snd .snd .snd .fst
  AddCBPVCatⱽ→ᴰChosenReind .snd .snd .snd .snd .fst A₁ A₂ A₁ᴰ A₂ᴰ =
    BinProductⱽ+π*→ⱽᴰChosenReind (ChosenReind^opᴰᴰ D)
      bcp A₁ᴰ A₂ᴰ σ₁!A₁ᴰ σ₂!A₂ᴰ
      (BinProductⱽ^opᴰ→^opᴰᴰ D.Cᴰ
        (Cⱽ .snd .snd .snd .snd .snd .fst (σ₁!A₁ᴰ .fst) (σ₂!A₂ᴰ .fst)))
    where
    bcp = C .snd .snd .snd .snd .fst A₁ A₂
    module bcp = BinProductⱽNotation ((C .fst .fst) ^opᴰ) bcp
    σ₁!A₁ᴰ = CartesianLift^opᴰ→^opᴰᴰ D.Cᴰ
      (Cⱽ .snd .snd .snd .snd .snd .snd .fst bcp.π₁ A₁ᴰ)
    σ₂!A₂ᴰ = CartesianLift^opᴰ→^opᴰᴰ D.Cᴰ
      (Cⱽ .snd .snd .snd .snd .snd .snd .fst bcp.π₂ A₂ᴰ)
  AddCBPVCatⱽ→ᴰChosenReind .snd .snd .snd .snd .snd .fst =
    AddCBPVCatⱽ→ᴰ {C = C} Cⱽ .snd .snd .snd .snd .snd .fst
  AddCBPVCatⱽ→ᴰChosenReind .snd .snd .snd .snd .snd .snd B₁ B₂ B₁ᴰ B₂ᴰ =
    BinProductⱽ+π*→ⱽᴰChosenReind D bp B₁ᴰ B₂ᴰ π₁*B₁ᴰ π₂*B₂ᴰ
      (Cⱽ .snd .snd .snd .snd .snd .snd .snd .snd .fst
        (π₁*B₁ᴰ .fst) (π₂*B₂ᴰ .fst))
    where
    bp = C .snd .snd .snd .snd .snd .snd B₁ B₂
    module bp = BinProductⱽNotation (C .fst .fst) bp
    π₁*B₁ᴰ = Cⱽ .snd .snd .snd .snd .snd .snd .snd .snd .snd
      bp.π₁ B₁ᴰ
    π₂*B₂ᴰ = Cⱽ .snd .snd .snd .snd .snd .snd .snd .snd .snd
      bp.π₂ B₂ᴰ

  module _ {A₁ A₂ : ValueOb (C .fst .fst)}
    (A₁ᴰ : Categoryᴰ.ob[_] D.Cᴰ (𝒱 , A₁))
    (A₂ᴰ : Categoryᴰ.ob[_] D.Cᴰ (𝒱 , A₂)) where
    private
      module Dop = Fibers (D.Cᴰ ^opᴰᴰ)
      module DA = AddCBPVCatᴰNotation C AddCBPVCatⱽ→ᴰChosenReind
      bcp = C .snd .snd .snd .snd .fst A₁ A₂
      module bcp = BinProductⱽNotation ((C .fst .fst) ^opᴰ) bcp
      σ₁! = CartesianLift^opᴰ→^opᴰᴰ D.Cᴰ
        (Cⱽ .snd .snd .snd .snd .snd .snd .fst bcp.π₁ A₁ᴰ)
      σ₂! = CartesianLift^opᴰ→^opᴰᴰ D.Cᴰ
        (Cⱽ .snd .snd .snd .snd .snd .snd .fst bcp.π₂ A₂ᴰ)
      sumⱽ = BinProductⱽ^opᴰ→^opᴰᴰ D.Cᴰ
        (Cⱽ .snd .snd .snd .snd .snd .fst (σ₁! .fst) (σ₂! .fst))

    opaque
      AddCBPVCatⱽ→ᴰChosenReind-σ₁ : DA.value-σᴰ₁ A₁ᴰ A₂ᴰ Dop.∫≡
        (BinProductⱽNotation.π₁ (D.Cᴰ ^opᴰᴰ) sumⱽ Dop.⋆ᴰ
          CartesianLiftNotation.πⱽ (D.Cᴰ ^opᴰᴰ) σ₁!)
      AddCBPVCatⱽ→ᴰChosenReind-σ₁ = sym (BinProductⱽ+π*→ⱽᴰChosenReind-π₁
        {C = KIND ^op} {Cᴰ = (C .fst .fst) ^opᴰ} (ChosenReind^opᴰᴰ D)
        {x = 𝒱} {Aᴰ = A₁} {Bᴰ = A₂} bcp A₁ᴰ A₂ᴰ σ₁! σ₂! sumⱽ)

      AddCBPVCatⱽ→ᴰChosenReind-σ₂ : DA.value-σᴰ₂ A₁ᴰ A₂ᴰ Dop.∫≡
        (BinProductⱽNotation.π₂ (D.Cᴰ ^opᴰᴰ) sumⱽ Dop.⋆ᴰ
          CartesianLiftNotation.πⱽ (D.Cᴰ ^opᴰᴰ) σ₂!)
      AddCBPVCatⱽ→ᴰChosenReind-σ₂ = sym (BinProductⱽ+π*→ⱽᴰChosenReind-π₂
        {C = KIND ^op} {Cᴰ = (C .fst .fst) ^opᴰ} (ChosenReind^opᴰᴰ D)
        {x = 𝒱} {Aᴰ = A₁} {Bᴰ = A₂} bcp A₁ᴰ A₂ᴰ σ₁! σ₂! sumⱽ)

module _
  {C : CBPVCat ℓ ℓ'} {D : CBPVCat ℓ'' ℓᴰ}
  (Dⱽ : AddCBPVCatⱽ D ℓᴰᴰ ℓᴰᴰ')
  (F : Functorⱽ C D)
  where
  private
    module F = Functorᴰ F
    Dᴰ = Dⱽ .fst .fst
    module Dᴰ = ChosenReindNotation Dᴰ
    G = ∫F F
    module F*Dᴰ = ChosenReindNotation (reindexChosenReind Dᴰ G)

    G-op : Functor ((∫C C) ^op) ((∫C D) ^op)
    G-op .F-ob = G .F-ob
    G-op .F-hom = G .F-hom
    G-op .F-id = G .F-id
    G-op .F-seq f g = G .F-seq g f

  reindexValueInitialⱽChosenReind :
    ValueInitialsⱽ F*Dᴰ.Cᴰ
  reindexValueInitialⱽChosenReind A =
    init' .fst ,
    pshiso
      (pshhom
        (λ x → init' .snd .PshIso.trans .PshHom.N-ob x)
        (λ _ _ _ _ → refl))
      (init' .snd .PshIso.nIso)
    where
    init' = reindexTerminalⱽChosenReind (ChosenReind^op Dᴰ) G-op (𝒱 , A)
      (Dⱽ .snd .snd .snd .snd .fst (F.F-obᴰ A))

  reindexValueBinCoProductⱽChosenReind :
    ValueBinCoProductsⱽ F*Dᴰ.Cᴰ
  reindexValueBinCoProductⱽChosenReind A₁ᴰ A₂ᴰ =
    bcp' .fst ,
    pshiso
      (pshhom
        (λ x → bcp' .snd .PshIso.trans .PshHom.N-ob x)
        (λ x y f p → bcp' .snd .PshIso.trans .PshHom.N-hom x y f p))
      (bcp' .snd .PshIso.nIso)
    where
    bcp' = reindexBinProductⱽChosenReind (ChosenReind^op Dᴰ) G-op A₁ᴰ A₂ᴰ
      (Dⱽ .snd .snd .snd .snd .snd .fst A₁ᴰ A₂ᴰ)

  reindexValueOpcartesianLiftsChosenReind :
    hasVerticalOpcartesianLiftsAt F*Dᴰ.Cᴰ 𝒱
  reindexValueOpcartesianLiftsChosenReind f Aᴰ =
    lift' .fst ,
    pshiso
      (pshhom
        (λ x → lift' .snd .PshIso.trans .PshHom.N-ob x)
        (λ x y g p → lift' .snd .PshIso.trans .PshHom.N-hom x y g p))
      (lift' .snd .PshIso.nIso)
    where
    lift' = reindexCartesianLiftChosenReind (ChosenReind^op Dᴰ) G-op (_ , f) Aᴰ
      (Dⱽ .snd .snd .snd .snd .snd .snd .fst (F.F-homᴰ f) Aᴰ)

  private
    module Dop = Fibers (Dᴰ.Cᴰ ^opᴰ)
    module CRop = ChosenReindNotation (ChosenReind^op Dᴰ)

  reindexValueBinCoProductⱽChosenReind-σ₁ : ∀ {A}
    (A₁ᴰ A₂ᴰ : Categoryᴰ.ob[_] Dᴰ.Cᴰ (𝒱 , F.F-obᴰ A))
    → BinProductⱽNotation.π₁ (F*Dᴰ.Cᴰ ^opᴰ)
        (reindexValueBinCoProductⱽChosenReind A₁ᴰ A₂ᴰ)
      Dop.∫≡ BinProductⱽNotation.π₁ (Dᴰ.Cᴰ ^opᴰ)
        (Dⱽ .snd .snd .snd .snd .snd .fst A₁ᴰ A₂ᴰ)
  reindexValueBinCoProductⱽChosenReind-σ₁ {A} A₁ᴰ A₂ᴰ =
    cong toσ₁ (congN-obⱽ (bcp .snd .PshIso.trans) (CRop.reind-∫≡ _ _))
    where
    bcp = Dⱽ .snd .snd .snd .snd .snd .fst A₁ᴰ A₂ᴰ
    toσ₁ : (Σ[ f ∈ ∫C D [ G ⟅ 𝒱 , A ⟆ , G ⟅ 𝒱 , A ⟆ ] ]
      (Dᴰ.Cᴰ [ f ][ A₁ᴰ , bcp .fst ]) × (Dᴰ.Cᴰ [ f ][ A₂ᴰ , bcp .fst ]))
      → Dop.Hom[ (G ⟅ 𝒱 , A ⟆ , bcp .fst) , (G ⟅ 𝒱 , A ⟆ , A₁ᴰ) ]
    toσ₁ (f , a , b) = f , a

  reindexValueBinCoProductⱽChosenReind-σ₂ : ∀ {A}
    (A₁ᴰ A₂ᴰ : Categoryᴰ.ob[_] Dᴰ.Cᴰ (𝒱 , F.F-obᴰ A))
    → BinProductⱽNotation.π₂ (F*Dᴰ.Cᴰ ^opᴰ)
        (reindexValueBinCoProductⱽChosenReind A₁ᴰ A₂ᴰ)
      Dop.∫≡ BinProductⱽNotation.π₂ (Dᴰ.Cᴰ ^opᴰ)
        (Dⱽ .snd .snd .snd .snd .snd .fst A₁ᴰ A₂ᴰ)
  reindexValueBinCoProductⱽChosenReind-σ₂ {A} A₁ᴰ A₂ᴰ =
    cong toσ₂ (congN-obⱽ (bcp .snd .PshIso.trans) (CRop.reind-∫≡ _ _))
    where
    bcp = Dⱽ .snd .snd .snd .snd .snd .fst A₁ᴰ A₂ᴰ
    toσ₂ : (Σ[ f ∈ ∫C D [ G ⟅ 𝒱 , A ⟆ , G ⟅ 𝒱 , A ⟆ ] ]
      (Dᴰ.Cᴰ [ f ][ A₁ᴰ , bcp .fst ]) × (Dᴰ.Cᴰ [ f ][ A₂ᴰ , bcp .fst ]))
      → Dop.Hom[ (G ⟅ 𝒱 , A ⟆ , bcp .fst) , (G ⟅ 𝒱 , A ⟆ , A₂ᴰ) ]
    toσ₂ (f , a , b) = f , b

  reindexValueOpcartesianLiftsChosenReind-πⱽ : ∀ {A A'}
    (f : C [ Category.id KIND ][ A , A' ])
    (Aᴰ : Categoryᴰ.ob[_] Dᴰ.Cᴰ (𝒱 , F.F-obᴰ A))
    → CartesianLiftNotation.πⱽ (F*Dᴰ.Cᴰ ^opᴰ)
        (reindexValueOpcartesianLiftsChosenReind f Aᴰ)
      Dop.∫≡ CartesianLiftNotation.πⱽ (Dᴰ.Cᴰ ^opᴰ)
        (Dⱽ .snd .snd .snd .snd .snd .snd .fst (F.F-homᴰ f) Aᴰ)
  reindexValueOpcartesianLiftsChosenReind-πⱽ f Aᴰ =
    CRop.reind-∫≡ _ _
    ∙ CartesianLiftNotation.⟨_⟩⋆πⱽ (Dᴰ.Cᴰ ^opᴰ)
        (Dⱽ .snd .snd .snd .snd .snd .snd .fst (F.F-homᴰ f) Aᴰ)
        (CRop.reind-∫≡ _ _)

  AddCBPVCatⱽReindexChosenReind : AddCBPVCatⱽ C ℓᴰᴰ ℓᴰᴰ'
  AddCBPVCatⱽReindexChosenReind .fst = MultCBPVCatⱽReindexChosenReind (Dⱽ .fst)
    F
  AddCBPVCatⱽReindexChosenReind .snd .fst A =
    reindexTerminalⱽChosenReind Dᴰ G (𝒱 , A) (Dⱽ .snd .fst (F.F-obᴰ A))
  AddCBPVCatⱽReindexChosenReind .snd .snd .fst A₁ᴰ A₂ᴰ =
    reindexBinProductⱽChosenReind Dᴰ G A₁ᴰ A₂ᴰ (Dⱽ .snd .snd .fst A₁ᴰ A₂ᴰ)
  AddCBPVCatⱽReindexChosenReind .snd .snd .snd .fst f Bᴰ =
    reindexCartesianLiftChosenReind Dᴰ G (_ , f) Bᴰ
      (Dⱽ .snd .snd .snd .fst (F.F-homᴰ f) Bᴰ)
  AddCBPVCatⱽReindexChosenReind .snd .snd .snd .snd .fst =
    reindexValueInitialⱽChosenReind
  AddCBPVCatⱽReindexChosenReind .snd .snd .snd .snd .snd .fst =
    reindexValueBinCoProductⱽChosenReind
  AddCBPVCatⱽReindexChosenReind .snd .snd .snd .snd .snd .snd .fst =
    reindexValueOpcartesianLiftsChosenReind
  AddCBPVCatⱽReindexChosenReind .snd .snd .snd .snd .snd .snd .snd .fst B =
    reindexTerminalⱽChosenReind Dᴰ G (𝒞 , B)
      (Dⱽ .snd .snd .snd .snd .snd .snd .snd .fst (F.F-obᴰ B))
  AddCBPVCatⱽReindexChosenReind
    .snd .snd .snd .snd .snd .snd .snd .snd .fst B₁ᴰ B₂ᴰ =
    reindexBinProductⱽChosenReind Dᴰ G B₁ᴰ B₂ᴰ
      (Dⱽ .snd .snd .snd .snd .snd .snd .snd .snd .fst B₁ᴰ B₂ᴰ)
  AddCBPVCatⱽReindexChosenReind
    .snd .snd .snd .snd .snd .snd .snd .snd .snd f Bᴰ =
    reindexCartesianLiftChosenReind Dᴰ G (_ , f) Bᴰ
      (Dⱽ .snd .snd .snd .snd .snd .snd .snd .snd .snd (F.F-homᴰ f) Bᴰ)
