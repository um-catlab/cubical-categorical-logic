-- Additive structure for unary CBPV categories: finite value (co)products
-- and finite computation products. Nothing here assumes U or F types.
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
    (EqPsh.UnitⱽPsh C (KIND [-, k ]))

  EqInitialⱽ : (k : Kind) → Type _
  EqInitialⱽ k = EqPsh.Reprⱽ
    (EqPsh.UnitⱽPsh (C ^opᴰ) ((KIND ^op) [-, k ]))

  EqBinProductⱽ : ∀ {k} (A₁ A₂ : C.ob[ k ]) → Type _
  EqBinProductⱽ A₁ A₂ = EqPsh.Reprⱽ
    ((EqPsh._[-][-,_] C A₁) EqPsh.×ⱽPsh (EqPsh._[-][-,_] C A₂))

  EqBinCoProductⱽ : ∀ {k} (A₁ A₂ : C.ob[ k ]) → Type _
  EqBinCoProductⱽ A₁ A₂ = EqPsh.Reprⱽ
    ((EqPsh._[-][-,_] (C ^opᴰ) A₁) EqPsh.×ⱽPsh
     (EqPsh._[-][-,_] (C ^opᴰ) A₂))

  hasAdd : Type _
  hasAdd =
      Terminalⱽ (TransportReind C) 𝒱
    × (∀ (A₁ A₂ : C.ob[ 𝒱 ]) → BinProductⱽ (TransportReind C) A₁ A₂)
    × Initialⱽ (TransportReind C) 𝒱
    × (∀ (A₁ A₂ : C.ob[ 𝒱 ]) → BinCoProductⱽ (TransportReind C) A₁ A₂)
    × Terminalⱽ (TransportReind C) 𝒞
    × (∀ (B₁ B₂ : C.ob[ 𝒞 ]) → BinProductⱽ (TransportReind C) B₁ B₂)

  hasAddEq : Type _
  hasAddEq =
      EqTerminalⱽ 𝒱
    × (∀ (A₁ A₂ : C.ob[ 𝒱 ]) → EqBinProductⱽ A₁ A₂)
    × EqInitialⱽ 𝒱
    × (∀ (A₁ A₂ : C.ob[ 𝒱 ]) → EqBinCoProductⱽ A₁ A₂)
    × EqTerminalⱽ 𝒞
    × (∀ (B₁ B₂ : C.ob[ 𝒞 ]) → EqBinProductⱽ B₁ B₂)

  hasAddEq→hasAdd : hasAddEq → hasAdd
  hasAddEq→hasAdd add .fst =
    EqTerminalⱽ→Terminalⱽ KINDAssoc C (add .fst)
  hasAddEq→hasAdd add .snd .fst A₁ A₂ =
    EqBinProductⱽ→BinProductⱽ KINDAssoc C (add .snd .fst A₁ A₂)
  hasAddEq→hasAdd add .snd .snd .fst =
    TransportReind^op→ChosenReind^op C
      (EqTerminalⱽ→Terminalⱽ KIND^opAssoc (C ^opᴰ) (add .snd .snd .fst))
  hasAddEq→hasAdd add .snd .snd .snd .fst A₁ A₂ =
    BinProductⱽTransportReind^op→ChosenReind^op C
      (EqBinProductⱽ→BinProductⱽ KIND^opAssoc (C ^opᴰ)
        (add .snd .snd .snd .fst A₁ A₂))
  hasAddEq→hasAdd add .snd .snd .snd .snd .fst =
    EqTerminalⱽ→Terminalⱽ KINDAssoc C (add .snd .snd .snd .snd .fst)
  hasAddEq→hasAdd add .snd .snd .snd .snd .snd B₁ B₂ =
    EqBinProductⱽ→BinProductⱽ KINDAssoc C
      (add .snd .snd .snd .snd .snd B₁ B₂)

module _ {C : CBPVCat ℓ ℓ'} (Cᴰ : CBPVCatᴰ C ℓᴰ ℓᴰ') where
  private
    module C = Categoryᴰ C
    module Cᴰ = ChosenReindNotation Cᴰ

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
    → CartesianLift (ChosenReind^op Cᴰ) (_ , f) Aᴰ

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

  hasAddⱽ : Type _
  hasAddⱽ =
      ValueTerminalsⱽ
    × ValueBinProductsⱽ
    × hasVerticalCartesianLiftsAt 𝒱
    × ValueInitialsⱽ
    × ValueBinCoProductsⱽ
    × hasVerticalOpcartesianLiftsAt 𝒱
    × ComputationTerminalsⱽ
    × ComputationBinProductsⱽ
    × hasVerticalCartesianLiftsAt 𝒞

  hasAddᴰ : hasAdd C → Type _
  hasAddᴰ add =
      Terminalⱽᴰ Cᴰ (add .fst)
    × (∀ A₁ A₂ (A₁ᴰ : Cᴰ.ob[ 𝒱 , A₁ ]) (A₂ᴰ : Cᴰ.ob[ 𝒱 , A₂ ])
        → BinProductⱽᴰ Cᴰ (add .snd .fst A₁ A₂) A₁ᴰ A₂ᴰ)
    × Initialⱽᴰ Cᴰ (add .snd .snd .fst)
    × (∀ A₁ A₂ (A₁ᴰ : Cᴰ.ob[ 𝒱 , A₁ ]) (A₂ᴰ : Cᴰ.ob[ 𝒱 , A₂ ])
        → BinCoProductⱽᴰ Cᴰ (add .snd .snd .snd .fst A₁ A₂) A₁ᴰ A₂ᴰ)
    × Terminalⱽᴰ Cᴰ (add .snd .snd .snd .snd .fst)
    × (∀ B₁ B₂ (B₁ᴰ : Cᴰ.ob[ 𝒞 , B₁ ]) (B₂ᴰ : Cᴰ.ob[ 𝒞 , B₂ ])
        → BinProductⱽᴰ Cᴰ (add .snd .snd .snd .snd .snd B₁ B₂) B₁ᴰ B₂ᴰ)

module hasAddᴰNotation {C : CBPVCat ℓ ℓ'} (Dᴰ : CBPVCatᴰ C ℓᴰ ℓᴰ')
  (add : hasAdd C) (addᴰ : hasAddᴰ Dᴰ add) where

  open TerminalⱽᴰNotation Dᴰ (add .fst) (addᴰ .fst) public renaming
    (vertexᴰ to value-terminal-obᴰ ; !ⱽᴰ to value-terminal-introᴰ ;
     !ηⱽᴰ to value-terminal-ηᴰ ; !ηⱽᴰ-on to value-terminal-ηᴰ-on)

  module _ {A₁ A₂}
    (A₁ᴰ : Categoryᴰ.ob[_] (Dᴰ .ChosenReindCategoryᴰ.Cᴰ) (𝒱 , A₁))
    (A₂ᴰ : Categoryᴰ.ob[_] (Dᴰ .ChosenReindCategoryᴰ.Cᴰ) (𝒱 , A₂)) where
    open BinProductⱽᴰNotation Dᴰ (add .snd .fst A₁ A₂)
      (addᴰ .snd .fst A₁ A₂ A₁ᴰ A₂ᴰ) public renaming
      (vertexᴰ to value-product-obᴰ ; πᴰ₁ to value-πᴰ₁ ; πᴰ₂ to value-πᴰ₂ ;
       _,ⱽᴰ_ to value-pairᴰ ; ×βⱽᴰ₁ to value-×βᴰ₁ ;
       ×βⱽᴰ₂ to value-×βᴰ₂ ; ×ηⱽᴰ to value-×ηᴰ ;
       ×βⱽᴰ₁-on to value-×βᴰ₁-on ; ×βⱽᴰ₂-on to value-×βᴰ₂-on ;
       ×ηⱽᴰ-on to value-×ηᴰ-on)

  open InitialⱽᴰNotation Dᴰ (add .snd .snd .fst)
    (addᴰ .snd .snd .fst) public renaming
    (vertexᴰ to value-initial-obᴰ ; ¡ⱽᴰ to value-initial-elimᴰ ;
     ¡ηⱽᴰ to value-initial-ηᴰ ; ¡ηⱽᴰ-on to value-initial-ηᴰ-on)

  module _ {A₁ A₂}
    (A₁ᴰ : Categoryᴰ.ob[_] (Dᴰ .ChosenReindCategoryᴰ.Cᴰ) (𝒱 , A₁))
    (A₂ᴰ : Categoryᴰ.ob[_] (Dᴰ .ChosenReindCategoryᴰ.Cᴰ) (𝒱 , A₂)) where
    open BinCoProductⱽᴰNotation Dᴰ (add .snd .snd .snd .fst A₁ A₂)
      (addᴰ .snd .snd .snd .fst A₁ A₂ A₁ᴰ A₂ᴰ) public renaming
      (vertexᴰ to value-coproduct-obᴰ ; σᴰ₁ to value-σᴰ₁ ; σᴰ₂ to value-σᴰ₂ ;
       [_,ⱽᴰ_] to value-copairᴰ ; +βⱽᴰ₁ to value-+βᴰ₁ ;
       +βⱽᴰ₂ to value-+βᴰ₂ ; +ηⱽᴰ to value-+ηᴰ ;
       +βⱽᴰ₁-on to value-+βᴰ₁-on ; +βⱽᴰ₂-on to value-+βᴰ₂-on ;
       +ηⱽᴰ-on to value-+ηᴰ-on)

  open TerminalⱽᴰNotation Dᴰ (add .snd .snd .snd .snd .fst)
    (addᴰ .snd .snd .snd .snd .fst) public renaming
    (vertexᴰ to computation-terminal-obᴰ ; !ⱽᴰ to computation-terminal-introᴰ ;
     !ηⱽᴰ to computation-terminal-ηᴰ ;
     !ηⱽᴰ-on to computation-terminal-ηᴰ-on)

  module _ {B₁ B₂}
    (B₁ᴰ : Categoryᴰ.ob[_] (Dᴰ .ChosenReindCategoryᴰ.Cᴰ) (𝒞 , B₁))
    (B₂ᴰ : Categoryᴰ.ob[_] (Dᴰ .ChosenReindCategoryᴰ.Cᴰ) (𝒞 , B₂)) where
    open BinProductⱽᴰNotation Dᴰ (add .snd .snd .snd .snd .snd B₁ B₂)
      (addᴰ .snd .snd .snd .snd .snd B₁ B₂ B₁ᴰ B₂ᴰ) public renaming
      (vertexᴰ to computation-product-obᴰ ; πᴰ₁ to computation-πᴰ₁ ;
       πᴰ₂ to computation-πᴰ₂ ; _,ⱽᴰ_ to computation-pairᴰ ;
       ×βⱽᴰ₁ to computation-×βᴰ₁ ; ×βⱽᴰ₂ to computation-×βᴰ₂ ;
       ×ηⱽᴰ to computation-×ηᴰ ;
       ×βⱽᴰ₁-on to computation-×βᴰ₁-on ;
       ×βⱽᴰ₂-on to computation-×βᴰ₂-on ;
       ×ηⱽᴰ-on to computation-×ηᴰ-on)

module _ {C : CBPVCat ℓ ℓ'} (Cᴰ : ChosenReindCategoryᴰ (∫C C) ℓᴰ ℓᴰ')
  (add : hasAdd C) (addⱽ : hasAddⱽ Cᴰ) where
  private
    module Cᴰ = ChosenReindNotation Cᴰ
  hasAddⱽ→ᴰ : hasAddᴰ Cᴰ add
  hasAddⱽ→ᴰ .fst =
    Terminalⱽ→ⱽᴰ Cᴰ value-terminal
      (addⱽ .fst (value-terminal .fst))
    where
    value-terminal = add .fst
  hasAddⱽ→ᴰ .snd .fst A₁ A₂ A₁ᴰ A₂ᴰ =
    BinProductⱽ+π*→ⱽᴰ (TransportReind C) Cᴰ bp A₁ᴰ A₂ᴰ π₁*A₁ᴰ π₂*A₂ᴰ
      (addⱽ .snd .fst (π₁*A₁ᴰ .fst) (π₂*A₂ᴰ .fst))
    where
    bp = add .snd .fst A₁ A₂
    module bp = BinProductⱽNotation (TransportReind C) bp
    π₁*A₁ᴰ = addⱽ .snd .snd .fst bp.π₁ A₁ᴰ
    π₂*A₂ᴰ = addⱽ .snd .snd .fst bp.π₂ A₂ᴰ
  hasAddⱽ→ᴰ .snd .snd .fst =
    Terminalⱽ→ⱽᴰ (ChosenReind^opᴰᴰ Cᴰ) value-initial
      (Terminalⱽ^opᴰ→^opᴰᴰ Cᴰ
        (addⱽ .snd .snd .snd .fst (value-initial .fst)))
    where
    value-initial = add .snd .snd .fst
  hasAddⱽ→ᴰ .snd .snd .snd .fst
    A₁ A₂ A₁ᴰ A₂ᴰ =
    BinProductⱽ+π*→ⱽᴰ (ChosenReind^op (TransportReind C))
      (ChosenReind^opᴰᴰ Cᴰ) bcp A₁ᴰ A₂ᴰ σ₁!A₁ᴰ σ₂!A₂ᴰ
      (BinProductⱽ^opᴰ→^opᴰᴰ Cᴰ
        (addⱽ .snd .snd .snd .snd .fst (σ₁!A₁ᴰ .fst) (σ₂!A₂ᴰ .fst)))
    where
    bcp = add .snd .snd .snd .fst A₁ A₂
    module bcp = BinProductⱽNotation (ChosenReind^op (TransportReind C)) bcp
    σ₁!A₁ᴰ = CartesianLift^opᴰ→^opᴰᴰ Cᴰ
      (addⱽ .snd .snd .snd .snd .snd .fst bcp.π₁ A₁ᴰ)
    σ₂!A₂ᴰ = CartesianLift^opᴰ→^opᴰᴰ Cᴰ
      (addⱽ .snd .snd .snd .snd .snd .fst bcp.π₂ A₂ᴰ)
  hasAddⱽ→ᴰ .snd .snd .snd .snd .fst =
    Terminalⱽ→ⱽᴰ Cᴰ computation-terminal
      (addⱽ .snd .snd .snd .snd .snd .snd .fst
        (computation-terminal .fst))
    where
    computation-terminal = add .snd .snd .snd .snd .fst
  hasAddⱽ→ᴰ .snd .snd .snd .snd .snd
    B₁ B₂ B₁ᴰ B₂ᴰ =
    BinProductⱽ+π*→ⱽᴰ (TransportReind C) Cᴰ bp B₁ᴰ B₂ᴰ π₁*B₁ᴰ π₂*B₂ᴰ
      (addⱽ .snd .snd .snd .snd .snd .snd .snd .fst
        (π₁*B₁ᴰ .fst) (π₂*B₂ᴰ .fst))
    where
    bp = add .snd .snd .snd .snd .snd B₁ B₂
    module bp = BinProductⱽNotation (TransportReind C) bp
    π₁*B₁ᴰ = addⱽ .snd .snd .snd .snd .snd .snd .snd .snd
      bp.π₁ B₁ᴰ
    π₂*B₂ᴰ = addⱽ .snd .snd .snd .snd .snd .snd .snd .snd
      bp.π₂ B₂ᴰ

  module _
    {A₁ A₂ : ValueOb C}
    (A₁ᴰ : Cᴰ.ob[ 𝒱 , A₁ ])
    (A₂ᴰ : Cᴰ.ob[ 𝒱 , A₂ ]) where
    private
      module Dop = Fibers (Cᴰ.Cᴰ ^opᴰᴰ)
      module DA = hasAddᴰNotation Cᴰ add hasAddⱽ→ᴰ
      bcp = add .snd .snd .snd .fst A₁ A₂
      module bcp = BinProductⱽNotation (ChosenReind^op (TransportReind C)) bcp
      σ₁! = CartesianLift^opᴰ→^opᴰᴰ Cᴰ
        (addⱽ .snd .snd .snd .snd .snd .fst bcp.π₁ A₁ᴰ)
      σ₂! = CartesianLift^opᴰ→^opᴰᴰ Cᴰ
        (addⱽ .snd .snd .snd .snd .snd .fst bcp.π₂ A₂ᴰ)
      sumⱽ = BinProductⱽ^opᴰ→^opᴰᴰ Cᴰ
        (addⱽ .snd .snd .snd .snd .fst (σ₁! .fst) (σ₂! .fst))

    opaque
      hasAddⱽ→ᴰ-σ₁ : DA.value-σᴰ₁ A₁ᴰ A₂ᴰ Dop.∫≡
        (BinProductⱽNotation.π₁ (ChosenReind^opᴰᴰ Cᴰ) sumⱽ Dop.⋆ᴰ
          CartesianLiftNotation.πⱽ (ChosenReind^opᴰᴰ Cᴰ) σ₁!)
      hasAddⱽ→ᴰ-σ₁ = sym (BinProductⱽ+π*→ⱽᴰ-π₁
        (ChosenReind^op (TransportReind C))
          (ChosenReind^opᴰᴰ Cᴰ)
        {x = 𝒱} {Aᴰ = A₁} {Bᴰ = A₂} bcp A₁ᴰ A₂ᴰ σ₁! σ₂! sumⱽ)

      hasAddⱽ→ᴰ-σ₂ : DA.value-σᴰ₂ A₁ᴰ A₂ᴰ Dop.∫≡
        (BinProductⱽNotation.π₂ (ChosenReind^opᴰᴰ Cᴰ) sumⱽ Dop.⋆ᴰ
          CartesianLiftNotation.πⱽ (ChosenReind^opᴰᴰ Cᴰ) σ₂!)
      hasAddⱽ→ᴰ-σ₂ = sym (BinProductⱽ+π*→ⱽᴰ-π₂
        (ChosenReind^op (TransportReind C))
          (ChosenReind^opᴰᴰ Cᴰ)
        {x = 𝒱} {Aᴰ = A₁} {Bᴰ = A₂} bcp A₁ᴰ A₂ᴰ σ₁! σ₂! sumⱽ)

module _
  {C : CBPVCat ℓ ℓ'} {D : CBPVCat ℓ'' ℓᴰ}
  (Dᴰ : ChosenReindCategoryᴰ (∫C D) ℓᴰᴰ ℓᴰᴰ')
  (addⱽ : hasAddⱽ Dᴰ)
  (F : Functorⱽ C D)
  where
  private
    module F = Functorᴰ F
    G = ∫F F

  reindexValueInitialⱽ : ValueInitialsⱽ (reindexChosenReind Dᴰ G)
  reindexValueInitialⱽ A =
    reindexInitialⱽ Dᴰ G (𝒱 , A) (addⱽ .snd .snd .snd .fst (F.F-obᴰ A))

  reindexValueBinCoProductⱽ : ValueBinCoProductsⱽ (reindexChosenReind Dᴰ G)
  reindexValueBinCoProductⱽ A₁ᴰ A₂ᴰ =
    reindexBinCoProductⱽ Dᴰ G A₁ᴰ A₂ᴰ
      (addⱽ .snd .snd .snd .snd .fst A₁ᴰ A₂ᴰ)

  reindexValueOpcartesianLifts :
    hasVerticalOpcartesianLiftsAt (reindexChosenReind Dᴰ G) 𝒱
  reindexValueOpcartesianLifts f Aᴰ =
    reindexOpcartesianLift Dᴰ G (_ , f) Aᴰ
      (addⱽ .snd .snd .snd .snd .snd .fst (F.F-homᴰ f) Aᴰ)

  hasAddⱽReindex : hasAddⱽ (reindexChosenReind Dᴰ G)
  hasAddⱽReindex .fst A =
    reindexTerminalⱽ Dᴰ G (𝒱 , A) (addⱽ .fst (F.F-obᴰ A))
  hasAddⱽReindex .snd .fst A₁ᴰ A₂ᴰ =
    reindexBinProductⱽ Dᴰ G A₁ᴰ A₂ᴰ (addⱽ .snd .fst A₁ᴰ A₂ᴰ)
  hasAddⱽReindex .snd .snd .fst f Bᴰ =
    reindexCartesianLift Dᴰ G (_ , f) Bᴰ
      (addⱽ .snd .snd .fst (F.F-homᴰ f) Bᴰ)
  hasAddⱽReindex .snd .snd .snd .fst = reindexValueInitialⱽ
  hasAddⱽReindex .snd .snd .snd .snd .fst = reindexValueBinCoProductⱽ
  hasAddⱽReindex .snd .snd .snd .snd .snd .fst =
    reindexValueOpcartesianLifts
  hasAddⱽReindex .snd .snd .snd .snd .snd .snd .fst B =
    reindexTerminalⱽ Dᴰ G (𝒞 , B)
      (addⱽ .snd .snd .snd .snd .snd .snd .fst (F.F-obᴰ B))
  hasAddⱽReindex .snd .snd .snd .snd .snd .snd .snd .fst B₁ᴰ B₂ᴰ =
    reindexBinProductⱽ Dᴰ G B₁ᴰ B₂ᴰ
      (addⱽ .snd .snd .snd .snd .snd .snd .snd .fst B₁ᴰ B₂ᴰ)
  hasAddⱽReindex .snd .snd .snd .snd .snd .snd .snd .snd f Bᴰ =
    reindexCartesianLift Dᴰ G (_ , f) Bᴰ
      (addⱽ .snd .snd .snd .snd .snd .snd .snd .snd (F.F-homᴰ f) Bᴰ)
