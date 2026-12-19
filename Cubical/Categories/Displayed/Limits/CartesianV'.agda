{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Limits.CartesianV' where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Presheaf.Constructions.BinProduct.Base
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Morphism.Alt

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable

private
  variable
    ℓB ℓB' ℓBᴰ ℓBᴰ' ℓC ℓC' ℓCᴰ ℓCᴰ' ℓD ℓD' ℓDᴰ ℓDᴰ' ℓE ℓE' ℓEᴰ ℓEᴰ' : Level

record CartesianCategoryⱽ (C : Category ℓC ℓC') (ℓCᴰ ℓCᴰ' : Level)
  : Type (ℓ-suc (ℓ-max ℓC (ℓ-max ℓC' (ℓ-max ℓCᴰ ℓCᴰ')))) where
  no-eta-equality
  constructor cartesiancategoryⱽ
  field
    chosenReindCᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ'
  open ChosenReindCategoryᴰ chosenReindCᴰ public using (Cᴰ)
  field
    termⱽ : Terminalsⱽ chosenReindCᴰ
    bpⱽ   : BinProductsⱽ chosenReindCᴰ
    cartesianLifts : isFibration chosenReindCᴰ
  module Cᴰ = Categoryᴰ Cᴰ

record CartesianCategoryᴰ (CC : CartesianCategory ℓC ℓC') (ℓCᴰ ℓCᴰ' : Level)
  : Type (ℓ-suc (ℓ-max ℓC (ℓ-max ℓC' (ℓ-max ℓCᴰ ℓCᴰ')))) where
  no-eta-equality
  constructor cartesiancategoryᴰ
  open CartesianCategory CC
  field
    chosenReindCᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ'
  open ChosenReindCategoryᴰ chosenReindCᴰ public using (Cᴰ)
  field
    termᴰ : Terminalᴰ chosenReindCᴰ term
    bpᴰ : BinProductsᴰ chosenReindCᴰ bp
  module Cᴰ = ChosenReindNotation chosenReindCᴰ
  module termᴰ = UniversalElementᴰNotation chosenReindCᴰ _ _ termᴰ
  module bpᴰ = BinProductsᴰNotation chosenReindCᴰ bp bpᴰ

module _ (CC : CartesianCategory ℓC ℓC') where
  private
    module CC = CartesianCategory CC
  open CartesianCategoryⱽ
  open CartesianCategoryᴰ
  open UniversalElement
  module _ (CCⱽ : CartesianCategoryⱽ CC.C ℓCᴰ ℓCᴰ') where
    CartesianCategoryⱽ→CartesianCategoryᴰ : CartesianCategoryᴰ CC ℓCᴰ ℓCᴰ'
    CartesianCategoryⱽ→CartesianCategoryᴰ .chosenReindCᴰ = CCⱽ .chosenReindCᴰ
    CartesianCategoryⱽ→CartesianCategoryᴰ .termᴰ =
      Terminalⱽ→ᴰ (CCⱽ .chosenReindCᴰ) CC.term (CCⱽ .termⱽ _)
    CartesianCategoryⱽ→CartesianCategoryᴰ .bpᴰ {A}{B} Aᴰ Bᴰ =
      BinProductⱽ→ᴰ (CCⱽ .chosenReindCᴰ) (CC.bp _) Aᴰ Bᴰ
        (CCⱽ .bpⱽ (CCⱽ .cartesianLifts Aᴰ (CC.bp (A , B) .vertex)
                    (CC.bp (A , B) .element .fst) .fst)
                  (CCⱽ .cartesianLifts Bᴰ (CC.bp (A , B) .vertex)
                    (CC.bp (A , B) .element .snd) .fst)
          .fst
        , CCⱽ .bpⱽ _ _ .snd
          ⋆PshIso ×PshIso
            (CCⱽ .cartesianLifts Aᴰ (CC.bp (A , B) .vertex)
              (CC.bp (A , B) .element .fst) .snd)
            (CCⱽ .cartesianLifts Bᴰ (CC.bp (A , B) .vertex)
              (CC.bp (A , B) .element .snd) .snd))
