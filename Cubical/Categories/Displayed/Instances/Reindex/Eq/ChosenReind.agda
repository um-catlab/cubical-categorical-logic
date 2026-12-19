{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Reindex.Eq.ChosenReind where

open import Cubical.Foundations.Prelude
import      Cubical.Data.Equality as Eq

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.Eq.Base

private
  variable
    ℓC ℓC' ℓD ℓD' ℓDᴰ ℓDᴰ' : Level

open Category
open Functor

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (Dᴰ : ChosenReindCategoryᴰ D ℓDᴰ ℓDᴰ') (F : Functor C D)
  (F-id' : {x : C .ob} → D .id {x = F .F-ob x} Eq.≡ F .F-hom (C .id))
  (F-seq' : {x y z : C .ob} (f : C [ x , y ]) (g : C [ y , z ])
    → (F .F-hom f) ⋆⟨ D ⟩ (F .F-hom g) Eq.≡ F .F-hom (f ⋆⟨ C ⟩ g))
  where
  open ChosenReind
  open ChosenReindCategoryᴰ using (chosenReind)
  private
    module Dᴰ = ChosenReindNotation Dᴰ

  eqReindexChosenReind : ChosenReindCategoryᴰ C ℓDᴰ ℓDᴰ'
  eqReindexChosenReind .ChosenReindCategoryᴰ.Cᴰ =
    EqReindex.reindex Dᴰ.Cᴰ F F-id' F-seq'
  eqReindexChosenReind .chosenReind .homReind = Dᴰ.homReindOver (F ⟪_⟫)
