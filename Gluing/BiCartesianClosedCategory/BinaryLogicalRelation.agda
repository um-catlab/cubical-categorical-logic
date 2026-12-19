{-# OPTIONS --lossy-unification #-}
module Gluing.BiCartesianClosedCategory.BinaryLogicalRelation where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Functor
open import Cubical.Categories.Category
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Instances.BinProduct.Cartesian
  renaming (_×_ to _×CC_)
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.BiCartesianClosed.Base
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Limits.BiCartesianClosedV
open import Cubical.Categories.Displayed.Instances.Weaken.UncurriedProperties
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Quiver.Base using (QuiverOver)
open import Cubical.Categories.Displayed.Limits.BiCartesianClosedV using
  (BiCartesianClosedCategoryᴰ)
import Cubical.Categories.Instances.Free.BiCartesianClosedCategory.Base as
  FreeBiCCC

private
  variable
    ℓC ℓC' ℓD ℓD' ℓQ ℓDⱽ ℓDⱽ' : Level

module _
  (B : Type ℓQ) (Q : QuiverOver (FreeBiCCC.Ob B) ℓQ)
  (D : BiCartesianClosedCategory ℓD ℓD')
  (Dⱽ : BiCartesianClosedCategoryⱽ
    (D .BiCartesianClosedCategory.CC)
    ℓDⱽ ℓDⱽ')
  where
  private
    FREE : BiCartesianClosedCategory _ _
    FREE = FreeBiCCC.FreeBiCartesianClosedCategory B Q
    module FREE = BiCartesianClosedCategory FREE
    module D = BiCartesianClosedCategory D
    module Dⱽ = BiCartesianClosedCategoryⱽ Dⱽ

  Interpretation : Type _
  Interpretation = Σ[ ↑D ∈ (B → D.ob) ]
    (∀ e → D.C [ FreeBiCCC.recOb B Q D ↑D (QuiverOver.dom Q e)
               , FreeBiCCC.recOb B Q D ↑D (QuiverOver.cod Q e) ])

  interpretation : Interpretation → CartesianFunctor FREE.CC D.C
  interpretation (↑D , genD) = FreeBiCCC.recCF B Q D ↑D genD

  module _
    (I J : Interpretation)
    where

    F G : CartesianFunctor FREE.CC D.C
    F = interpretation I
    G = interpretation J

    pointwise : CartesianFunctor FREE.CC D.C
    pointwise =
      compCF {C = FREE.CC} {D = D.CC ×CC D.CC}
        (×CF D.CC) (pairCF {B = FREE.CC} {C = D.CC} {D = D.CC} F G)

    LogicalRelationGenerators : Type _
    LogicalRelationGenerators =
      Σ[ ↑ᴰ ∈ (∀ b → BiCartesianClosedCategoryᴰ.Cᴰ.ob[_] Mᴰ (FreeBiCCC.↑ b)) ]
      (∀ e → BiCartesianClosedCategoryᴰ.Cᴰ.Hom[_][_,_] Mᴰ (FreeBiCCC.gen e)
        (FreeBiCCC.obᴰ B Q Mᴰ ↑ᴰ (QuiverOver.dom Q e))
        (FreeBiCCC.obᴰ B Q Mᴰ ↑ᴰ (QuiverOver.cod Q e)))
      where Mᴰ = FreeBiCCC.elimLocalMotive B Q pointwise Dⱽ

    logicalRelation :
      LogicalRelationGenerators →
      Section (pointwise .fst) Dⱽ.Cᴰ
    logicalRelation (↑ᴰ , genᴰ) =
      FreeBiCCC.elimLocal B Q pointwise Dⱽ ↑ᴰ genᴰ
