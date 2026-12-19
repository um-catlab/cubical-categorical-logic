{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Reindex.BiCartesianClosed where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Presheaf.Morphism.Alt using
  (pshhom; pshiso; module PshHom; module PshIso)
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration using
  (isFibration)
open import Cubical.Categories.Displayed.Limits.CartesianClosedV
open import Cubical.Categories.Displayed.Limits.BiCartesianClosedV
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind using
  (reindexChosenReind)
open import Cubical.Categories.Displayed.Instances.Reindex.Cartesian
open import Cubical.Categories.Displayed.Instances.Reindex.CartesianClosed using
  (CCCⱽReindex)
open import Cubical.Categories.Displayed.Instances.Reindex.Fibration

private
  variable
    ℓC ℓC' ℓD ℓD' ℓDᴰ ℓDᴰ' : Level

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (Dᴰ : ChosenReindCategoryᴰ D ℓDᴰ ℓDᴰ') (F : Functor C D) where
  isOpFibrationReindex : isFibration (ChosenReind^op Dᴰ)
    → isFibration (ChosenReind^op (reindexChosenReind Dᴰ F))
  isOpFibrationReindex opfib yᴰ x f =
    l .fst , pshiso
      (pshhom (λ c → l .snd .trans .N-ob c)
        (λ c c' g p → l .snd .trans .N-hom c c' g p))
      (l .snd .nIso)
    where
    open PshIso
    open PshHom
    l = isFibrationReindex (ChosenReind^op Dᴰ) (F ^opFStrict) opfib yᴰ x f

module _ {CC : CartesianCategory ℓC ℓC'} {DD : CartesianCategory ℓD ℓD'}
  (Dᴰ : BiCartesianClosedCategoryⱽ DD ℓDᴰ ℓDᴰ')
  (F : CartesianFunctor CC (CartesianCategory.C DD)) where
  private
    module Dᴰ = BiCartesianClosedCategoryⱽ Dᴰ
  open BiCartesianClosedCategoryⱽ

  BiCCCⱽReindex : BiCartesianClosedCategoryⱽ CC ℓDᴰ ℓDᴰ'
  BiCCCⱽReindex .CCCⱽ = CCCⱽReindex Dᴰ.CCCⱽ F
  BiCCCⱽReindex .initⱽ x =
    reindexInitialⱽ Dᴰ.chosenReindCᴰ (F .fst) x (Dᴰ.initⱽ (F .fst ⟅ x ⟆))
  BiCCCⱽReindex .bcpⱽ xᴰ yᴰ =
    reindexBinCoProductⱽ Dᴰ.chosenReindCᴰ (F .fst) xᴰ yᴰ (Dᴰ.bcpⱽ xᴰ yᴰ)
  BiCCCⱽReindex .opcartesianLifts =
    isOpFibrationReindex Dᴰ.chosenReindCᴰ (F .fst) Dᴰ.opcartesianLifts
