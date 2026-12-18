{-
  Retain all 2-cells. This suffices for propositional decorations,
  and for data when comparisons may forget the choices. Use HomProperty₂
  to require a relation on decorations over each comparison.
-}
module Cubical.WildCat.Bicategory.Displayed where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor
open import Cubical.WildCat.Bicategory

open WildCat
open WildFunctor
open WildNatTrans
open WildNatIso

module _ {o h m x p} (B : WildBicategory o h m) {X : Type x}
         (base : X → WildBicategory.Obj B) where
  open WildBicategory B

  record Decoration (P : (a b : X) → hom (base a) (base b) .ob → Type p)
                    : Type (ℓ-max x (ℓ-max h p)) where
    field
      one : (a : X) → P a a (unit (base a))
      seq : (a b c : X) {f : hom (base a) (base b) .ob}
            {g : hom (base b) (base c) .ob} →
        P a b f → P b c g → P a c (comp₁ (base a) (base b) (base c) $ (f , g))

  module _ {P : (a b : X) → hom (base a) (base b) .ob → Type p}
           (closed : Decoration P) where
    open Decoration closed
    private
      H = λ (a b : X) → hom (base a) (base b)
      C = λ (a b c : X) → comp₁ (base a) (base b) (base c)

      D : X → X → WildCat (ℓ-max h p) m
      D a b .ob = Σ (H a b .ob) (P a b)
      D a b .Hom[_,_] f g = H a b [ f .fst , g .fst ]
      D a b .id = H a b .id
      D a b ._⋆_ = H a b ._⋆_
      D a b .⋆IdL = H a b .⋆IdL
      D a b .⋆IdR = H a b .⋆IdR
      D a b .⋆Assoc = H a b .⋆Assoc

      liftIso : (a b : X) {f g : D a b .ob}
                {u : H a b [ f .fst , g .fst ]} →
        wildIsIso {C = H a b} u → wildIsIso {C = D a b} {x = f} {y = g} u
      liftIso a b i .wildIsIso.inv' = i .wildIsIso.inv'
      liftIso a b i .wildIsIso.sect = i .wildIsIso.sect
      liftIso a b i .wildIsIso.retr = i .wildIsIso.retr

    decorated : WildBicategory x (ℓ-max h p) m
    decorated .WildBicategory.Obj = X
    decorated .WildBicategory.hom = D
    decorated .WildBicategory.unit a = unit (base a) , one a
    decorated .WildBicategory.comp₁ a b c .F-ob ((f , u) , (g , v)) =
      C a b c $ (f , g) , seq a b c u v
    decorated .WildBicategory.comp₁ a b c .F-hom = C a b c .F-hom
    decorated .WildBicategory.comp₁ a b c .F-id = C a b c .F-id
    decorated .WildBicategory.comp₁ a b c .F-seq = C a b c .F-seq
    decorated .WildBicategory.unitorL a b .trans .N-ob f =
      unitorL (base a) (base b) .trans .N-ob (f .fst)
    decorated .WildBicategory.unitorL a b .trans .N-hom =
      unitorL (base a) (base b) .trans .N-hom
    decorated .WildBicategory.unitorL a b .isIs f =
      liftIso a b (unitorL (base a) (base b) .isIs (f .fst))
    decorated .WildBicategory.unitorR a b .trans .N-ob f =
      unitorR (base a) (base b) .trans .N-ob (f .fst)
    decorated .WildBicategory.unitorR a b .trans .N-hom =
      unitorR (base a) (base b) .trans .N-hom
    decorated .WildBicategory.unitorR a b .isIs f =
      liftIso a b (unitorR (base a) (base b) .isIs (f .fst))
    decorated .WildBicategory.associator a b c d .trans .N-ob (f , g , h) =
      associator (base a) (base b) (base c) (base d) .trans .N-ob
        (f .fst , g .fst , h .fst)
    decorated .WildBicategory.associator a b c d .trans .N-hom =
      associator (base a) (base b) (base c) (base d) .trans .N-hom
    decorated .WildBicategory.associator a b c d .isIs (f , g , h) =
      liftIso a d (associator (base a) (base b) (base c) (base d) .isIs
        (f .fst , g .fst , h .fst))
    decorated .WildBicategory.triangle a b c f g =
      triangle (base a) (base b) (base c) (f .fst) (g .fst)
    decorated .WildBicategory.pentagon a b c d e f g h k =
      pentagon (base a) (base b) (base c) (base d) (base e)
        (f .fst) (g .fst) (h .fst) (k .fst)
