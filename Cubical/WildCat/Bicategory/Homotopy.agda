{-
  In the homotopy category, morphisms are 1-cells modulo invertible 2-cells.
  Horizontal composition respects this relation in both arguments.
-}
module Cubical.WildCat.Bicategory.Homotopy where

open import Cubical.Foundations.Prelude
open import Cubical.WildCat.Base
open import Cubical.WildCat.Functor
open import Cubical.WildCat.Properties
open import Cubical.WildCat.Bicategory
open import Cubical.Categories.Category using (Category)
import Cubical.HITs.SetQuotients as Q

open WildCat
open WildFunctor

private
  variable
    o h m : Level

module _ (B : WildBicategory o h m) where
  open WildBicategory B

  homotopyCategory : Category o (ℓ-max h m)
  homotopyCategory .Category.ob = Obj
  homotopyCategory .Category.Hom[_,_] a b =
    hom a b .ob Q./ WildCatIso (hom a b)
  homotopyCategory .Category.id {a} = Q.[ unit a ]
  homotopyCategory .Category._⋆_ {a} {b} {c} =
    Q.rec2 Q.squash/ (λ f g → Q.[ comp₁ a b c $ (f , g) ])
      (λ f f' g i → Q.eq/ _ _ (pairIso (comp₁ a b c) i idIso))
      (λ f g g' j → Q.eq/ _ _ (pairIso (comp₁ a b c) idIso j))
  homotopyCategory .Category.⋆IdL {a} {b} =
    Q.elimProp (λ _ → Q.squash/ _ _)
      (λ f → Q.eq/ _ _ (component (unitorL a b) f))
  homotopyCategory .Category.⋆IdR {a} {b} =
    Q.elimProp (λ _ → Q.squash/ _ _)
      (λ f → Q.eq/ _ _ (component (unitorR a b) f))
  homotopyCategory .Category.⋆Assoc {a} {b} {c} {d} =
    Q.elimProp3 (λ _ _ _ → Q.squash/ _ _)
      (λ f g k → Q.eq/ _ _ (component (associator a b c d) (f , g , k)))
  homotopyCategory .Category.isSetHom = Q.squash/
