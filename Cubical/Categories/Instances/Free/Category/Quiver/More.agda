module Cubical.Categories.Instances.Free.Category.Quiver.More where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Quiver.Base
open import Cubical.Data.Graph.Displayed hiding (Section)

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.UnderlyingGraph hiding (Interp)
open import Cubical.Categories.Instances.Free.Category.Quiver
  hiding (elimLocal)
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.Comma.Base using (Commaᴰ)
open import Cubical.Categories.Displayed.Instances.Comma.Properties
  using (CommaLegπ)
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryL
  using (∫Cᴰsl)

private
  variable
    ℓg ℓg' ℓC ℓC' ℓCᴰ ℓCᴰ' ℓE ℓE' : Level

module _ (Q : Quiver ℓg ℓg') {C : Category ℓC ℓC'}
  (Cᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ')
  (F : Functor (FreeCat Q) C)
  (ıᴰ : Interpᴰ Q (compGrHomHetQG (Functor→GraphHom F) (η Q))
    (ChosenReindCategoryᴰ.Cᴰ Cᴰ))
  where
  private
    open HetSection
    module F*Cᴰ = ChosenReindNotation (reindexChosenReind Cᴰ F)
    ıᴰ' : Interpᴰ Q (η Q) F*Cᴰ.Cᴰ
    ıᴰ' ._$gᴰ_ = ıᴰ $gᴰ_
    ıᴰ' ._<$g>ᴰ_ = ıᴰ <$g>ᴰ_

  elimLocal : Section F (ChosenReindCategoryᴰ.Cᴰ Cᴰ)
  elimLocal = GlobalSectionReindex→Section Cᴰ F (elim Q F*Cᴰ.Cᴰ ıᴰ')

module _ (Q : Quiver ℓg ℓg') {C : Category ℓC ℓC'} {E : Category ℓE ℓE'}
  (F : Functor C E) (G : Functor (FreeCat Q) E) where
  elimLocalComma : Interpᴰ Q (η Q) (∫Cᴰsl (Commaᴰ F G))
    → Section G (∫Cᴰsl (Commaᴰ F Id))
  elimLocalComma ıᴰ =
    compFunctorᴰGlobalSection (CommaLegπ F G) (elim Q (∫Cᴰsl (Commaᴰ F G)) ıᴰ)
