{-
  The grid is the path pullback of two free loops over the terminal
  category. The two orders around a square agree. Recording an ordered
  word for each morphism can destroy that equation.
-}
module Cubical.Categories.Span.Split.Examples where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Bool
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat
open import Cubical.Data.Graph.Base
import Cubical.Data.Graph.Path as G
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functors.Constant
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Instances.Free
open import Cubical.Categories.Instances.Terminal
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Split using (Chosen)

open Span
open Functor
open G using (pnil; pcons)

module examples where
  private
    loops : Type → Graph ℓ-zero ℓ-zero
    loops X .Node = Unit
    loops X .Edge _ _ = X

    Loop = FreeCategory (loops Unit) isSetUnit (λ _ _ → isSetUnit)
    Words = FreeCategory (loops Bool) isSetUnit (λ _ _ → isSetBool)
    End : Category ℓ-zero ℓ-zero
    End = TerminalCategory
    half = span Loop 𝟙⟨ Loop ⟩ (Constant Loop End tt*)
    gridSpan = composeSpan half (converseSpan half)
    Grid = gridSpan .apex
    module P = LeftLeg.P split half (converseSpan half)
    origin : Category.ob Grid
    origin = (tt , tt) , refl
    Step = Grid [ origin , origin ]
    Count = Loop [ tt , tt ]

    count : Count → ℕ
    count pnil = zero
    count (pcons _ p) = suc (count p)

    ticks : ℕ → Count
    ticks zero = pnil
    ticks (suc n) = pcons tt (ticks n)

    decode : ∀ n → count (ticks n) ≡ n
    decode zero = refl
    decode (suc n) = cong suc (decode n)

    encode : ∀ p → ticks (count p) ≡ p
    encode pnil = refl
    encode (pcons _ p) = cong (pcons tt) (encode p)

  coordinates : Iso Step (ℕ × ℕ)
  coordinates .Iso.fun ((x , y) , _) = count x , count y
  coordinates .Iso.inv (m , n) = (ticks m , ticks n) , refl
  coordinates .Iso.sec (m , n) i = decode m i , decode n i
  coordinates .Iso.ret ((x , y) , _) =
    Σ≡Prop (P.unique origin origin) (λ i → encode x i , encode y i)

  private
    additive : ∀ (x y : Count) → count (x G.++ y) ≡ count x + count y
    additive pnil y = refl
    additive (pcons _ x) y = cong suc (additive x y)

  grid-seq : (f g : Step) →
    let x , y = Iso.fun coordinates f
        u , v = Iso.fun coordinates g
    in Iso.fun coordinates (f ⋆⟨ Grid ⟩ g) ≡ (x + u , y + v)
  grid-seq ((x , y) , _) ((u , v) , _) i = additive x u i , additive y v i

  east north : Step
  east = Iso.inv coordinates (1 , 0)
  north = Iso.inv coordinates (0 , 1)

  square : east ⋆⟨ Grid ⟩ north ≡ north ⋆⟨ Grid ⟩ east
  square = Σ≡Prop (P.unique origin origin) refl

  private
    annotated = span (Grid ×C Words) (Fst Grid Words) (Snd Grid Words)
    Word = Words [ tt , tt ]

  silent : Chosen Grid Words annotated
  silent _ _ h = (h , pnil) , refl

  silent-seq : (f g : Step) →
    let lift = λ (h : Step) → silent (origin , tt) (origin , tt) h .fst .snd
    in lift (f ⋆⟨ Grid ⟩ g) ≡ lift f G.++ lift g
  silent-seq f g = refl

  private
    label : Bool → Count → Word
    label b pnil = pnil
    label b (pcons _ p) = pcons b (label b p)

  ordered : Chosen Grid Words annotated
  ordered _ _ h = (h , label false (h .fst .fst) G.++
                       label true (h .fst .snd)) , refl

  private
    word : Step → Word
    word h = ordered (origin , tt) (origin , tt) h .fst .snd
    first : Word → Bool
    first pnil = false
    first (pcons b _) = b

  -- No functor can have these choices, even just on the two generators.
  impossible : (F : Functor Grid Words) → F .F-hom east ≡ word east →
    F .F-hom north ≡ word north → ⊥
  impossible F e n = false≢true (cong first
    (sym (cong₂ G._++_ e n) ∙ sym (F .F-seq east north) ∙
     cong (F .F-hom) square ∙ F .F-seq north east ∙ cong₂ G._++_ n e))
