{-

  A guarded canonicity theorem, glued along ω-sets over a set:
  the Ev₀ ↓ SET presentation of ω-sets over sets (Codomain.ωSets.Alt),
  so the logical relation at a type is an ω-set with a map from its
  stage 0 to the set of terms.

  Compared to the DependentωSet proof, the display map of Delay is
  only the quotation at stage 0, later prepends the set of terms, and
  every square is checked at stage 0 only.

-}
{-# OPTIONS --lossy-unification #-}
module Gluing.Category.GuardedFixedPoint.ωSetOverSet where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)

open import Cubical.Data.Bool as Bool hiding (elim)
open import Cubical.Data.Sigma
open import Cubical.Data.Maybe using (Maybe ; just ; nothing)
open import Cubical.Data.Nat as Nat hiding (elim)

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Free.Category.GuardedFixedPoint as Syn

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.FixedPoint
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.Codomain.ωSets.Alt

open import Gluing.Category.GuardedFixedPoint.Base

open Functorᴰ
open NatTransᴰ
open Section

𝓖-guardedLogic : GuardedLogic EXP _ _
𝓖-guardedLogic = reindexGuardedLogic Γ ωSETCod-Guarded

𝓖 : Categoryᴰ EXP _ _
𝓖 = GuardedLogic.Cᴰ 𝓖-guardedLogic

private
  module 𝓖 where
    open GuardedLogic 𝓖-guardedLogic hiding (module Cᴰ; Cᴰ) public
    open ChosenReindNotation (GuardedLogic.chosenReindCᴰ 𝓖-guardedLogic)
      public

1ᴰ𝓖 : Terminalᴰ 𝓖 [1]-TERMINAL
1ᴰ𝓖 = Terminalⱽ→ᴰ 𝓖 [1]-TERMINAL (𝓖.termⱽ [1])

open Delay quoteBool (_⋆ₑ [δ])

quoteDelay-π^ : ∀ n (d : |Delay| n)
  → quoteDelay d ≡ quoteDelay (π^ Delay n d)
quoteDelay-π^ zero d = refl
quoteDelay-π^ (suc n) d = quoteDelay-π n d ∙ quoteDelay-π^ n (π-Delay n d)

[RetBoolᴰ] : 𝓖.ob[ [RetBool] ]
[RetBoolᴰ] .fst = Delay , isSet|Delay| isSetExp isSetBool
[RetBoolᴰ] .snd = quoteDelay

⟦_⟧ : ∀ B → 𝓖.ob[ B ]
⟦_⟧ = elimOb 𝓖 1ᴰ𝓖 [RetBoolᴰ]

bool-gen : ∀ b → 𝓖.Hom[ quoteBool b ][ 1ᴰ𝓖 .fst , [RetBoolᴰ] ]
bool-gen b .fst .fst n z = terminates b
bool-gen b .fst .snd n z z' p = refl
bool-gen b .snd = funExt λ z → can-lem z (quoteBool b)

[θᴰ] : ∀ B → 𝓖.Hom[ [δ] ][ 𝓖.▷ⱽ .F-obᴰ ⟦ B ⟧ , ⟦ B ⟧ ]
[θᴰ] [1] .fst .fst zero M = M ⋆ₑ [δ]
[θᴰ] [1] .fst .fst (suc n) M = M ⋆ₑ [δ]
[θᴰ] [1] .fst .snd zero M M' p = cong (_⋆ₑ [δ]) p
[θᴰ] [1] .fst .snd (suc n) M M' p = cong (_⋆ₑ [δ]) p
[θᴰ] [1] .snd = refl
[θᴰ] [RetBool] .fst .fst zero M = timeout M
[θᴰ] [RetBool] .fst .fst (suc n) d = steps d
[θᴰ] [RetBool] .fst .snd zero d M p = cong timeout p
[θᴰ] [RetBool] .fst .snd (suc n) d d' p = cong steps p
[θᴰ] [RetBool] .snd = refl

[δᴰ] : ∀ B → 𝓖.Hom[ [δ] ][ ⟦ B ⟧ , ⟦ B ⟧ ]
[δᴰ] B = 𝓖.next .N-obᴰ ⟦ B ⟧ 𝓖.⋆ⱽᴰ [θᴰ] B

GuardedCanonicitySection : GlobalSection 𝓖
GuardedCanonicitySection = elim 𝓖 1ᴰ𝓖
  [RetBoolᴰ]
  (bool-gen true)
  (bool-gen false)
  (λ {B} → [δᴰ] B)
  λ {B} {M} Mᴰ → 𝓖.gfixⱽ→ᴰ [1] B ⟦ B ⟧ [δ] M ([θᴰ] B) Mᴰ
    (Syn.guarded-fixed-points M)

GuardedCanonicity : ∀ (M : Exp [1] [RetBool]) n → fiber (quoteDelay {n}) M
GuardedCanonicity M n .fst =
  GuardedCanonicitySection .F-homᴰ M .fst .fst n idₑ
GuardedCanonicity M n .snd =
  quoteDelay-π^ n _
  ∙ sq^ {a = 1ᴰ𝓖 .fst} {b = [RetBoolᴰ]}
      (GuardedCanonicitySection .F-homᴰ M) n idₑ
  ∙ cong (_⋆ₑ M) (π^-Δ n idₑ)
  ∙ EXP.⋆IdL M

private
  module Examples where
    run : Exp [1] [RetBool] → ℕ → ℕ × Maybe Bool
    run M n = observe (GuardedCanonicity M n .fst)

    _ : run [tru] 3 ≡ (0 , just true)
    _ = refl

    _ : run ([fls] ⋆ₑ [δ]) 3 ≡ (1 , just false)
    _ = refl

    _ : run ([fix] ([]ₑ ⋆ₑ ([tru] ⋆ₑ [δ]))) 3 ≡ (1 , just true)
    _ = refl

    _ : run ([fix] idₑ) 3 ≡ (3 , nothing)
    _ = refl

