{-

  A guarded canonicity theorem, glued along dependent ω-sets:
  Codomain (ωSET) reindexed along Δ, so the logical relation at a type
  is an ω-set with a map of ω-sets to the constant ω-set of terms.

-}
{-# OPTIONS --lossy-unification #-}
module Gluing.Category.GuardedFixedPoint.DependentωSet where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Functions.FunExtEquiv

open import Cubical.Data.Bool as Bool hiding (elim)
open import Cubical.Data.Sigma
open import Cubical.Data.Maybe using (Maybe ; just ; nothing)
open import Cubical.Data.Nat as Nat hiding (elim)

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.ωSet hiding (next)
open import Cubical.Categories.Instances.Free.Category.GuardedFixedPoint as Syn

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.FixedPoint
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.Codomain.ωSets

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

quoteDelayω : ωHom Delay (Δ (Exp [1] [RetBool]))
quoteDelayω .fst n = quoteDelay
quoteDelayω .snd n d d' p = quoteDelay-π n d ∙ cong quoteDelay p

[RetBoolᴰ] : 𝓖.ob[ [RetBool] ]
[RetBoolᴰ] .fst = Delay , isSet|Delay| isSetExp isSetBool
[RetBoolᴰ] .snd = quoteDelayω

⟦_⟧ : ∀ B → 𝓖.ob[ B ]
⟦_⟧ = elimOb 𝓖 1ᴰ𝓖 [RetBoolᴰ]

bool-gen : ∀ b → 𝓖.Hom[ quoteBool b ][ 1ᴰ𝓖 .fst , [RetBoolᴰ] ]
bool-gen b .fst .fst _ _ = terminates b
bool-gen b .fst .snd _ _ _ _ = refl
bool-gen b .snd = ωHom≡ {Y = ΔF ℓ-zero ⟅ Γ ⟅ [RetBool] ⟆ ⟆} $ funExt₂ (λ _ _ →
  can-lem _ _)

private
  ▷RB = 𝓖.▷ⱽ .F-obᴰ [RetBoolᴰ]

θ-Delay : ∀ n → ▷RB .fst .fst .fst n → |Delay| n
θ-Delay zero ((_ , M) , e) = timeout M
θ-Delay (suc n) ((d , M) , e) = steps d

θ-Delay-π : ∀ n z z' → ▷RB .fst .fst .snd n z ≡ z'
  → π-Delay n (θ-Delay (suc n) z) ≡ θ-Delay n z'
θ-Delay-π zero ((d , M) , e) z' p i =
  timeout ((e ∙ cong snd (cong fst p)) i)
θ-Delay-π (suc n) z z' p i = steps (p i .fst .fst)

quoteDelay-θ : ∀ n z
  → quoteDelay (θ-Delay n z) ≡ ▷RB .snd .fst n z ⋆ₑ [δ]
quoteDelay-θ zero z = refl
quoteDelay-θ (suc n) ((d , M) , e) = cong (_⋆ₑ [δ]) e

[θᴰ] : ∀ B → 𝓖.Hom[ [δ] ][ 𝓖.▷ⱽ .F-obᴰ ⟦ B ⟧ , ⟦ B ⟧ ]
[θᴰ] [1] .fst .fst n z = 𝓖.▷ⱽ .F-obᴰ ⟦ [1] ⟧ .snd .fst n z ⋆ₑ [δ]
[θᴰ] [1] .fst .snd n z z' p =
  cong (λ w → 𝓖.▷ⱽ .F-obᴰ ⟦ [1] ⟧ .snd .fst n w ⋆ₑ [δ]) p
[θᴰ] [1] .snd = ωHom≡ {Y = ΔF ℓ-zero ⟅ Γ ⟅ [1] ⟆ ⟆} refl
[θᴰ] [RetBool] .fst .fst = θ-Delay
[θᴰ] [RetBool] .fst .snd = θ-Delay-π
[θᴰ] [RetBool] .snd = ωHom≡ {Y = ΔF ℓ-zero ⟅ Γ ⟅ [RetBool] ⟆ ⟆}
  λ i n z → quoteDelay-θ n z i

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
  (λ i → GuardedCanonicitySection .F-homᴰ M .snd i .fst n idₑ) ∙ EXP.⋆IdL M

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

