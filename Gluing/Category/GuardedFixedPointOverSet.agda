{-

  A guarded canonicity theorem, glued along the comma Ev₀ ↓ SET

-}
{-# OPTIONS --lossy-unification #-}
module Gluing.Category.GuardedFixedPointOverSet where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)

open import Cubical.Data.Bool as Bool hiding (elim)
open import Cubical.Data.Sigma
open import Cubical.Data.Maybe using (Maybe ; just ; nothing)
open import Cubical.Data.Nat as Nat hiding (elim)
open import Cubical.Data.Sum using (_⊎_ ; inl ; inr ; isSet⊎)

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.ωSet using (ωType)
open import Cubical.Categories.Instances.Free.Category.GuardedFixedPoint as Syn

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.FixedPoint
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.GenElt.ωSetsOverSets

open import Gluing.Category.GuardedFixedPoint using (Γ ; can-lem)

open Functorᴰ
open NatTransᴰ
open Section

private
  variable
    ℓ ℓ' : Level

module Delay {X : Type ℓ} {V : Type ℓ'} (ret : V → X) (δ : X → X) where
  data |Delay| : ℕ → Type (ℓ-max ℓ ℓ') where
    terminates : ∀ {n} → V → |Delay| n
    timeout : X → |Delay| 0
    steps : ∀ {n} → |Delay| n → |Delay| (suc n)

  quoteDelay : ∀ {n} → |Delay| n → X
  quoteDelay (terminates v) = ret v
  quoteDelay (timeout x) = δ x
  quoteDelay (steps d) = δ (quoteDelay d)

  π-Delay : ∀ n → |Delay| (suc n) → |Delay| n
  π-Delay n (terminates v) = terminates v
  π-Delay zero (steps d) = timeout (quoteDelay d)
  π-Delay (suc n) (steps d) = steps (π-Delay n d)

  quoteDelay-π : ∀ n (d : |Delay| (suc n))
    → quoteDelay d ≡ quoteDelay (π-Delay n d)
  quoteDelay-π n (terminates v) = refl
  quoteDelay-π zero (steps d) = refl
  quoteDelay-π (suc n) (steps d) = cong δ (quoteDelay-π n d)

  private
    Code : ℕ → Type (ℓ-max ℓ ℓ')
    Code zero = V ⊎ X
    Code (suc n) = V ⊎ |Delay| n

    enc : ∀ {n} → |Delay| n → Code n
    enc {zero} (terminates v) = inl v
    enc {zero} (timeout x) = inr x
    enc {suc n} (terminates v) = inl v
    enc {suc n} (steps d) = inr d

    dec : ∀ {n} → Code n → |Delay| n
    dec {zero} (inl v) = terminates v
    dec {zero} (inr x) = timeout x
    dec {suc n} (inl v) = terminates v
    dec {suc n} (inr d) = steps d

    dec∘enc≡id : ∀ {n} (d : |Delay| n) → dec (enc d) ≡ d
    dec∘enc≡id {zero} (terminates v) = refl
    dec∘enc≡id {zero} (timeout x) = refl
    dec∘enc≡id {suc n} (terminates v) = refl
    dec∘enc≡id {suc n} (steps d) = refl

  isSet|Delay| : isSet X → isSet V → ∀ n → isSet (|Delay| n)
  isSet|Delay| isSetX isSetV zero =
    isSetRetract enc dec dec∘enc≡id (isSet⊎ isSetV isSetX)
  isSet|Delay| isSetX isSetV (suc n) =
    isSetRetract enc dec dec∘enc≡id
      (isSet⊎ isSetV (isSet|Delay| isSetX isSetV n))

  observe : ∀ {n} → |Delay| n → ℕ × Maybe V
  observe (terminates v) = 0 , just v
  observe (timeout _) = 0 , nothing
  observe (steps d) = suc (observe d .fst) , observe d .snd

  Delay : ωType (ℓ-max ℓ ℓ')
  Delay .fst = |Delay|
  Delay .snd = π-Delay

𝓖-guardedLogic : GuardedLogic EXP _ _
𝓖-guardedLogic = ωSETOver-Guarded Γ

private
  module Reindexed = ChosenReindNotation
    (GuardedLogic.chosenReindCᴰ (reindexGuardedLogic Γ (ωSETOverSET-Guarded _)))
  module Comma = ChosenReindNotation (GuardedLogic.chosenReindCᴰ 𝓖-guardedLogic)

  _ : ∀ {B} → Reindexed.ob[ B ] ≡ Comma.ob[ B ]
  _ = refl

  _ : ∀ {B B'} {M : EXP [ B , B' ]} {a : Comma.ob[ B ]} {a' : Comma.ob[ B' ]}
    → Reindexed.Hom[ M ][ a , a' ] ≡ Comma.Hom[ M ][ a , a' ]
  _ = refl

  _ : ∀ {B B'} {M M' : EXP [ B , B' ]}
    {a : Comma.ob[ B ]} {a' : Comma.ob[ B' ]} (e : M ≡ M')
    (φ : Reindexed.Hom[ M ][ a , a' ])
    → Reindexed.reind {a = a} {b = a'} e φ ≡ Comma.reind {a = a} {b = a'} e φ
  _ = λ e φ → refl

  _ : ∀ {B} (a : Comma.ob[ B ]) n
    → GuardedLogic.▷ⱽ (reindexGuardedLogic Γ (ωSETOverSET-Guarded _))
        .F-obᴰ a .fst .fst .fst (suc n)
      ≡ GuardedLogic.▷ⱽ 𝓖-guardedLogic .F-obᴰ a .fst .fst .fst (suc n)
  _ = λ a n → refl

  _ : ∀ {B} (a : Comma.ob[ B ])
    → GuardedLogic.▷ⱽ (reindexGuardedLogic Γ (ωSETOverSET-Guarded _))
        .F-obᴰ a .snd
      ≡ GuardedLogic.▷ⱽ 𝓖-guardedLogic .F-obᴰ a .snd
  _ = λ a → refl

𝓖 : ChosenReindCategoryᴰ EXP _ _
𝓖 = GuardedLogic.chosenReindCᴰ 𝓖-guardedLogic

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

GuardedCanonicitySection : GlobalSection (GuardedLogic.Cᴰ 𝓖-guardedLogic)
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
  ∙ sq^ Γ {a = 1ᴰ𝓖 .fst} {b = [RetBoolᴰ]}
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
