{-

  Constructions shared by the two proofs of guarded canonicity:
  the ω-type of fuel-bounded canonical forms, its limit of coinductive
  canonical forms, the global sections functor on the syntax, and some
  example programs.

-}
module Gluing.Category.GuardedFixedPoint.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Data.Bool using (Bool ; true ; false ; if_then_else_)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Maybe using (Maybe ; just ; nothing)
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_ ; inl ; inr ; isSet⊎)
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.ωSet using (ωType)
open import Cubical.Categories.Instances.Free.Category.GuardedFixedPoint

private
  variable
    ℓ ℓ' : Level

-- X is the type of eXpressions and V is the type of Values.
-- expressions support return of a value as well as an observable
-- computational step

-- Delay is then the type of fuel-bounded canonical forms of X eXpressions.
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

  -- the number of steps taken and the result, if any
  observe : ∀ {n} → |Delay| n → ℕ × Maybe V
  observe (terminates v) = 0 , just v
  observe (timeout _) = 0 , nothing
  observe (steps d) = suc (observe d .fst) , observe d .snd

  Delay : ωType (ℓ-max ℓ ℓ')
  Delay .fst = |Delay|
  Delay .snd = π-Delay

  -- The limit of Delay: coinductive canonical forms. The type is defined
  -- together with its quotation.
  DelayChain : Type (ℓ-max ℓ ℓ')
  DelayChain =
    Σ[ s ∈ (∀ n → |Delay| n) ] (∀ n → π-Delay n (s (suc n)) ≡ s n)

  isTerm : ∀ {n} → |Delay| n → Type
  isTerm (terminates _) = Unit
  isTerm (timeout _) = ⊥
  isTerm (steps _) = ⊥

  untimeout : X → |Delay| 0 → X
  untimeout x (timeout y) = y
  untimeout x (terminates _) = x

  tl : ∀ n → |Delay| (suc n) → |Delay| n
  tl n (terminates v) = terminates v
  tl n (steps d) = d

  tl-π : ∀ n e → π-Delay n (tl (suc n) e) ≡ tl n (π-Delay (suc n) e)
  tl-π n (terminates v) = refl
  tl-π n (steps d) = refl

  tail : DelayChain → DelayChain
  tail s .fst n = tl n (s .fst (suc n))
  tail s .snd n = tl-π n (s .fst (suc (suc n))) ∙ cong (tl n) (s .snd (suc n))

  -- the first step of a chain that times out at 0
  tail-q : ∀ (e : |Delay| 1) x → π-Delay 0 e ≡ timeout x
    → x ≡ quoteDelay (tl 0 e)
  tail-q (terminates v) x p = ⊥.rec (subst isTerm p tt)
  tail-q (steps d) x p = cong (untimeout x) (sym p)

  data L : Type (ℓ-max ℓ ℓ')
  record ∞L : Type (ℓ-max ℓ ℓ')
  quoteL : L → X

  record ∞L where
    coinductive
    field force : L
  open ∞L

  data L where
    terminates : V → L
    θ : (x : X) (l : ∞L) → x ≡ quoteL (l .force) → L

  quoteL (terminates v) = ret v
  quoteL (θ x l p) = δ x

  delay : L → ∞L
  delay d .force = d

  -- one more step
  stepL : L → L
  stepL d = θ (quoteL d) (delay d) refl

  trunc : ∀ n → L → |Delay| n
  trunc n (terminates v) = terminates v
  trunc zero (θ x l p) = timeout x
  trunc (suc n) (θ x l p) = steps (trunc n (l .force))

  quote-trunc : ∀ n d → quoteL d ≡ quoteDelay (trunc n d)
  quote-trunc n (terminates v) = refl
  quote-trunc zero (θ x l p) = refl
  quote-trunc (suc n) (θ x l p) = cong δ (p ∙ quote-trunc n (l .force))

  trunc-π : ∀ n d → π-Delay n (trunc (suc n) d) ≡ trunc n d
  trunc-π n (terminates v) = refl
  trunc-π zero (θ x l p) = cong timeout (sym (p ∙ quote-trunc 0 (l .force)))
  trunc-π (suc n) (θ x l p) = cong steps (trunc-π n (l .force))

  truncChain : L → DelayChain
  truncChain d .fst n = trunc n d
  truncChain d .snd n = trunc-π n d

  limH : (d : |Delay| 0) (s : DelayChain) → s .fst 0 ≡ d → L
  lim∞ : DelayChain → ∞L
  -- stated mutually so that no implicit argument mentions limH
  limH-q : ∀ d s e x → x ≡ quoteDelay d → x ≡ quoteL (limH d s e)

  lim∞ s .force = limH (s .fst 0) s refl

  limH (terminates v) s e = terminates v
  limH (timeout x) s e = θ x (lim∞ (tail s))
    (limH-q (tail s .fst 0) (tail s) refl x
      (tail-q (s .fst 1) x (s .snd 0 ∙ e)))

  limH-q (terminates v) s e x p = p
  limH-q (timeout x') s e x p = p

  limL : DelayChain → L
  limL s = limH (s .fst 0) s refl

  unterm : ∀ {n} → V → |Delay| n → V
  unterm v₀ (terminates v) = v
  unterm v₀ (timeout _) = v₀
  unterm v₀ (steps _) = v₀

  π-term : ∀ n (e : |Delay| (suc n)) v → π-Delay n e ≡ terminates v
    → e ≡ terminates v
  π-term n (terminates v') v p = cong terminates (cong (unterm v') p)
  π-term zero (steps d) v p = ⊥.rec (subst isTerm (sym p) tt)
  π-term (suc n) (steps d) v p = ⊥.rec (subst isTerm (sym p) tt)

  term-up : ∀ n (s : DelayChain) v → s .fst 0 ≡ terminates v
    → s .fst n ≡ terminates v
  term-up zero s v p = p
  term-up (suc n) s v p =
    π-term n (s .fst (suc n)) v (s .snd n ∙ term-up n s v p)

  isTerm-π : ∀ n (e : |Delay| (suc n)) → isTerm e → isTerm (π-Delay n e)
  isTerm-π n (terminates v) t = tt

  term-down : ∀ n (s : DelayChain) → isTerm (s .fst n) → isTerm (s .fst 0)
  term-down zero s t = t
  term-down (suc n) s t =
    term-down n s (subst isTerm (s .snd n) (isTerm-π n (s .fst (suc n)) t))

  steps-tl : ∀ n (e : |Delay| (suc n)) → (isTerm e → ⊥) → steps (tl n e) ≡ e
  steps-tl n (terminates v) ¬t = ⊥.rec (¬t tt)
  steps-tl n (steps d) ¬t = refl

  trunc-limH : ∀ n d s e → trunc n (limH d s e) ≡ s .fst n
  trunc-limH n (terminates v) s e = sym (term-up n s v e)
  trunc-limH zero (timeout x) s e = sym e
  trunc-limH (suc n) (timeout x) s e =
    cong steps (trunc-limH n (tail s .fst 0) (tail s) refl)
    ∙ steps-tl n (s .fst (suc n))
        (λ t → subst isTerm e (term-down (suc n) s t))

  trunc-limL : ∀ n s → trunc n (limL s) ≡ s .fst n
  trunc-limL n s = trunc-limH n (s .fst 0) s refl

  module _ (isSetX : isSet X) where
    limL-truncH : ∀ d₀ s e d → (∀ n → s .fst n ≡ trunc n d) → limH d₀ s e ≡ d
    limL-trunc∞ : ∀ l s → (∀ n → s .fst n ≡ trunc n (l .force)) → lim∞ s ≡ l
    -- by the same cases as limL-truncH, so that no implicit argument
    -- mentions it
    limL-truncQ : ∀ d₀ s e d h {x x'} (xp : x ≡ x')
      (q : x ≡ quoteL (limH d₀ s e)) (p : x' ≡ quoteL d)
      → PathP (λ i → xp i ≡ quoteL (limL-truncH d₀ s e d h i)) q p

    limL-trunc∞ l s h i .force = limL-truncH (s .fst 0) s refl (l .force) h i

    limL-truncH (terminates v) s e (terminates v') h =
      cong L.terminates (cong (unterm v) (sym e ∙ h 0))
    limL-truncH (terminates v) s e (θ x l p) h =
      ⊥.rec (subst isTerm (sym e ∙ h 0) tt)
    limL-truncH (timeout x') s e (terminates v) h =
      ⊥.rec (subst isTerm (sym (sym e ∙ h 0)) tt)
    limL-truncH (timeout x') s e (θ x l p) h i =
      θ (cong (untimeout x') (sym e ∙ h 0) i)
        (limL-trunc∞ l (tail s) (λ n → cong (tl n) (h (suc n))) i)
        (limL-truncQ (tail s .fst 0) (tail s) refl (l .force)
          (λ n → cong (tl n) (h (suc n)))
          (cong (untimeout x') (sym e ∙ h 0))
          (limH-q (tail s .fst 0) (tail s) refl x'
            (tail-q (s .fst 1) x' (s .snd 0 ∙ e)))
          p i)

    limL-truncQ (terminates v) s e (terminates v') h xp q p =
      isProp→PathP
        {B = λ i → xp i ≡ ret (unterm v ((sym e ∙ h 0) i))}
        (λ i → isSetX (xp i) (ret (unterm v ((sym e ∙ h 0) i)))) q p
    limL-truncQ (terminates v) s e (θ x l p') h xp q p =
      ⊥.rec {A = PathP (λ i → xp i ≡ quoteL
        (⊥.rec {A = L.terminates v ≡ θ x l p'}
          (subst isTerm (sym e ∙ h 0) tt) i)) q p}
        (subst isTerm (sym e ∙ h 0) tt)
    limL-truncQ (timeout x') s e (terminates v) h xp q p =
      ⊥.rec {A = PathP (λ i → xp i ≡ quoteL
        (⊥.rec {A = limH (timeout x') s e ≡ L.terminates v}
          (subst isTerm (sym (sym e ∙ h 0)) tt) i)) q p}
        (subst isTerm (sym (sym e ∙ h 0)) tt)
    limL-truncQ (timeout x') s e (θ x l p') h xp q p =
      isProp→PathP
        {B = λ i → xp i ≡ δ (untimeout x' ((sym e ∙ h 0) i))}
        (λ i → isSetX (xp i) (δ (untimeout x' ((sym e ∙ h 0) i)))) q p

    limL-trunc : ∀ d → limL (truncChain d) ≡ d
    limL-trunc d = limL-truncH (trunc 0 d) (truncChain d) refl d (λ n → refl)

Γ : Functor EXP (SET ℓ-zero)
Γ = EXP [ [1] ,-]

can-lem : ∀ {B} (γ : Exp [1] [1]) (M : Exp [1] B) → M ≡ γ ⋆ₑ M
can-lem γ M = sym (EXP.⋆IdL _) ∙ EXP.⟨ 1ηₑ ∙ sym 1ηₑ ⟩⋆⟨ refl ⟩

-- Example programs

-- k delay steps
pause : ∀ {B} → ℕ → Exp B B
pause zero = idₑ
pause (suc k) = pause k ⋆ₑ [δ]

-- a fixed point that unfolds once
loop : Exp [1] [RetBool] → Exp [1] [RetBool]
loop M = [fix] ([]ₑ ⋆ₑ M)

-- k nested loops each pausing j steps, then true
countdownLoop : ℕ → ℕ → Exp [1] [RetBool]
countdownLoop zero j = quoteBool true
countdownLoop (suc k) j = loop (countdownLoop k j ⋆ₑ pause j)

-- a loop that never returns
divergent : ℕ → Exp [1] [RetBool]
divergent zero = [fix] (pause 3)
divergent (suc k) = loop (divergent k ⋆ₑ pause 2)

-- nested loops pausing 1 and 2 steps, then false
alternatingLoop : ℕ → Exp [1] [RetBool]
alternatingLoop zero = quoteBool false
alternatingLoop (suc k) = loop (alternatingLoop k ⋆ₑ pause 1) ⋆ₑ pause 2

-- what observing a program should give: s steps and then b, if s ≤ fuel
finishesWithin : ℕ → Bool → ℕ → ℕ × Maybe Bool
finishesWithin s b fuel =
  if s <ᵇ suc fuel then (s , just b) else (fuel , nothing)

-- or the fuel is exhausted
timesOut : ℕ → ℕ × Maybe Bool
timesOut fuel = fuel , nothing
