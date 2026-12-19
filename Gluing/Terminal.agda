{-# OPTIONS --lossy-unification #-}
-- Gluing for categories with a terminal object
module Gluing.Terminal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Embedding

open import Cubical.Data.Quiver.Base as Quiver
open import Cubical.Data.Nat as Nat
open import Cubical.Data.Bool as Bool
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Sum.Properties using (isProp⊎)
open import Cubical.Data.Unit
open import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary hiding (⟪_⟫)

open import Cubical.Categories.Category renaming (isIso to isIsoC)
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Free.CategoryWithTerminal.Base as Free
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Instances.GenElt.Base
open import Cubical.Categories.Displayed.Instances.GenElt.Sets
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.Properties

open import Gluing.Canonicity

open Category hiding (_⋆_; id; ⋆IdL; ⋆IdR; ⋆Assoc; isSetHom)
open Section
private
  variable ℓC ℓC' : Level

-- t : ⊤ -> b
-- f : ⊤ -> b
-- d : ⊤ → ⊤
--
-- nothing using e

data OB : Type ℓ-zero where
  b e : OB

discreteOB : Discrete OB
discreteOB = sectionDiscrete {A = ℕ}
  (λ { zero → b ; (suc _) → e })
  (λ { b → 0 ; e → 1 })
  (λ { b → refl ; e → refl })
  discreteℕ

isSetOB : isSet OB
isSetOB = Discrete→isSet discreteOB

data MOR : Type ℓ-zero where
  t f d : MOR

discreteMOR : Discrete MOR
discreteMOR = sectionDiscrete {A = ℕ}
  (λ { zero → t ; 1 → f ; (suc (suc _)) → d })
  (λ { t → 0 ; f → 1 ; d → 2 })
  (λ { t → refl ; f → refl ; d → refl })
  discreteℕ

isSetMOR : isSet MOR
isSetMOR = Discrete→isSet discreteMOR

dom cod : MOR → Ob OB
dom t = ⊤
dom f = ⊤
dom d = ⊤

cod t = ↑ b
cod f = ↑ b
cod d = ⊤

QUIVER : QuiverOver (Ob OB) ℓ-zero
QUIVER .QuiverOver.mor = MOR
QUIVER .QuiverOver.dom = dom
QUIVER .QuiverOver.cod = cod

FQ = FreeCat OB QUIVER
T = term OB QUIVER
open TerminalNotation T

[b] : FQ .ob
[b] = ↑ b

[t] [f] : FQ [ 𝟙  , [b] ]
[t] = gen t
[f] = gen f

boolToExp : Bool → FQ [ 𝟙 , [b] ]
boolToExp = if_then [t] else [f]

[t]≠[f] : ¬ ([t] ≡ [f])
[t]≠[f] = λ p → true≢false (cong n p) where
  sem : Functor FQ (SET ℓ-zero)
  sem = Free.rec OB QUIVER (SET _) TerminalSET ıO λ
      { t → λ _ → true ; f → λ _ → false ; d → λ _ → tt* }
    where
    ıO : OB → hSet ℓ-zero
    ıO b = Bool , isSetBool
    ıO e = ⊥ , isProp→isSet isProp⊥

  n : FQ [ 𝟙 , [b] ] → Bool
  n exp = (sem ⟪ exp ⟫) _

CanonicalForm : OB → hSet ℓ-zero
CanonicalForm b = Bool , isSetBool
CanonicalForm e = ⊥* , isProp→isSet isProp⊥*

quoteCanonicalForm : ∀ {o} → ⟨ CanonicalForm o ⟩ → FQ [ 𝟙 , ↑ o ]
quoteCanonicalForm {b} = boolToExp
quoteCanonicalForm {e} ()

private
  const : (g : FQ [ 𝟙 , [b] ]) (x : FQ [ 𝟙 , 𝟙 ]) → g ≡ x ⋆⟨ FQ ⟩ g
  const g x = sym (Category.⋆IdL FQ _) ∙ cong₂ (seq' FQ) 𝟙extensionality refl

private
  module GE = CartesianCategoryⱽ (SETGenEltCCⱽ {ℓ-zero})

Canonicalize : Section (FQ [ 𝟙 ,-]) (GENELT (SET ℓ-zero))
Canonicalize = elimLocal OB QUIVER (FQ [ 𝟙 ,-]) GE.chosenReindCᴰ GE.termⱽ
  (λ o → CanonicalForm o , quoteCanonicalForm)
  λ { t → (λ _ → true) , funExt (const [t])
    ; f → (λ _ → false) , funExt (const [f])
    ; d → _ , refl }

canonicity : ∀ exp → fiber boolToExp exp
canonicity = canonicalize {ℓC = ℓ-zero} {ℓC' = ℓ-zero} {C = FQ} 𝟙
  Canonicalize (Category.id FQ , refl)

decide : FQ [ 𝟙 , [b] ] → Bool
decide exp = canonicity exp .fst

canonicalFormUniq : ∀ exp → isContr (fiber boolToExp exp)
canonicalFormUniq exp = canonicity exp ,
  isEmbedding→hasPropFibers (injEmbedding (Category.isSetHom FQ) injective) exp
    _
  where
  injective : ∀ {x y} → boolToExp x ≡ boolToExp y → x ≡ y
  injective {false} {false} _ = refl
  injective {false} {true} p = Empty.rec ([t]≠[f] (sym p))
  injective {true} {false} p = Empty.rec ([t]≠[f] p)
  injective {true} {true} _ = refl

private
  module Examples where
    _ : decide (((gen d) ⋆ (gen d)) ⋆ (id ⋆ (gen t))) ≡ true
    _ = refl

    _ : decide (! ⋆ (gen f)) ≡ false
    _ = refl
