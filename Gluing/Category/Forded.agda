module Gluing.Category.Forded where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv using (fiber)

open import Cubical.Data.Quiver.Base as Quiver
open import Cubical.Data.List as List hiding ([_])
open import Cubical.Data.Nat as Nat
open import Cubical.Data.Bool as Bool
open import Cubical.Data.Sum as Sum
open import Cubical.Data.Empty as Empty
open import Cubical.Data.Unit as Unit
open import Cubical.Data.W.Indexed
import Cubical.Data.Equality as Eq
import Cubical.Data.Equality.More as Eq
open import Cubical.Relation.Nullary hiding (⟪_⟫)

open import Cubical.Categories.Category renaming (isIso to isIsoC)
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Free.Category.Forded as Free
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Sets
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.More

open import Gluing.Canonicity

private
  variable
    ℓB ℓB' ℓC ℓC' ℓD ℓD' ℓS ℓR : Level

open Category
open Section
open QuiverOver
module Normalization (Q : Quiver ℓC ℓC') where
  FQ = FreeCat Q
  module FQ = Category FQ

  -- We define normal forms inductively
  -- we can also think of this as a "property" that the given morphism
  -- has a normal form, but there's no reason to bother truncating it.
  -- data NormalForm {o1 o2} (e : FQ [ o1 , o2 ]) : Type (ℓ-max ℓC ℓC') where

  data NormalForm {o1 o2} (e : FQ [ o1 , o2 ]) : Type (ℓ-max ℓC' ℓC) where
    cons : ∀ gen e'
         → (o2≡cod : o2 Eq.≡ Q .snd .cod gen)
         → (e≡e'⋆gen : Eq.HEq (Eq.ap (FQ [ o1 ,_]) o2≡cod) e (e' ⋆ₑ ⇑ Q gen))
         → (nfe' : NormalForm e')
         → NormalForm e
    nil : (o1≡o2 : o1 Eq.≡ o2)
      → Eq.HEq (Eq.ap (FQ [ o1 ,_]) o1≡o2) (FQ.id {o1}) e
      → NormalForm e

  forget : ∀ {o1 o2} {e} → NormalForm {o1}{o2} e → List (Q .snd .mor)
  forget (cons gen e' o2≡cod e≡e'⋆gen nfe') = gen ∷ forget nfe'
  forget (nil o1≡o2 x) = []

  module _ (isSetOb : isSet (Q .fst))
           (isSetMor : isSet (Q .snd .mor)) where
    isSetNormalForm : ∀ {o1 o2 e} → isSet (NormalForm {o1} {o2} e)
    isSetNormalForm {o1} {o2} {e} = isSetRetract {B = IW {X = X} S P inX (o2 , e)}
      encode
      decode
      retracts
      ((isOfHLevelSuc-IW 1 isSetS _))
      where
        -- The Index
        X = Σ[ o ∈ Q .fst ] FQ [ o1 , o ]
        -- The data in the constructors besides subtrees
        S : X → Type _
        S x =
          -- nil
          ((o1 , FQ.id) Eq.≡ x) ⊎
          -- cons
          (Σ[ gen ∈ Q .snd .mor ]
           Σ[ e' ∈ FQ [ o1 , Q .snd .dom gen ] ]
           ((Q .snd .cod gen , (e' ⋆ₑ ⇑ Q gen))) Eq.≡ x)
        -- The type of subtrees of a constructor
        P : (x : X) → S x → Type _
        P _ = Sum.rec (λ _ → ⊥) (λ _ → Unit)

        -- The index of the subtrees
        inX : ∀ x (s : S x) → P x s → X
        inX x = Sum.elim
          (λ _ → Empty.elim)
          λ (gen , (e' , _)) tt →
            (Q .snd .dom gen , e')

        W : (o : Q .fst) (e : FQ [ o1 , o ]) → Type _
        W = λ o e → IW S P inX (o , e)

        encode : ∀ {o2}{e} → NormalForm e → W o2 e
        encode (cons gen e' Eq.refl Eq.refl nfe') = node (inr (gen , e' , Eq.refl)) λ { tt → encode nfe' }
        encode (nil Eq.refl Eq.refl) = node (inl Eq.refl) Empty.elim

        decode : ∀ {o2}{e} → W o2 e → NormalForm e
        decode (node (inl Eq.refl) subtree) = nil Eq.refl Eq.refl
        decode (node (inr (gen , e' , Eq.refl)) subtree) =
          cons gen e' Eq.refl Eq.refl (decode (subtree tt))
        retracts : ∀ {o2}{e} → (nf : NormalForm {o2 = o2} e)
                 → decode (encode nf) ≡ nf

        retracts (nil Eq.refl Eq.refl) = refl
        retracts (cons gen e' Eq.refl Eq.refl nfe') =
          cong (cons gen e' Eq.refl Eq.refl) (retracts nfe')

        isSetX : isSet X
        isSetX = isSetΣ isSetOb (λ _ → FQ.isSetHom)
        isSetS : ∀ x → isSet (S x)
        isSetS x =
          isSet⊎
            (isProp→isSet (Eq.isSet→isSetEq isSetX))
            (isSetΣ isSetMor
              (λ _ → isSetΣ
                FQ.isSetHom
                (λ _ → isProp→isSet (Eq.isSet→isSetEq isSetX))))

    module _ {o1} where
      private
        S : Section (FQ [ o1 ,-]) (Codomain (SET (ℓ-max ℓC ℓC')))
        S = Free.elimLocal Q (Codomain (SET (ℓ-max ℓC ℓC')))
          ⦃ CodomainReind (SET (ℓ-max ℓC ℓC')) ⦄ (FQ [ o1 ,-]) (record
          { _$gᴰ_ = λ o →
            (Σ _ NormalForm , isSetΣ FQ.isSetHom (λ _ → isSetNormalForm)) , fst
          ; _<$g>ᴰ_ = λ m →
            (λ (e , nf) → e ⋆ₑ ⇑ Q m , cons m e Eq.refl Eq.refl nf) , refl })

      normalizeCod : ∀ {o2} (e : FQ [ o1 , o2 ]) → fiber {A = Σ _ NormalForm} fst e
      normalizeCod = canonicalize {ℓC = ℓC} {ℓC' = ℓ-max ℓC ℓC'} {C = FQ} o1 S
        ((FQ.id , nil Eq.refl Eq.refl) , refl)

      normalForm : ∀ {o2} (e : FQ [ o1 , o2 ]) → List (Q .snd .mor)
      normalForm e = forget (normalizeCod e .fst .snd)

      normalize : ∀ {o2} → (e : FQ [ o1 , o2 ]) → NormalForm e
      normalize e =
        subst NormalForm (normalizeCod e .snd) (normalizeCod e .fst .snd)

-- Consider the free category generated from a graph.

-- This is a very simple sort of language where we have base types and
-- unary function symbols.

module Example1 where
  data OB : Type ℓ-zero where
    a b c : OB

  discreteOB : Discrete OB
  discreteOB = sectionDiscrete {A = ℕ}
    (λ { zero → a ; 1 → b ; (suc (suc _)) → c })
    (λ { a → 0 ; b → 1 ; c → 2 })
    (λ { a → refl ; b → refl ; c → refl })
    discreteℕ

  isSetOB : isSet OB
  isSetOB = Discrete→isSet discreteOB

  data MOR : Type ℓ-zero where
    f g h : MOR

  discreteMOR : Discrete MOR
  discreteMOR = sectionDiscrete {A = ℕ}
    (λ { zero → f ; 1 → g ; (suc (suc _)) → h })
    (λ { f → 0 ; g → 1 ; h → 2 })
    (λ { f → refl ; g → refl ; h → refl })
    discreteℕ

  isSetMOR : isSet MOR
  isSetMOR = Discrete→isSet discreteMOR

  DOM COD : MOR → OB
  DOM f = a
  DOM g = b
  DOM h = a

  COD f = b
  COD g = a
  COD h = a

  QUIVER : Quiver ℓ-zero ℓ-zero
  QUIVER .fst = OB
  QUIVER .snd .mor = MOR
  QUIVER .snd .dom = DOM
  QUIVER .snd .cod = COD

  private
    open Normalization QUIVER
    norm = normalize isSetOB isSetMOR
    _ : forget (norm {c} FQ.id)
        ≡ []
    _ = refl

    -- The following two should be refl without length, but length is
    -- enough.
    _ : length (forget (norm (FQ.id ∘⟨ FQ ⟩ ⇑ QUIVER h)))
        ≡ 1
    _ = refl

    _ : (forget (norm (FQ.id ∘⟨ FQ ⟩ ⇑ QUIVER h)))
        ≡ (h ∷ [])
    _ = refl

    _ : (forget (norm
               ((⇑ QUIVER h ∘⟨ FQ ⟩ (⇑ QUIVER g ∘⟨ FQ ⟩ FQ.id)) ∘⟨ FQ ⟩ ⇑ QUIVER f)))
        ≡ (h ∷ g ∷ f ∷ [])
    _ = refl

    _ : normalForm isSetOB isSetMOR
          ((⇑ QUIVER h ∘⟨ FQ ⟩ (⇑ QUIVER g ∘⟨ FQ ⟩ FQ.id)) ∘⟨ FQ ⟩ ⇑ QUIVER f)
        ≡ h ∷ g ∷ f ∷ []
    _ = refl

    non-triviality : ¬ (FQ.id ≡ ⇑ QUIVER h)
    non-triviality p = 0≠1 (cong (λ e → length (forget (norm e))) p)
      where
        0≠1 : ¬ (0 ≡ 1)
        0≠1 = znots

module Example2 where
  data OB : Type ℓ-zero where
    ⊤ b : OB

  discreteOB : Discrete OB
  discreteOB = sectionDiscrete {A = ℕ}
    (λ { zero → ⊤ ; (suc _) → b })
    (λ { ⊤ → 0 ; b → 1 })
    (λ { ⊤ → refl ; b → refl })
    discreteℕ

  isSetOB : isSet OB
  isSetOB = Discrete→isSet discreteOB

  data MOR : Type ℓ-zero where
    t f : MOR

  discreteMOR : Discrete MOR
  discreteMOR = sectionDiscrete {A = ℕ}
    (λ { zero → f ; (suc _) → t  })
    (λ { f → 0 ; t → 1  })
    (λ { f → refl ; t → refl })
    discreteℕ

  isSetMOR : isSet MOR
  isSetMOR = Discrete→isSet discreteMOR

  DOM COD : MOR → OB
  DOM t = ⊤
  DOM f = ⊤

  COD t = b
  COD f = b

  QUIVER : Quiver ℓ-zero ℓ-zero
  QUIVER .fst = OB
  QUIVER .snd .mor = MOR
  QUIVER .snd .dom = DOM
  QUIVER .snd .cod = COD

  private
    FQ = FreeCat QUIVER
    [t] [f] : FQ [ ⊤ , b ]
    [t] = ⇑ QUIVER t
    [f] = ⇑ QUIVER f

    set-semantics : Functor FQ (SET ℓ-zero)
    set-semantics = Free.rec QUIVER (record { _$g_ = ıo ; _<$g>_ = ım })
      where
      ıo : OB → hSet ℓ-zero
      ıo ⊤ = Unit , isSetUnit
      ıo b = Bool , isSetBool

      ım : ∀ m → ⟨ ıo (DOM m) ⟩ → ⟨ ıo (COD m) ⟩
      ım t x = true
      ım f x = false

    normalize : FQ [ ⊤ , b ] → Bool
    normalize e = (set-semantics ⟪ e ⟫) _

    non-triviality : ¬ ([t] ≡ [f])
    non-triviality p = true≢false (cong normalize p)

    CanonicalForm : OB → hSet ℓ-zero
    CanonicalForm ⊤ = Unit , isSetUnit
    CanonicalForm b = Bool , isSetBool

    quoteCanonicalForm : ∀ {o} → ⟨ CanonicalForm o ⟩ → FQ [ ⊤ , o ]
    quoteCanonicalForm {⊤} _ = FQ .id
    quoteCanonicalForm {b} = if_then [t] else [f]

    canonicalize-b : ∀ (e : FQ [ ⊤ , b ]) → fiber quoteCanonicalForm e
    canonicalize-b = canonicalize {ℓC = ℓ-zero} {ℓC' = ℓ-zero} {C = FQ} ⊤
      Canonicalize (tt , refl)
      where
      Canonicalize : Section (FQ [ ⊤ ,-]) (Codomain (SET ℓ-zero))
      Canonicalize = Free.elimLocal QUIVER (Codomain (SET ℓ-zero))
        ⦃ CodomainReind (SET ℓ-zero) ⦄ (FQ [ ⊤ ,-]) (record
        { _$gᴰ_ = λ o → CanonicalForm o , quoteCanonicalForm
        ; _<$g>ᴰ_ = λ
          { t → (λ _ → true) , funExt λ _ → sym (FQ .⋆IdL _)
          ; f → (λ _ → false) , funExt λ _ → sym (FQ .⋆IdL _)
          } })

    decide : FQ [ ⊤ , b ] → Bool
    decide e = canonicalize-b e .fst

    module Examples where
      _ : decide ((FQ .id ⋆⟨ FQ ⟩ [t]) ⋆⟨ FQ ⟩ FQ .id) ≡ true
      _ = refl

      _ : decide (FQ .id ⋆⟨ FQ ⟩ (FQ .id ⋆⟨ FQ ⟩ [f])) ≡ false
      _ = refl
