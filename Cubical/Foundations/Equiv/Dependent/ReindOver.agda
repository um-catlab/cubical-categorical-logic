module Cubical.Foundations.Equiv.Dependent.ReindOver where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Sigma
open import Cubical.Data.Sum as ⊎ using (_⊎_ ; inl ; inr)
open import Cubical.Foundations.Equiv.Dependent.More

private
  variable
    ℓA ℓA' ℓB ℓX ℓY ℓP ℓQ ℓR : Level
    A : Type ℓA
    A' : Type ℓA'
    B : Type ℓB
    X : Type ℓX
    Y : Type ℓY

open ReindOver

contrReindOver : {Q : B → Type ℓQ} → (∀ b → isContr (Q b)) → ReindOver Q
contrReindOver contrQ .reind {b' = b'} _ _ = contrQ b' .fst
contrReindOver contrQ .reind-filler e q =
  isProp→PathP (λ i → isContr→isProp (contrQ (e i))) _ _

pathReindOver : (L R : B → A) → ReindOver (λ b → L b ≡ R b)
pathReindOver L R .reind e p = sym (cong L e) ∙∙ p ∙∙ cong R e
pathReindOver L R .reind-filler e p =
  doubleCompPath-filler (sym (cong L e)) p (cong R e)

module _ {Q : B → Type ℓQ} (rQ : ReindOver Q) where
  private
    module Q = ReindOver rQ

  reindOver-refl : ∀ {b} (q : Q b) → Q.reind refl q ≡ q
  reindOver-refl q i = Q.reind-filler refl q (~ i)

  reindOver-irrel : isSet B → ∀ {b b'} {e e' : b ≡ b'} (q : Q b)
    → Q.reind e q ≡ Q.reind e' q
  reindOver-irrel isSetB q = cong (λ e → Q.reind e q) (isSetB _ _ _ _)

fiberReindOver : (f : X → B) → ReindOver (fiber f)
fiberReindOver f .reind e (x , p) = x , p ∙ e
fiberReindOver f .reind-filler e (x , p) i = x , compPath-filler p e i

module _ {Q : B → Type ℓQ} {R : Σ B Q → Type ℓR}
  (rQ : ReindOver Q) (rR : ReindOver R) where
  ΣReindOver : ReindOver (λ b → Σ (Q b) (λ q → R (b , q)))
  ΣReindOver .reind e (q , r) =
    rQ .reind e q , rR .reind (ΣPathP (e , rQ .reind-filler e q)) r
  ΣReindOver .reind-filler e (q , r) i =
    rQ .reind-filler e q i
    , rR .reind-filler (ΣPathP (e , rQ .reind-filler e q)) r i

module _ {Q : A → Type ℓQ} (g : A' → A) (rQ : ReindOver Q) where
  reindexReindOver : ReindOver (λ a' → Q (g a'))
  reindexReindOver .reind e = rQ .reind (cong g e)
  reindexReindOver .reind-filler e = rQ .reind-filler (cong g e)

module _ {Q : B → Type ℓQ} {R : B → Type ℓR}
  (rQ : ReindOver Q) (rR : ReindOver R) where
  ×ReindOver : ReindOver (λ b → Q b × R b)
  ×ReindOver = ΣReindOver rQ (reindexReindOver fst rR)

module _ {R : X → B → Type ℓR} (rR : ∀ x → ReindOver (R x)) where
  ΠReindOver : ReindOver (λ b → ∀ x → R x b)
  ΠReindOver .reind e h x = rR x .reind e (h x)
  ΠReindOver .reind-filler e h i x = rR x .reind-filler e (h x) i

  ImplicitΠReindOver : ReindOver (λ b → ∀ {x} → R x b)
  ImplicitΠReindOver .reind e h {x} = rR x .reind e h
  ImplicitΠReindOver .reind-filler e h i {x} = rR x .reind-filler e h i

module _ {Q : B → Type ℓQ} {R : B → Type ℓR}
  (isom : ∀ b → Iso (Q b) (R b)) (rQ : ReindOver Q) where
  IsoReindOver : ReindOver R
  IsoReindOver .reind {b' = b'} e r =
    isom b' .Iso.fun (rQ .reind e (isom _ .Iso.inv r))
  IsoReindOver .reind-filler {b} e r =
    sym (isom b .Iso.sec r)
    ◁ λ i → isom (e i) .Iso.fun (rQ .reind-filler e (isom b .Iso.inv r) i)

module _ {Q : B → Type ℓQ} {R : B → Type ℓR}
  (rQ : ReindOver Q) (rR : ReindOver R) where
  private
    module Q = ReindOver rQ
    module R = ReindOver rR

  ⊎ReindOver : ReindOver (λ b → Q b ⊎ R b)
  ⊎ReindOver .reind e = ⊎.map (Q.reind e) (R.reind e)
  ⊎ReindOver .reind-filler e (inl q) i = inl (Q.reind-filler e q i)
  ⊎ReindOver .reind-filler e (inr r) i = inr (R.reind-filler e r i)

  →ReindOver : ReindOver (λ b → Q b → R b)
  →ReindOver .reind e g q = R.reind e (g (Q.reind (sym e) q))
  →ReindOver .reind-filler e g =
    funExtDep {A = λ i → Q (e i)} {B = λ i _ → R (e i)} λ {q₀} {q₁} sq →
      cong g (sym (fromPathP (symP sq)) ∙ fromPathP (Q.reind-filler (sym e) q₁))
      ◁ R.reind-filler e _

module _ (f : X → B) (F : X → Type ℓP) where
  ΣAlong : B → Type _
  ΣAlong = fiber (λ (xu : Σ X F) → f (xu .fst))

  ΣAlongReindOver : ReindOver ΣAlong
  ΣAlongReindOver = fiberReindOver _

  ΠAlong : B → Type _
  ΠAlong b = ∀ x → f x ≡ b → F x

  ΠAlongReindOver : ReindOver ΠAlong
  ΠAlongReindOver .reind e h x p = h x (p ∙ sym e)
  ΠAlongReindOver .reind-filler e h i x =
    funExtDep {A = λ i → f x ≡ e i} {B = λ _ _ → F x}
      (λ sq → cong (h x) (PathP→compPathR sq ∙ sym (lUnit _))) i

module _ {f : X → B} {F : X → Type ℓP} {G : B → Type ℓQ}
  (rG : ReindOver G) where
  private
    module G = ReindOver rG

  ΣAlongIso : Iso (∀ b → ΣAlong f F b → G b) (∀ x → F x → G (f x))
  ΣAlongIso .Iso.fun h x u = h (f x) ((x , u) , refl)
  ΣAlongIso .Iso.inv k b ((x , u) , p) = G.reind p (k x u)
  ΣAlongIso .Iso.sec k i x u = reindOver-refl rG (k x u) i
  ΣAlongIso .Iso.ret h = funExt λ b → funExt λ { ((x , u) , p) →
    sym (fromPathP (G.reind-filler p _))
    ∙ fromPathP (λ i → h (p i) ((x , u) , λ j → p (i ∧ j))) }

  ΠAlongIso : Iso (∀ x → G (f x) → F x) (∀ b → G b → ΠAlong f F b)
  ΠAlongIso .Iso.fun k b g x p = k x (G.reind (sym p) g)
  ΠAlongIso .Iso.inv h x g = h (f x) g x refl
  ΠAlongIso .Iso.sec h i b g x p =
    h (p i) (symP (G.reind-filler (sym p) g) i) x (λ j → p (i ∧ j))
  ΠAlongIso .Iso.ret k i x g = k x (reindOver-refl rG g i)

module _ {Q : A → Type ℓQ} (rQ : ReindOver Q) {a : A} where
  private
    module Q = ReindOver rQ

  coYonedaIso : Iso (ΣAlong (λ a → a) Q a) (Q a)
  coYonedaIso .Iso.fun ((a' , q) , p) = Q.reind p q
  coYonedaIso .Iso.inv q = (a , q) , refl
  coYonedaIso .Iso.sec = reindOver-refl rQ
  coYonedaIso .Iso.ret ((a' , q) , p) i =
    (p (~ i) , Q.reind-filler p q (~ i)) , λ j → p (~ i ∨ j)
