module Cubical.Foundations.Equiv.Dependent.ReindOver where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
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
contrReindOver contrQ .reind⟨_⟩ {b' = b'} _ _ = contrQ b' .fst
contrReindOver contrQ .reind-filler e q =
  isProp→PathP (λ i → isContr→isProp (contrQ (e i))) _ _

pathReindOver : (L R : B → A) → ReindOver (λ b → L b ≡ R b)
pathReindOver L R .reind⟨_⟩ e p = sym (cong L e) ∙∙ p ∙∙ cong R e
pathReindOver L R .reind-filler e p =
  doubleCompPath-filler (sym (cong L e)) p (cong R e)

squareReindOver : (L : X → A) (R : X → B → A)
  → ReindOver (λ b → Σ[ x ∈ X ] (L x ≡ R x b))
squareReindOver L R .reind⟨_⟩ e (x , p) = x , p ∙ cong (R x) e
squareReindOver L R .reind-filler e (x , p) =
  ΣPathP (refl , compPath-filler p (cong (R x) e))

module _ {Q : B → Type ℓQ} {R : Σ B Q → Type ℓR}
  (rQ : ReindOver Q) (rR : ReindOver R) where
  ΣReindOver : ReindOver (λ b → Σ (Q b) (λ q → R (b , q)))
  ΣReindOver .reind⟨_⟩ e (q , r) =
    rQ .reind⟨_⟩ e q , rR .reind⟨_⟩ (ΣPathP (e , rQ .reind-filler e q)) r
  ΣReindOver .reind-filler e (q , r) i =
    rQ .reind-filler e q i
    , rR .reind-filler (ΣPathP (e , rQ .reind-filler e q)) r i

module _ {Q : A → Type ℓQ} (g : A' → A) (rQ : ReindOver Q) where
  reindexReindOver : ReindOver (λ a' → Q (g a'))
  reindexReindOver .reind⟨_⟩ e = rQ .reind⟨_⟩ (cong g e)
  reindexReindOver .reind-filler e = rQ .reind-filler (cong g e)

module _ {Q : B → Type ℓQ} {R : B → Type ℓR}
  (rQ : ReindOver Q) (rR : ReindOver R) where
  ×ReindOver : ReindOver (λ b → Q b × R b)
  ×ReindOver = ΣReindOver rQ (reindexReindOver fst rR)

module _ {R : X → B → Type ℓR} (rR : ∀ x → ReindOver (R x)) where
  ΠReindOver : ReindOver (λ b → ∀ x → R x b)
  ΠReindOver .reind⟨_⟩ e h x = rR x .reind⟨_⟩ e (h x)
  ΠReindOver .reind-filler e h i x = rR x .reind-filler e (h x) i

  ImplicitΠReindOver : ReindOver (λ b → ∀ {x} → R x b)
  ImplicitΠReindOver .reind⟨_⟩ e h {x} = rR x .reind⟨_⟩ e h
  ImplicitΠReindOver .reind-filler e h i {x} = rR x .reind-filler e h i

module _ {Q : B → Type ℓQ} {R : B → Type ℓR}
  (isom : ∀ b → Iso (Q b) (R b)) (rQ : ReindOver Q) where
  IsoReindOver : ReindOver R
  IsoReindOver .reind⟨_⟩ {b' = b'} e r =
    isom b' .Iso.fun (rQ .reind⟨_⟩ e (isom _ .Iso.inv r))
  IsoReindOver .reind-filler {b} e r =
    sym (isom b .Iso.sec r)
    ◁ λ i → isom (e i) .Iso.fun (rQ .reind-filler e (isom b .Iso.inv r) i)

PathCoyoneda : (Q : A → Type ℓQ) → A → Type _
PathCoyoneda {A = A} Q a = Σ[ a' ∈ A ] (a ≡ a') × Q a'

module _ {Q : A → Type ℓQ} where
  pathCoyonedaReindOver : ReindOver (PathCoyoneda Q)
  pathCoyonedaReindOver .reind⟨_⟩ e (a' , p , q) = a' , sym e ∙ p , q
  pathCoyonedaReindOver .reind-filler e (a' , p , q) i =
    a' , compPath-filler' (sym e) p i , q

module _ {P : X → Type ℓP} {Q : Y → Type ℓQ} where
  funPathCoyonedaReindOver :
    ReindOver (λ (g : X → Y) → ∀ x → P x → PathCoyoneda Q (g x))
  funPathCoyonedaReindOver = ΠReindOver λ x → ΠReindOver λ _ →
    reindexReindOver (λ g → g x) pathCoyonedaReindOver

  private
    module funPathCoyoneda = ReindOver funPathCoyonedaReindOver

  _ : ∀ {g g' : X → Y} (e : g ≡ g') (h : ∀ x → P x → PathCoyoneda Q (g x))
    x px
    → funPathCoyoneda.reind⟨ e ⟩ h x px
      ≡ (h x px .fst , sym (cong (λ g → g x) e) ∙ h x px .snd .fst
        , h x px .snd .snd)
  _ = λ e h x px → refl
