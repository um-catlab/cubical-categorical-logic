{-

  ω-sets displayed over sets, presented as the comma category Ev₀ ↓ SET:
  an object over a set X is an ω-set A with a function A 0 → X.

  Since Ev₀ ⊣ Δ this is equivalent to Codomain (ωSET) reindexed along Δ
  (Codomain.ωSets), but squares only need checking at stage 0 and later
  is "prepend the base" instead of a pullback.

-}
{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.ωSets.Alt where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Sigma
open import Cubical.Data.Nat
open import Cubical.Data.Unit
import Cubical.Data.Equality as Eq

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.BinProduct using (Sym ; _×F_)
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.TotalCategory using (∫C)
open import Cubical.Categories.Instances.ωSet
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Functor.More using (Idᴰ)
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.FixedPoint
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.Arrow.Base using (Arrow)
open import Cubical.Categories.Displayed.Instances.TotalCategory using (∫Cᴰ)
open import Cubical.Categories.Displayed.Instances.Reindex.Eq.Base
open import Cubical.Categories.Displayed.Instances.Weaken.Base
open import Cubical.Categories.Displayed.Instances.Weaken.Properties
  using (∫wk→×)

open Functor
open Functorᴰ
open NatTrans
open NatTransᴰ
open Iso
open PshHom
open PshIso

module _ (ℓ : Level) where
  Ev₀ : Functor (ωSET ℓ) (SET ℓ)
  Ev₀ .F-ob A = A .fst .fst 0 , A .snd 0
  Ev₀ .F-hom k = k .fst 0
  Ev₀ .F-id = refl
  Ev₀ .F-seq f g = refl

  Ev₀Arrow : Categoryᴰ (∫C (weaken (SET ℓ) (ωSET ℓ))) ℓ ℓ
  Ev₀Arrow = EqReindex.reindex (Arrow (SET ℓ))
    ((Ev₀ ×F Id) ∘F Sym ∘F ∫wk→×) Eq.refl λ _ _ → Eq.refl

  ωSETᴰ : Categoryᴰ (SET ℓ) (ℓ-suc ℓ) ℓ
  ωSETᴰ = ∫Cᴰ (weaken (SET ℓ) (ωSET ℓ)) Ev₀Arrow

  private
    module ωSETᴰ = Categoryᴰ ωSETᴰ

  _ : ∀ {X} → ωSETᴰ.ob[ X ]
    ≡ (Σ[ A ∈ ωSet ℓ ] (A .fst .fst 0 → ⟨ X ⟩))
  _ = refl

  _ : ∀ {X Y} {h : ⟨ X ⟩ → ⟨ Y ⟩} {a : ωSETᴰ.ob[ X ]} {b : ωSETᴰ.ob[ Y ]}
    → ωSETᴰ.Hom[ h ][ a , b ]
      ≡ (Σ[ k ∈ ωHom (a .fst .fst) (b .fst .fst) ]
          ((λ z → b .snd (k .fst 0 z)) ≡ (λ z → h (a .snd z))))
  _ = refl

  _ : ∀ {X Y Z} {f : ⟨ X ⟩ → ⟨ Y ⟩} {g : ⟨ Y ⟩ → ⟨ Z ⟩}
    {a : ωSETᴰ.ob[ X ]} {b : ωSETᴰ.ob[ Y ]} {c : ωSETᴰ.ob[ Z ]}
    (φ : ωSETᴰ.Hom[ f ][ a , b ]) (ψ : ωSETᴰ.Hom[ g ][ b , c ])
    → (φ ωSETᴰ.⋆ᴰ ψ) .fst .fst ≡ (λ n z → ψ .fst .fst n (φ .fst .fst n z))
  _ = λ φ ψ → refl

  ωSETᴰ≡ : ∀ {X Y} {h h' : ⟨ X ⟩ → ⟨ Y ⟩}
    {a : ωSETᴰ.ob[ X ]} {b : ωSETᴰ.ob[ Y ]} (q : h ≡ h')
    {φ : ωSETᴰ.Hom[ h ][ a , b ]} {ψ : ωSETᴰ.Hom[ h' ][ a , b ]}
    → φ .fst .fst ≡ ψ .fst .fst
    → PathP (λ i → ωSETᴰ.Hom[ q i ][ a , b ]) φ ψ
  ωSETᴰ≡ {b = b} q {φ} {ψ} p i .fst =
    ωHom≡ {Y = b .fst} {f = φ .fst} {g = ψ .fst} p i
  ωSETᴰ≡ {Y = Y} {a = a} {b = b} q {φ} {ψ} p i .snd =
    isProp→PathP
      (λ i → isSetΠ (λ _ → Y .snd)
        (λ z → b .snd (p i 0 z)) (λ z → q i (a .snd z)))
      (φ .snd) (ψ .snd) i

  open ChosenReind
  open ChosenReindCategoryᴰ using (chosenReind)

  ωSETCod : ChosenReindCategoryᴰ (SET ℓ) (ℓ-suc ℓ) ℓ
  ωSETCod .ChosenReindCategoryᴰ.Cᴰ = ωSETᴰ
  ωSETCod .chosenReind .reind⟨_⟩ e φ .fst = φ .fst
  ωSETCod .chosenReind .reind⟨_⟩ {a = a} e φ .snd =
    φ .snd ∙ cong (λ h z → h (a .snd z)) e
  ωSETCod .chosenReind .reind-filler e φ = ωSETᴰ≡ e refl

  private
    module ωSETᴰFibers = Fibers ωSETᴰ

  ωSETᴰ-reind-fst : ∀ {X Y} {f g : ⟨ X ⟩ → ⟨ Y ⟩}
    {a : ωSETᴰ.ob[ X ]} {b : ωSETᴰ.ob[ Y ]} (e : f ≡ g)
    (φ : ωSETᴰ.Hom[ f ][ a , b ])
    → ωSETᴰFibers.reind e φ .fst ≡ φ .fst
  ωSETᴰ-reind-fst e φ =
    cong (λ z → z .snd .fst) (sym (ωSETᴰFibers.reind-filler e))

-- Restriction all the way down to stage 0
module _ {ℓ : Level} where
  π^ : (A : ωType ℓ) → ∀ n → A .fst n → A .fst 0
  π^ A zero a = a
  π^ A (suc n) a = π^ A n (A .snd n a)

  π^-Δ : ∀ {X : Type ℓ} n (x : X) → π^ (Δ X) n x ≡ x
  π^-Δ zero x = refl
  π^-Δ (suc n) x = π^-Δ n x

  ωHom-π^ : ∀ {A B : ωType ℓ} (k : ωHom A B) n a
    → k .fst 0 (π^ A n a) ≡ π^ B n (k .fst n a)
  ωHom-π^ k zero a = refl
  ωHom-π^ {A = A} {B = B} k (suc n) a =
    ωHom-π^ k n (A .snd n a) ∙ cong (π^ B n) (sym (k .snd n a _ refl))

  private
    module ωSETᴰ = Categoryᴰ (ωSETᴰ ℓ)

  -- a morphism's square, which lives at stage 0, seen from stage n
  sq^ : ∀ {X Y} {h : ⟨ X ⟩ → ⟨ Y ⟩}
    {a : ωSETᴰ.ob[ X ]} {b : ωSETᴰ.ob[ Y ]} (φ : ωSETᴰ.Hom[ h ][ a , b ]) n z
    → b .snd (π^ (b .fst .fst) n (φ .fst .fst n z))
      ≡ h (a .snd (π^ (a .fst .fst) n z))
  sq^ {a = a} {b = b} φ n z =
    cong (b .snd) (sym (ωHom-π^ (φ .fst) n z))
    ∙ funExt⁻ (φ .snd) (π^ (a .fst .fst) n z)

-- Later: put the base at stage 0 and shift everything else up, with the
-- display map as the new first restriction.
module _ {ℓ : Level} where
  private
    module ωSETᴰ = Categoryᴰ (ωSETᴰ ℓ)

  module _ {X : hSet ℓ} (a : ωSETᴰ.ob[ X ]) where
    ▷ᴰT : ωType ℓ
    ▷ᴰT .fst zero = ⟨ X ⟩
    ▷ᴰT .fst (suc n) = a .fst .fst .fst n
    ▷ᴰT .snd zero = a .snd
    ▷ᴰT .snd (suc n) = a .fst .fst .snd n

    ▷ᴰ : ωSETᴰ.ob[ X ]
    ▷ᴰ .fst .fst = ▷ᴰT
    ▷ᴰ .fst .snd zero = X .snd
    ▷ᴰ .fst .snd (suc n) = a .fst .snd n
    ▷ᴰ .snd x = x

    nextᴰ : ωSETᴰ.Hom[ (λ x → x) ][ a , ▷ᴰ ]
    nextᴰ .fst .fst zero = a .snd
    nextᴰ .fst .fst (suc n) = a .fst .fst .snd n
    nextᴰ .fst .snd zero x x' e = cong (a .snd) e
    nextᴰ .fst .snd (suc n) x x' e = cong (a .fst .fst .snd n) e
    nextᴰ .snd = refl

  module _ {X Y : hSet ℓ} {h : ⟨ X ⟩ → ⟨ Y ⟩}
    {a : ωSETᴰ.ob[ X ]} {b : ωSETᴰ.ob[ Y ]}
    (φ : ωSETᴰ.Hom[ h ][ a , b ]) where
    ▷ᴰHom : ωSETᴰ.Hom[ h ][ ▷ᴰ a , ▷ᴰ b ]
    ▷ᴰHom .fst .fst zero = h
    ▷ᴰHom .fst .fst (suc n) = φ .fst .fst n
    ▷ᴰHom .fst .snd zero x x' e = funExt⁻ (φ .snd) x ∙ cong h e
    ▷ᴰHom .fst .snd (suc n) = φ .fst .snd n
    ▷ᴰHom .snd = refl

  ▷ⱽωSETᴰ : Functorⱽ (ωSETᴰ ℓ) (ωSETᴰ ℓ)
  ▷ⱽωSETᴰ .F-obᴰ = ▷ᴰ
  ▷ⱽωSETᴰ .F-homᴰ = ▷ᴰHom
  ▷ⱽωSETᴰ .F-idᴰ =
    ωSETᴰ≡ ℓ refl (funExt λ { zero → refl ; (suc n) → refl })
  ▷ⱽωSETᴰ .F-seqᴰ φ ψ =
    ωSETᴰ≡ ℓ refl (funExt λ { zero → refl ; (suc n) → refl })

  nextωSETᴰ : NatTransᴰ (idTrans Id) Idᴰ ▷ⱽωSETᴰ
  nextωSETᴰ .N-obᴰ = nextᴰ
  nextωSETᴰ .N-homᴰ {f = h} φ = ωSETᴰ≡ ℓ (idTrans (Id {C = SET ℓ}) .N-hom h)
    (funExt λ { zero → φ .snd
              ; (suc n) → funExt λ z → φ .fst .snd n z _ refl })

-- Terminals: the constant ω-set on the base
module _ {ℓ : Level} where
  private
    module ωSETᴰ = Categoryᴰ (ωSETᴰ ℓ)

  TerminalsⱽωSETᴰ : Terminalsⱽ (ωSETᴰ ℓ)
  TerminalsⱽωSETᴰ X .fst = (Δ ⟨ X ⟩ , λ _ → X .snd) , λ x → x
  TerminalsⱽωSETᴰ X .snd .trans .N-ob _ _ = tt
  TerminalsⱽωSETᴰ X .snd .trans .N-hom _ _ _ _ = refl
  TerminalsⱽωSETᴰ X .snd .nIso (Γ , c , k) .fst _ .fst .fst n z =
    k (c .snd (π^ (c .fst .fst) n z))
  TerminalsⱽωSETᴰ X .snd .nIso (Γ , c , k) .fst _ .fst .snd n z z' e =
    cong (λ w → k (c .snd (π^ (c .fst .fst) n w))) e
  TerminalsⱽωSETᴰ X .snd .nIso (Γ , c , k) .fst _ .snd = refl
  TerminalsⱽωSETᴰ X .snd .nIso _ .snd .fst _ = refl
  TerminalsⱽωSETᴰ X .snd .nIso _ .snd .snd h = ωSETᴰ≡ ℓ refl
    (funExt λ n → funExt λ z → sym (sq^ h n z) ∙ π^-Δ n _)

-- Cartesian lifts: pull every stage back along the base map
module _ {ℓ : Level} where
  private
    module ωSETᴰ = Categoryᴰ (ωSETᴰ ℓ)

  module _ {X : hSet ℓ} (q : ωSETᴰ.ob[ X ]) (Y : hSet ℓ)
    (f : ⟨ Y ⟩ → ⟨ X ⟩) where
    private
      A = q .fst .fst

    LiftT : ωType ℓ
    LiftT .fst n =
      Σ[ (a , y) ∈ A .fst n × ⟨ Y ⟩ ] q .snd (π^ A n a) ≡ f y
    LiftT .snd n ((a , y) , e) = (A .snd n a , y) , e

    LiftT≡ : ∀ {n} {w w' : LiftT .fst n} → w .fst ≡ w' .fst → w ≡ w'
    LiftT≡ = Σ≡Prop λ _ → X .snd _ _

    π^-LiftT : ∀ n (w : LiftT .fst n) → π^ LiftT n w .fst .snd ≡ w .fst .snd
    π^-LiftT zero w = refl
    π^-LiftT (suc n) w = π^-LiftT n (LiftT .snd n w)

    Liftω : ωSETᴰ.ob[ Y ]
    Liftω .fst .fst = LiftT
    Liftω .fst .snd n = isSetΣ (isSet× (q .fst .snd n) (Y .snd))
      λ _ → isProp→isSet (X .snd _ _)
    Liftω .snd w = w .fst .snd

    private
      isos : ∀ ((Γ , c , g) : (ωSETᴰ ℓ / (SET ℓ [-, Y ])) .Category.ob)
        → Iso (ωSETᴰ.Hom[ g ][ c , Liftω ])
              (ωSETᴰ.Hom[ (λ z → f (g z)) ][ c , q ])
      isos _ .fun h .fst .fst n z = h .fst .fst n z .fst .fst
      isos _ .fun h .fst .snd n z z' e =
        cong (λ w → w .fst .fst) (h .fst .snd n z z' e)
      isos _ .fun h .snd = funExt λ z →
        h .fst .fst 0 z .snd ∙ cong f (funExt⁻ (h .snd) z)
      isos (Γ , c , g) .inv h .fst .fst n z =
        (h .fst .fst n z , g (c .snd (π^ (c .fst .fst) n z))) , sq^ h n z
      isos (Γ , c , g) .inv h .fst .snd n z z' e = LiftT≡
        (≡-× (h .fst .snd n z z' e)
          (cong (λ w → g (c .snd (π^ (c .fst .fst) n w))) e))
      isos _ .inv h .snd = refl
      isos _ .sec h = ωSETᴰ≡ ℓ refl refl
      isos _ .ret h = ωSETᴰ≡ ℓ refl (funExt λ n → funExt λ z → LiftT≡
        (≡-× refl (sym (sq^ h n z) ∙ π^-LiftT n (h .fst .fst n z))))

    CartesianLiftωSETᴰ : CartesianLift (ωSETᴰ ℓ) f q
    CartesianLiftωSETᴰ .fst = Liftω
    CartesianLiftωSETᴰ .snd = Isos→PshIso isos λ _ _ _ h →
      ωSETᴰ≡ ℓ refl
        ( cong (λ k n z → k .fst n z .fst .fst) (ωSETᴰ-reind-fst ℓ _ _)
        ∙ sym (cong fst (ωSETᴰ-reind-fst ℓ _ _)))

  isFibrationωSETᴰ : isFibration (ωSETᴰ ℓ)
  isFibrationωSETᴰ q Y f = CartesianLiftωSETᴰ q Y f

-- Guarded fixed points, one stage at a time
module _ {ℓ : Level} where
  private
    module Cod = Fibers (ωSETᴰ ℓ)

  module _ {X : hSet ℓ} {a : Cod.ob[ X ]}
    (f : Cod.v[ X ] [ ▷ᴰ a , a ]) where
    private
      A = a .fst .fst

      gfixᴰ-it : ∀ n → ⟨ X ⟩ → A .fst n
      gfixᴰ-it zero x = f .fst .fst zero x
      gfixᴰ-it (suc n) x = f .fst .fst (suc n) (gfixᴰ-it n x)

      gfixᴰ-nat : ∀ n x → A .snd n (gfixᴰ-it (suc n) x) ≡ gfixᴰ-it n x
      gfixᴰ-nat zero x = f .fst .snd zero _ _ (funExt⁻ (f .snd) x)
      gfixᴰ-nat (suc n) x = f .fst .snd (suc n) _ _ (gfixᴰ-nat n x)

      gfixᴰ : Cod.v[ X ] [ TerminalsⱽωSETᴰ X .fst , a ]
      gfixᴰ .fst .fst = gfixᴰ-it
      gfixᴰ .fst .snd n x x' e = gfixᴰ-nat n x ∙ cong (gfixᴰ-it n) e
      gfixᴰ .snd = f .snd

    guarded-fixed-pointsⱽωSETᴰ : fixed-pointⱽ (ωSETᴰ ℓ) X
      (TerminalsⱽωSETᴰ X .fst) (nextᴰ a Cod.⋆ⱽ f)
    guarded-fixed-pointsⱽωSETᴰ .fst = gfixᴰ
    guarded-fixed-pointsⱽωSETᴰ .snd = ωSETᴰ≡ ℓ refl
      ( cong fst (ωSETᴰ-reind-fst ℓ _ (gfixᴰ Cod.⋆ᴰ (nextᴰ a Cod.⋆ⱽ f)))
      ∙ cong (λ k n x → k .fst n (gfixᴰ-it n x))
          (ωSETᴰ-reind-fst ℓ _ (nextᴰ a Cod.⋆ᴰ f))
      ∙ funExt λ { zero → funExt λ x →
                     cong (f .fst .fst zero) (funExt⁻ (f .snd) x)
                 ; (suc n) → funExt λ x →
                     cong (f .fst .fst (suc n)) (gfixᴰ-nat n x) })

  ωSETCod-Guarded : GuardedLogic (SET ℓ) (ℓ-suc ℓ) ℓ
  ωSETCod-Guarded .GuardedLogic.chosenReindCᴰ = ωSETCod ℓ
  ωSETCod-Guarded .GuardedLogic.▷ⱽ = ▷ⱽωSETᴰ
  ωSETCod-Guarded .GuardedLogic.next = nextωSETᴰ
  ωSETCod-Guarded .GuardedLogic.isFibCᴰ = isFibrationωSETᴰ
  ωSETCod-Guarded .GuardedLogic.termⱽ = TerminalsⱽωSETᴰ
  ωSETCod-Guarded .GuardedLogic.gfpⱽ = guarded-fixed-pointsⱽωSETᴰ
