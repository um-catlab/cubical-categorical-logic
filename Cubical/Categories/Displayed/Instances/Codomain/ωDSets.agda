{-

  ω-disciplined sets displayed over sets: an object over a set X is an
  ω-disciplined set A (Instances.ωDSet) with a function
  A 0 → X, as in Codomain.ωSets.Alt.

  The limit of each construction is chosen: the limit of a constant
  ω-set is the set itself, later does not change the limit, and the
  limit of a reindexing is a pullback of the limit.

-}
{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.ωDSets where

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
open import Cubical.Categories.Instances.ωDSet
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
import Cubical.Categories.Displayed.Instances.Codomain.ωSets.Alt as Alt
open Alt using (π^ ; π^-Δ)

open Category
open Functor
open Functorᴰ
open NatTrans
open NatTransᴰ
open Iso
open PshHom
open PshIso

module _ {ℓ : Level} where
  open LimCone

  c-π^ : ∀ {L : Type ℓ} {A : ωType ℓ} (D : LimCone L A) n a
    → π^ A n (D .c n a) ≡ D .c 0 a
  c-π^ D zero a = refl
  c-π^ {A = A} D (suc n) a = cong (π^ A n) (D .cπ n a) ∙ c-π^ D n a

module _ (ℓ : Level) where
  open LimCone

  Ev₀Arrow : Categoryᴰ (∫C (weaken (SET ℓ) (ωDSET ℓ))) ℓ ℓ
  Ev₀Arrow = EqReindex.reindex (Arrow (SET ℓ))
    ((Ev₀ ℓ ×F Id) ∘F Sym ∘F ∫wk→×) Eq.refl λ _ _ → Eq.refl

  ωDSETᴰ : Categoryᴰ (SET ℓ) (ℓ-suc ℓ) ℓ
  ωDSETᴰ = ∫Cᴰ (weaken (SET ℓ) (ωDSET ℓ)) Ev₀Arrow

  private
    module ωDSETᴰ = Categoryᴰ ωDSETᴰ

  _ : ∀ {X} → ωDSETᴰ.ob[ X ]
    ≡ (Σ[ A ∈ ωDSet ℓ ] (A .fst .snd .fst .fst 0 → ⟨ X ⟩))
  _ = refl

  _ : ∀ {X Y} {h : ⟨ X ⟩ → ⟨ Y ⟩} {a : ωDSETᴰ.ob[ X ]} {b : ωDSETᴰ.ob[ Y ]}
    → ωDSETᴰ.Hom[ h ][ a , b ]
      ≡ (Σ[ k ∈ ωDSET ℓ [ a .fst , b .fst ] ]
          ((λ z → b .snd (k .fst .snd .fst 0 z)) ≡ (λ z → h (a .snd z))))
  _ = refl

  ωDSETᴰ≡ : ∀ {X Y} {h h' : ⟨ X ⟩ → ⟨ Y ⟩}
    {a : ωDSETᴰ.ob[ X ]} {b : ωDSETᴰ.ob[ Y ]} (q : h ≡ h')
    {φ : ωDSETᴰ.Hom[ h ][ a , b ]} {ψ : ωDSETᴰ.Hom[ h' ][ a , b ]}
    → φ .fst .fst .snd .fst ≡ ψ .fst .fst .snd .fst
    → φ .fst .fst .fst ≡ ψ .fst .fst .fst
    → PathP (λ i → ωDSETᴰ.Hom[ q i ][ a , b ]) φ ψ
  ωDSETᴰ≡ {a = a} {b = b} q {φ} {ψ} p p∞ i .fst =
    ωDHom≡ ℓ {A = a .fst} {B = b .fst} {f = φ .fst} {g = ψ .fst} p∞ p i
  ωDSETᴰ≡ {Y = Y} {a = a} {b = b} q {φ} {ψ} p p∞ i .snd =
    isProp→PathP
      (λ i → isSetΠ (λ _ → Y .snd)
        (λ z → b .snd (p i 0 z)) (λ z → q i (a .snd z)))
      (φ .snd) (ψ .snd) i

  -- the limit component is determined by the finite stages
  ωDSETᴰ≡ω : ∀ {X Y} {h h' : ⟨ X ⟩ → ⟨ Y ⟩}
    {a : ωDSETᴰ.ob[ X ]} {b : ωDSETᴰ.ob[ Y ]} (q : h ≡ h')
    {φ : ωDSETᴰ.Hom[ h ][ a , b ]} {ψ : ωDSETᴰ.Hom[ h' ][ a , b ]}
    → φ .fst .fst .snd .fst ≡ ψ .fst .fst .snd .fst
    → PathP (λ i → ωDSETᴰ.Hom[ q i ][ a , b ]) φ ψ
  ωDSETᴰ≡ω {a = a} {b = b} q {φ} {ψ} p = ωDSETᴰ≡ q p
    (funExt λ z → c-mono (b .fst .fst .snd) (b .fst .snd) λ n →
      φ .fst .snd n z
      ∙ (λ i → p i n (a .fst .snd .c n z))
      ∙ sym (ψ .fst .snd n z))

  open ChosenReind
  open ChosenReindCategoryᴰ using (chosenReind)

  ωDSETCod : ChosenReindCategoryᴰ (SET ℓ) (ℓ-suc ℓ) ℓ
  ωDSETCod .ChosenReindCategoryᴰ.Cᴰ = ωDSETᴰ
  ωDSETCod .chosenReind .reind⟨_⟩ e φ .fst = φ .fst
  ωDSETCod .chosenReind .reind⟨_⟩ {a = a} e φ .snd =
    φ .snd ∙ cong (λ h z → h (a .snd z)) e
  ωDSETCod .chosenReind .reind-filler e φ = ωDSETᴰ≡ e refl refl

  private
    module ωDSETᴰFibers = Fibers ωDSETᴰ

  ωDSETᴰ-reind-fst : ∀ {X Y} {f g : ⟨ X ⟩ → ⟨ Y ⟩}
    {a : ωDSETᴰ.ob[ X ]} {b : ωDSETᴰ.ob[ Y ]} (e : f ≡ g)
    (φ : ωDSETᴰ.Hom[ f ][ a , b ])
    → ωDSETᴰFibers.reind e φ .fst ≡ φ .fst
  ωDSETᴰ-reind-fst e φ =
    cong (λ z → z .snd .fst) (sym (ωDSETᴰFibers.reind-filler e))

  -- the underlying object and morphism of Codomain.ωSets.Alt
  U-ob : ∀ {X} → ωDSETᴰ.ob[ X ] → Categoryᴰ.ob[_] (Alt.ωSETᴰ ℓ) X
  U-ob a = a .fst .fst .snd , a .snd

  U-hom : ∀ {X Y} {h : ⟨ X ⟩ → ⟨ Y ⟩}
    {a : ωDSETᴰ.ob[ X ]} {b : ωDSETᴰ.ob[ Y ]}
    → ωDSETᴰ.Hom[ h ][ a , b ]
    → Categoryᴰ.Hom[_][_,_] (Alt.ωSETᴰ ℓ) h (U-ob a) (U-ob b)
  U-hom φ = φ .fst .fst .snd , φ .snd

-- Later: as in Alt, and with the same limit
module _ {ℓ : Level} where
  open LimCone
  private
    module ωDSETᴰ = Categoryᴰ (ωDSETᴰ ℓ)

  module _ {X : hSet ℓ} (a : ωDSETᴰ.ob[ X ]) where
    private
      D = a .fst .snd

    shift : Chain (Alt.▷ᴰT (U-ob ℓ a)) → Chain (a .fst .fst .snd .fst)
    shift s .fst n = s .fst (suc n)
    shift s .snd n = s .snd (suc n)

    ▷Cone : LimCone ⟨ a .fst .fst .fst ⟩ (Alt.▷ᴰT (U-ob ℓ a))
    ▷Cone .c zero z = a .snd (D .c 0 z)
    ▷Cone .c (suc n) = D .c n
    ▷Cone .cπ zero z = refl
    ▷Cone .cπ (suc n) = D .cπ n
    ▷Cone .lim s = D .lim (shift s)
    ▷Cone .c-lim s zero = cong (a .snd) (D .c-lim (shift s) 0) ∙ s .snd 0
    ▷Cone .c-lim s (suc n) = D .c-lim (shift s) n
    ▷Cone .lim-c = D .lim-c

    ▷ᴰ : ωDSETᴰ.ob[ X ]
    ▷ᴰ .fst .fst .fst = a .fst .fst .fst
    ▷ᴰ .fst .fst .snd = Alt.▷ᴰ (U-ob ℓ a) .fst
    ▷ᴰ .fst .snd = ▷Cone
    ▷ᴰ .snd x = x

    nextᴰ : ωDSETᴰ.Hom[ (λ x → x) ][ a , ▷ᴰ ]
    nextᴰ .fst .fst .snd = Alt.nextᴰ (U-ob ℓ a) .fst
    nextᴰ .fst .fst .fst z = z
    nextᴰ .fst .snd zero z = refl
    nextᴰ .fst .snd (suc n) z = sym (D .cπ n z)
    nextᴰ .snd = refl

  module _ {X Y : hSet ℓ} {h : ⟨ X ⟩ → ⟨ Y ⟩}
    {a : ωDSETᴰ.ob[ X ]} {b : ωDSETᴰ.ob[ Y ]}
    (φ : ωDSETᴰ.Hom[ h ][ a , b ]) where
    ▷ᴰHom : ωDSETᴰ.Hom[ h ][ ▷ᴰ a , ▷ᴰ b ]
    ▷ᴰHom .fst .fst .snd = Alt.▷ᴰHom (U-hom ℓ {a = a} {b = b} φ) .fst
    ▷ᴰHom .fst .fst .fst = φ .fst .fst .fst
    ▷ᴰHom .fst .snd zero z =
      cong (b .snd) (φ .fst .snd 0 z)
      ∙ funExt⁻ (φ .snd) (a .fst .snd .c 0 z)
    ▷ᴰHom .fst .snd (suc n) = φ .fst .snd n
    ▷ᴰHom .snd = refl

  ▷ⱽωDSETᴰ : Functorⱽ (ωDSETᴰ ℓ) (ωDSETᴰ ℓ)
  ▷ⱽωDSETᴰ .F-obᴰ = ▷ᴰ
  ▷ⱽωDSETᴰ .F-homᴰ = ▷ᴰHom
  ▷ⱽωDSETᴰ .F-idᴰ =
    ωDSETᴰ≡ ℓ refl (funExt λ { zero → refl ; (suc n) → refl }) refl
  ▷ⱽωDSETᴰ .F-seqᴰ φ ψ =
    ωDSETᴰ≡ ℓ refl (funExt λ { zero → refl ; (suc n) → refl }) refl

  nextωDSETᴰ : NatTransᴰ (idTrans Id) Idᴰ ▷ⱽωDSETᴰ
  nextωDSETᴰ .N-obᴰ = nextᴰ
  nextωDSETᴰ .N-homᴰ {f = h} φ = ωDSETᴰ≡ ℓ (idTrans (Id {C = SET ℓ}) .N-hom h)
    (funExt λ { zero → φ .snd
              ; (suc n) → funExt λ z → φ .fst .fst .snd .snd n z _ refl })
    refl

-- Terminals: the constant ω-set on the base, whose limit is the base
module _ {ℓ : Level} where
  open LimCone
  private
    module ωDSETᴰ = Categoryᴰ (ωDSETᴰ ℓ)

  TerminalsⱽωDSETᴰ : Terminalsⱽ (ωDSETᴰ ℓ)
  TerminalsⱽωDSETᴰ X .fst .fst .fst .fst = X
  TerminalsⱽωDSETᴰ X .fst .fst .fst .snd = Δ ⟨ X ⟩ , λ _ → X .snd
  TerminalsⱽωDSETᴰ X .fst .fst .snd = ΔCone ⟨ X ⟩
  TerminalsⱽωDSETᴰ X .fst .snd x = x
  TerminalsⱽωDSETᴰ X .snd .trans .N-ob _ _ = tt
  TerminalsⱽωDSETᴰ X .snd .trans .N-hom _ _ _ _ = refl
  TerminalsⱽωDSETᴰ X .snd .nIso (Γ , a , k) .fst _ .fst .fst .snd .fst n z =
    k (a .snd (π^ (a .fst .fst .snd .fst) n z))
  TerminalsⱽωDSETᴰ X .snd .nIso (Γ , a , k) .fst _ .fst .fst .snd .snd
    n z z' e =
    cong (λ w → k (a .snd (π^ (a .fst .fst .snd .fst) n w))) e
  TerminalsⱽωDSETᴰ X .snd .nIso (Γ , a , k) .fst _ .fst .fst .fst z =
    k (a .snd (a .fst .snd .c 0 z))
  TerminalsⱽωDSETᴰ X .snd .nIso (Γ , a , k) .fst _ .fst .snd n z =
    cong (λ w → k (a .snd w)) (sym (c-π^ (a .fst .snd) n z))
  TerminalsⱽωDSETᴰ X .snd .nIso (Γ , a , k) .fst _ .snd = refl
  TerminalsⱽωDSETᴰ X .snd .nIso _ .snd .fst _ = refl
  TerminalsⱽωDSETᴰ X .snd .nIso (Γ , a , k) .snd .snd h = ωDSETᴰ≡ ℓ refl
    (funExt λ n → funExt λ z →
      sym (Alt.sq^ (U-hom ℓ {a = a} {b = TerminalsⱽωDSETᴰ X .fst} h) n z)
      ∙ π^-Δ n _)
    (funExt λ z → sym
      (h .fst .snd 0 z ∙ funExt⁻ (h .snd) (a .fst .snd .c 0 z)))

-- Cartesian lifts: as in Alt, and the limit is the pullback of the limit
module _ {ℓ : Level} where
  open LimCone
  private
    module ωDSETᴰ = Categoryᴰ (ωDSETᴰ ℓ)

  module _ {X : hSet ℓ} (q : ωDSETᴰ.ob[ X ]) (Y : hSet ℓ)
    (f : ⟨ Y ⟩ → ⟨ X ⟩) where
    private
      A = q .fst .fst .snd
      D = q .fst .snd
      LiftT = Alt.LiftT (U-ob ℓ q) Y f
      LiftT≡ = Alt.LiftT≡ (U-ob ℓ q) Y f

      fsts : Chain LiftT → Chain (A .fst)
      fsts s .fst n = s .fst n .fst .fst
      fsts s .snd n = cong (λ w → w .fst .fst) (s .snd n)

      snds : ∀ (s : Chain LiftT) n → s .fst 0 .fst .snd ≡ s .fst n .fst .snd
      snds s zero = refl
      snds s (suc n) = snds s n ∙ sym (cong (λ w → w .fst .snd) (s .snd n))

    LiftLim : Type ℓ
    LiftLim =
      Σ[ (a , y) ∈ ⟨ q .fst .fst .fst ⟩ × ⟨ Y ⟩ ] q .snd (D .c 0 a) ≡ f y

    LiftCone : LimCone LiftLim LiftT
    LiftCone .c n ((a , y) , e) .fst = D .c n a , y
    LiftCone .c n ((a , y) , e) .snd = cong (q .snd) (c-π^ D n a) ∙ e
    LiftCone .cπ n ((a , y) , e) = LiftT≡ (≡-× (D .cπ n a) refl)
    LiftCone .lim s .fst = D .lim (fsts s) , s .fst 0 .fst .snd
    LiftCone .lim s .snd =
      cong (q .snd) (D .c-lim (fsts s) 0) ∙ s .fst 0 .snd
    LiftCone .c-lim s n = LiftT≡ (≡-× (D .c-lim (fsts s) n) (snds s n))
    LiftCone .lim-c ((a , y) , e) = Σ≡Prop (λ _ → X .snd _ _)
      (≡-× (cong (D .lim) (Chain≡ A λ n → refl) ∙ D .lim-c a) refl)

    Liftω : ωDSETᴰ.ob[ Y ]
    Liftω .fst .fst .fst .fst = LiftLim
    Liftω .fst .fst .fst .snd =
      isSetΣ (isSet× (q .fst .fst .fst .snd) (Y .snd))
        λ _ → isProp→isSet (X .snd _ _)
    Liftω .fst .fst .snd = Alt.Liftω (U-ob ℓ q) Y f .fst
    Liftω .fst .snd = LiftCone
    Liftω .snd w = w .fst .snd

    private
      isos : ∀ ((Γ , a , g) : (ωDSETᴰ ℓ / (SET ℓ [-, Y ])) .Category.ob)
        → Iso (ωDSETᴰ.Hom[ g ][ a , Liftω ])
              (ωDSETᴰ.Hom[ (λ z → f (g z)) ][ a , q ])
      isos _ .fun h .fst .fst .snd .fst n z =
        h .fst .fst .snd .fst n z .fst .fst
      isos _ .fun h .fst .fst .snd .snd n z z' e =
        cong (λ w → w .fst .fst) (h .fst .fst .snd .snd n z z' e)
      isos _ .fun h .fst .fst .fst z = h .fst .fst .fst z .fst .fst
      isos _ .fun h .fst .snd n z =
        cong (λ w → w .fst .fst) (h .fst .snd n z)
      isos _ .fun h .snd = funExt λ z →
        h .fst .fst .snd .fst 0 z .snd ∙ cong f (funExt⁻ (h .snd) z)
      isos (Γ , a , g) .inv h .fst .fst .snd .fst n z =
        ( h .fst .fst .snd .fst n z
        , g (a .snd (π^ (a .fst .fst .snd .fst) n z)))
        , Alt.sq^ (U-hom ℓ {a = a} {b = q} h) n z
      isos (Γ , a , g) .inv h .fst .fst .snd .snd n z z' e = LiftT≡
        (≡-× (h .fst .fst .snd .snd n z z' e)
          (cong (λ w → g (a .snd (π^ (a .fst .fst .snd .fst) n w))) e))
      isos (Γ , a , g) .inv h .fst .fst .fst z .fst =
        h .fst .fst .fst z , g (a .snd (a .fst .snd .c 0 z))
      isos (Γ , a , g) .inv h .fst .fst .fst z .snd =
        cong (q .snd) (h .fst .snd 0 z)
        ∙ funExt⁻ (h .snd) (a .fst .snd .c 0 z)
      isos (Γ , a , g) .inv h .fst .snd n z = LiftT≡
        (≡-× (h .fst .snd n z)
          (cong (λ w → g (a .snd w)) (sym (c-π^ (a .fst .snd) n z))))
      isos _ .inv h .snd = refl
      isos _ .sec h = ωDSETᴰ≡ ℓ refl refl refl
      isos (Γ , a , g) .ret h = ωDSETᴰ≡ ℓ refl
        (funExt λ n → funExt λ z → LiftT≡
          (≡-× refl
            ( sym (Alt.sq^ (U-hom ℓ {a = a} {b = Liftω} h) n z)
            ∙ Alt.π^-LiftT (U-ob ℓ q) Y f n (h .fst .fst .snd .fst n z))))
        (funExt λ z → Σ≡Prop (λ _ → X .snd _ _)
          (≡-× refl
            ( sym (funExt⁻ (h .snd) (a .fst .snd .c 0 z))
            ∙ sym (cong (λ w → w .fst .snd) (h .fst .snd 0 z)))))

    CartesianLiftωDSETᴰ : CartesianLift (ωDSETᴰ ℓ) f q
    CartesianLiftωDSETᴰ .fst = Liftω
    CartesianLiftωDSETᴰ .snd = Isos→PshIso isos λ _ _ _ h →
      ωDSETᴰ≡ ℓ refl
        ( cong (λ k n z → k .fst .snd .fst n z .fst .fst)
            (ωDSETᴰ-reind-fst ℓ _ _)
        ∙ sym (cong (λ k → k .fst .snd .fst) (ωDSETᴰ-reind-fst ℓ _ _)))
        ( cong (λ k z → k .fst .fst z .fst .fst)
            (ωDSETᴰ-reind-fst ℓ _ _)
        ∙ sym (cong (λ k → k .fst .fst) (ωDSETᴰ-reind-fst ℓ _ _)))

  isFibrationωDSETᴰ : isFibration (ωDSETᴰ ℓ)
  isFibrationωDSETᴰ q Y f = CartesianLiftωDSETᴰ q Y f

-- Guarded fixed points: one stage at a time, and at the limit the
-- point whose stages are those
module _ {ℓ : Level} where
  open LimCone
  private
    module Cod = Fibers (ωDSETᴰ ℓ)

  module _ {X : hSet ℓ} {a : Cod.ob[ X ]}
    (f : Cod.v[ X ] [ ▷ᴰ a , a ]) where
    private
      A = a .fst .fst .snd .fst
      D = a .fst .snd
      f' = f .fst .fst .snd

      gfixᴰ-it : ∀ n → ⟨ X ⟩ → A .fst n
      gfixᴰ-it zero x = f' .fst zero x
      gfixᴰ-it (suc n) x = f' .fst (suc n) (gfixᴰ-it n x)

      gfixᴰ-nat : ∀ n x → A .snd n (gfixᴰ-it (suc n) x) ≡ gfixᴰ-it n x
      gfixᴰ-nat zero x = f' .snd zero _ _ (funExt⁻ (f .snd) x)
      gfixᴰ-nat (suc n) x = f' .snd (suc n) _ _ (gfixᴰ-nat n x)

      gfixᴰ : Cod.v[ X ] [ TerminalsⱽωDSETᴰ X .fst , a ]
      gfixᴰ .fst .fst .snd .fst = gfixᴰ-it
      gfixᴰ .fst .fst .snd .snd n x x' e = gfixᴰ-nat n x ∙ cong (gfixᴰ-it n) e
      gfixᴰ .fst .fst .fst x =
        D .lim ((λ n → gfixᴰ-it n x) , λ n → gfixᴰ-nat n x)
      gfixᴰ .fst .snd n x = D .c-lim _ n
      gfixᴰ .snd = f .snd

    guarded-fixed-pointsⱽωDSETᴰ : fixed-pointⱽ (ωDSETᴰ ℓ) X
      (TerminalsⱽωDSETᴰ X .fst) (nextᴰ a Cod.⋆ⱽ f)
    guarded-fixed-pointsⱽωDSETᴰ .fst = gfixᴰ
    guarded-fixed-pointsⱽωDSETᴰ .snd = ωDSETᴰ≡ω ℓ refl
      ( cong (λ k → k .fst .snd .fst)
          (ωDSETᴰ-reind-fst ℓ _ (gfixᴰ Cod.⋆ᴰ (nextᴰ a Cod.⋆ⱽ f)))
      ∙ cong (λ k n x → k .fst .snd .fst n (gfixᴰ-it n x))
          (ωDSETᴰ-reind-fst ℓ _ (nextᴰ a Cod.⋆ᴰ f))
      ∙ funExt λ { zero → funExt λ x →
                     cong (f' .fst zero) (funExt⁻ (f .snd) x)
                 ; (suc n) → funExt λ x →
                     cong (f' .fst (suc n)) (gfixᴰ-nat n x) })

  ωDSETCod-Guarded : GuardedLogic (SET ℓ) (ℓ-suc ℓ) ℓ
  ωDSETCod-Guarded .GuardedLogic.chosenReindCᴰ = ωDSETCod ℓ
  ωDSETCod-Guarded .GuardedLogic.▷ⱽ = ▷ⱽωDSETᴰ
  ωDSETCod-Guarded .GuardedLogic.next = nextωDSETᴰ
  ωDSETCod-Guarded .GuardedLogic.isFibCᴰ = isFibrationωDSETᴰ
  ωDSETCod-Guarded .GuardedLogic.termⱽ = TerminalsⱽωDSETᴰ
  ωDSETCod-Guarded .GuardedLogic.gfpⱽ = guarded-fixed-pointsⱽωDSETᴰ
