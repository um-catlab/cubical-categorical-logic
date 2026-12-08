{-

  ω-disciplined sets: ω-sets with a chosen limit cone, that is, sheaves
  on ω + 1.

  They are displayed over pairs of a set and an ω-set: the structure
  over (L , A) is a cone exhibiting L as the limit of A, and a pair of a
  function and a morphism of ω-sets lifts when it commutes with the
  cones. The total category is equivalent to ω-sets, but each object
  comes with a set of points of its limit and each morphism with its
  action on them.

-}
module Cubical.Categories.Instances.ωDSet where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma
open import Cubical.Data.Nat

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.BinProduct using (_×C_)
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.TotalCategory using (∫C)
open import Cubical.Categories.Instances.ωSet
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Instances.StructureOver.Base

open Category
open Functor

-- Chains: the points of the limit of an ω-type
module _ {ℓ : Level} where
  Chain : ωType ℓ → Type ℓ
  Chain A = Σ[ s ∈ (∀ n → A .fst n) ] (∀ n → A .snd n (s (suc n)) ≡ s n)

  Chain≡ : (A : ωSet ℓ) {s t : Chain (A .fst)}
    → (∀ n → s .fst n ≡ t .fst n) → s ≡ t
  Chain≡ A p = Σ≡Prop (λ _ → isPropΠ λ n → A .snd n _ _) (funExt p)

  isSetChain : (A : ωSet ℓ) → isSet (Chain (A .fst))
  isSetChain A = isSetΣ (isSetΠ (A .snd))
    λ _ → isSetΠ λ n → isProp→isSet (A .snd n _ _)

  -- A limit cone: a cone from L that is isomorphic to the chains
  record LimCone (L : Type ℓ) (A : ωType ℓ) : Type ℓ where
    field
      c : ∀ n → L → A .fst n
      cπ : ∀ n a → A .snd n (c (suc n) a) ≡ c n a
      lim : Chain A → L
      c-lim : ∀ s n → c n (lim s) ≡ s .fst n
      lim-c : ∀ a → lim ((λ n → c n a) , (λ n → cπ n a)) ≡ a

    cone : L → Chain A
    cone a .fst n = c n a
    cone a .snd n = cπ n a

  module _ {L : Type ℓ} (A : ωSet ℓ) (D : LimCone L (A .fst)) where
    open LimCone D

    isSetLimCone : isSet L
    isSetLimCone = isSetRetract cone lim lim-c (isSetChain A)

    -- the cone is jointly monic
    c-mono : ∀ {a b} → (∀ n → c n a ≡ c n b) → a ≡ b
    c-mono {a} {b} h = sym (lim-c a) ∙ cong lim (Chain≡ A h) ∙ lim-c b

module _ (ℓ : Level) where
  open LimCone
  open StructureOver

  LimConeᴰ : StructureOver (SET ℓ ×C ωSET ℓ) ℓ ℓ
  LimConeᴰ .ob[_] (L , A) = LimCone ⟨ L ⟩ (A .fst)
  LimConeᴰ .Hom[_][_,_] (k∞ , k) D E =
    ∀ n a → E .c n (k∞ a) ≡ k .fst n (D .c n a)
  LimConeᴰ .idᴰ n a = refl
  LimConeᴰ ._⋆ᴰ_ {f = f∞ , f} {g = g∞ , g} φ ψ n a =
    ψ n (f∞ a) ∙ cong (g .fst n) (φ n a)
  LimConeᴰ .isPropHomᴰ {y = L , B} = isPropΠ2 λ n _ → B .snd n _ _

  LimConeCatᴰ : Categoryᴰ (SET ℓ ×C ωSET ℓ) ℓ ℓ
  LimConeCatᴰ = StructureOver→Catᴰ LimConeᴰ

  ωDSET : Category (ℓ-suc ℓ) ℓ
  ωDSET = ∫C LimConeCatᴰ

  ωDSet : Type (ℓ-suc ℓ)
  ωDSet = ωDSET .ob

  ωDHom≡ : ∀ {A B : ωDSet} {f g : ωDSET [ A , B ]}
    → f .fst .fst ≡ g .fst .fst → f .fst .snd .fst ≡ g .fst .snd .fst → f ≡ g
  ωDHom≡ {B = (L , B) , E} p∞ p = ΣPathPProp
    (λ _ → isPropΠ2 λ n _ → B .snd n _ _)
    (≡-× p∞ (ωHom≡ {Y = B} p))

  -- the limit, and the underlying ω-set
  Lim : Functor ωDSET (SET ℓ)
  Lim .F-ob A = A .fst .fst
  Lim .F-hom k = k .fst .fst
  Lim .F-id = refl
  Lim .F-seq f g = refl

  Forget : Functor ωDSET (ωSET ℓ)
  Forget .F-ob A = A .fst .snd
  Forget .F-hom k = k .fst .snd
  Forget .F-id = refl
  Forget .F-seq f g = refl

  Ev₀ : Functor ωDSET (SET ℓ)
  Ev₀ .F-ob A = A .fst .snd .fst .fst 0 , A .fst .snd .snd 0
  Ev₀ .F-hom k = k .fst .snd .fst 0
  Ev₀ .F-id = refl
  Ev₀ .F-seq f g = refl

-- The limit of a constant ω-set is the set itself
module _ {ℓ : Level} where
  open LimCone

  ΔCone : (X : Type ℓ) → LimCone X (Δ X)
  ΔCone X .c n x = x
  ΔCone X .cπ n x = refl
  ΔCone X .lim s = s .fst 0
  ΔCone X .c-lim = Δ-chain
    where
    Δ-chain : ∀ (s : Chain (Δ X)) n → s .fst 0 ≡ s .fst n
    Δ-chain s zero = refl
    Δ-chain s (suc n) = Δ-chain s n ∙ sym (s .snd n)
  ΔCone X .lim-c x = refl
