{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.GenElt.ωSetsOverSets where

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
open import Cubical.Categories.Bifunctor using (appR)
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Displayed.Instances.Comma
open import Cubical.Categories.Displayed.Instances.Graph.Fibration
open import Cubical.Categories.Adjoint
open import Cubical.Categories.Displayed.Instances.Comma.Properties
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryL
open import Cubical.Categories.Displayed.Instances.TotalCategory using (∫Cᴰ)
open import Cubical.Categories.Displayed.Instances.TotalCategory.ChosenReind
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
open UniversalElement

private
  variable
    ℓB ℓB' : Level

module _ (ℓ : Level) where
  Ev₀ : Functor (ωSET ℓ) (SET ℓ)
  Ev₀ .F-ob A = A .fst .fst 0 , A .snd 0
  Ev₀ .F-hom k = k .fst 0
  Ev₀ .F-id = refl
  Ev₀ .F-seq f g = refl

  module _ {B : Category ℓB ℓB'} (G : Functor B (SET ℓ)) where
    ωSETOver : ChosenReindCategoryᴰ B (ℓ-suc ℓ) ℓ
    ωSETOver = ∫CᴰslReind (CommaReind Ev₀ G)

    private
      module ωSETOver = ChosenReindNotation ωSETOver

    ωSETOver≡ : ∀ {X Y} {h h' : B [ X , Y ]}
      {a : ωSETOver.ob[ X ]} {b : ωSETOver.ob[ Y ]} (q : h ≡ h')
      {φ : ωSETOver.Hom[ h ][ a , b ]} {ψ : ωSETOver.Hom[ h' ][ a , b ]}
      → φ .fst .fst ≡ ψ .fst .fst
      → PathP (λ i → ωSETOver.Hom[ q i ][ a , b ]) φ ψ
    ωSETOver≡ {a = a} {b = b} q {φ} {ψ} p =
      ∫CᴰslGraph≡ (CommaRelator Ev₀ G) {a = a} {b = b} q
      (ωHom≡ {Y = b .fst} {f = φ .fst} {g = ψ .fst} p)

  ωSETOverSET : ChosenReindCategoryᴰ (SET ℓ) (ℓ-suc ℓ) ℓ
  ωSETOverSET = ωSETOver Id

  private
    module ωSETOverSET = ChosenReindNotation ωSETOverSET

  _ : ωSETOverSET.Cᴰ ≡ ∫Cᴰsl (Commaᴰ Ev₀ Id)
  _ = refl

  _ : ∀ {X} → ωSETOverSET.ob[ X ]
    ≡ (Σ[ A ∈ ωSet ℓ ] (A .fst .fst 0 → ⟨ X ⟩))
  _ = refl

  _ : ∀ {X Y} {h : ⟨ X ⟩ → ⟨ Y ⟩} {a : ωSETOverSET.ob[ X ]}
    {b : ωSETOverSET.ob[ Y ]}
    → ωSETOverSET.Hom[ h ][ a , b ]
      ≡ (Σ[ k ∈ ωHom (a .fst .fst) (b .fst .fst) ]
          ((λ z → b .snd (k .fst 0 z)) ≡ (λ z → h (a .snd z))))
  _ = refl

  _ : ∀ {X Y} {h h' : ⟨ X ⟩ → ⟨ Y ⟩} {a : ωSETOverSET.ob[ X ]}
    {b : ωSETOverSET.ob[ Y ]} (e : h ≡ h') (φ : ωSETOverSET.Hom[ h ][ a , b ])
    → ωSETOverSET.reind⟨ e ⟩ φ
      ≡ (φ .fst , φ .snd ∙ cong (λ h z → h (a .snd z)) e)
  _ = λ e φ → refl

  private
    Ev₀Arrow : Categoryᴰ (∫C (weaken (SET ℓ) (ωSET ℓ))) ℓ ℓ
    Ev₀Arrow = EqReindex.reindex (Arrow (SET ℓ))
      ((Ev₀ ×F Id) ∘F Sym ∘F ∫wk→×) Eq.refl λ _ _ → Eq.refl

    module ωSETᴰArrow = Categoryᴰ (∫Cᴰ (weaken (SET ℓ) (ωSET ℓ)) Ev₀Arrow)

  _ : ∀ {X} → ωSETᴰArrow.ob[ X ] ≡ ωSETOverSET.ob[ X ]
  _ = refl

  _ : ∀ {X Y} {h : ⟨ X ⟩ → ⟨ Y ⟩}
    {a : ωSETOverSET.ob[ X ]} {b : ωSETOverSET.ob[ Y ]}
    → ωSETᴰArrow.Hom[_][_,_] {x = X} {y = Y} h a b
      ≡ ωSETOverSET.Hom[_][_,_] {x = X} {y = Y} h a b
  _ = refl

  _ : ∀ {X} {a : ωSETOverSET.ob[ X ]}
    → ωSETᴰArrow.idᴰ {x = X} {p = a} .fst ≡ ωSETOverSET.idᴰ {x = X} {p = a} .fst
  _ = refl

  _ : ∀ {X Y Z} {f : ⟨ X ⟩ → ⟨ Y ⟩} {g : ⟨ Y ⟩ → ⟨ Z ⟩}
    {a : ωSETOverSET.ob[ X ]} {b : ωSETOverSET.ob[ Y ]}
    {c : ωSETOverSET.ob[ Z ]}
    (φ : ωSETOverSET.Hom[ f ][ a , b ]) (ψ : ωSETOverSET.Hom[ g ][ b , c ])
    → ωSETᴰArrow._⋆ᴰ_ {x = X} {y = Y} {z = Z} {f = f} {g = g} {xᴰ = a} {yᴰ = b} {zᴰ = c} φ ψ .fst
      ≡ ωSETOverSET._⋆ᴰ_ {x = X} {y = Y} {z = Z} {f = f} {g = g} {xᴰ = a} {yᴰ = b} {zᴰ = c} φ ψ .fst
  _ = λ φ ψ → refl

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

  ΔSET : Functor (SET ℓ) (ωSET ℓ)
  ΔSET .F-ob X = Δ ⟨ X ⟩ , λ _ → X .snd
  ΔSET .F-hom f = (λ n → f) , λ n x x' e → cong f e
  ΔSET .F-id = refl
  ΔSET .F-seq f g = refl

  Ev₀⊣Δ : NaturalBijection._⊣_ (Ev₀ ℓ) ΔSET
  Ev₀⊣Δ .NaturalBijection._⊣_.adjIso {X} {S} .fun α =
    (λ n z → α (π^ (X .fst) n z)) , λ n z z' e → cong (λ w → α (π^ (X .fst) n w)) e
  Ev₀⊣Δ .NaturalBijection._⊣_.adjIso .inv k = k .fst 0
  Ev₀⊣Δ .NaturalBijection._⊣_.adjIso {X} {S} .sec k = ωHom≡ {Y = ΔSET ⟅ S ⟆}
    (funExt λ n → funExt λ z → ωHom-π^ k n z ∙ π^-Δ n _)
  Ev₀⊣Δ .NaturalBijection._⊣_.adjIso .ret α = refl
  Ev₀⊣Δ .NaturalBijection._⊣_.adjNatInD {d' = S'} f k = ωHom≡ {Y = ΔSET ⟅ S' ⟆} refl
  Ev₀⊣Δ .NaturalBijection._⊣_.adjNatInC g h = refl

module _ {ℓ : Level} {B : Category ℓB ℓB'} (G : Functor B (SET ℓ)) where
  private
    module B = Category B
    module ωSETOver = ChosenReindNotation (ωSETOver ℓ G)

  sq^ : ∀ {X Y} {h : B [ X , Y ]}
    {a : ωSETOver.ob[ X ]} {b : ωSETOver.ob[ Y ]}
    (φ : ωSETOver.Hom[ h ][ a , b ]) n z
    → b .snd (π^ (b .fst .fst) n (φ .fst .fst n z))
      ≡ (G ⟪ h ⟫) (a .snd (π^ (a .fst .fst) n z))
  sq^ {a = a} {b = b} φ n z =
    cong (b .snd) (sym (ωHom-π^ (φ .fst) n z))
    ∙ funExt⁻ (φ .snd) (π^ (a .fst .fst) n z)

  module _ {X : B.ob} (a : ωSETOver.ob[ X ]) where
    ▷ωSETOverType : ωType ℓ
    ▷ωSETOverType .fst zero = ⟨ G ⟅ X ⟆ ⟩
    ▷ωSETOverType .fst (suc n) = a .fst .fst .fst n
    ▷ωSETOverType .snd zero = a .snd
    ▷ωSETOverType .snd (suc n) = a .fst .fst .snd n

    ▷ωSETOverOb : ωSETOver.ob[ X ]
    ▷ωSETOverOb .fst .fst = ▷ωSETOverType
    ▷ωSETOverOb .fst .snd zero = (G ⟅ X ⟆) .snd
    ▷ωSETOverOb .fst .snd (suc n) = a .fst .snd n
    ▷ωSETOverOb .snd x = x

    nextωSETOverHom : ωSETOver.Hom[ B.id ][ a , ▷ωSETOverOb ]
    nextωSETOverHom .fst .fst zero = a .snd
    nextωSETOverHom .fst .fst (suc n) = a .fst .fst .snd n
    nextωSETOverHom .fst .snd zero x x' e = cong (a .snd) e
    nextωSETOverHom .fst .snd (suc n) x x' e = cong (a .fst .fst .snd n) e
    nextωSETOverHom .snd = funExt λ z → sym (funExt⁻ (G .F-id) (a .snd z))

  module _ {X Y : B.ob} {h : B [ X , Y ]}
    {a : ωSETOver.ob[ X ]} {b : ωSETOver.ob[ Y ]}
    (φ : ωSETOver.Hom[ h ][ a , b ]) where
    ▷ωSETOverHom : ωSETOver.Hom[ h ][ ▷ωSETOverOb a , ▷ωSETOverOb b ]
    ▷ωSETOverHom .fst .fst zero = G ⟪ h ⟫
    ▷ωSETOverHom .fst .fst (suc n) = φ .fst .fst n
    ▷ωSETOverHom .fst .snd zero x x' e = funExt⁻ (φ .snd) x ∙ cong (G ⟪ h ⟫) e
    ▷ωSETOverHom .fst .snd (suc n) = φ .fst .snd n
    ▷ωSETOverHom .snd = refl

  ▷ⱽωSETOver : Functorⱽ ωSETOver.Cᴰ ωSETOver.Cᴰ
  ▷ⱽωSETOver .F-obᴰ = ▷ωSETOverOb
  ▷ⱽωSETOver .F-homᴰ = ▷ωSETOverHom
  ▷ⱽωSETOver .F-idᴰ =
    ωSETOver≡ ℓ G refl (funExt λ { zero → G .F-id ; (suc n) → refl })
  ▷ⱽωSETOver .F-seqᴰ {f = f} {g = g} φ ψ =
    ωSETOver≡ ℓ G refl (funExt λ { zero → G .F-seq f g ; (suc n) → refl })

  nextωSETOver : NatTransᴰ (idTrans Id) Idᴰ ▷ⱽωSETOver
  nextωSETOver .N-obᴰ = nextωSETOverHom
  nextωSETOver .N-homᴰ {f = h} φ =
    ωSETOver≡ ℓ G (idTrans (Id {C = B}) .N-hom h)
      (funExt λ { zero → φ .snd
                ; (suc n) → funExt λ z → φ .fst .snd n z _ refl })

  TerminalsⱽωSETOver : Terminalsⱽ ωSETOver.Cᴰ
  TerminalsⱽωSETOver = TerminalsⱽComma (Ev₀ ℓ) G Ev₀⊣Δ

  _ : ∀ X → TerminalsⱽωSETOver X .fst
    ≡ ((Δ ⟨ G ⟅ X ⟆ ⟩ , λ _ → (G ⟅ X ⟆) .snd) , λ x → x)
  _ = λ X → refl

  isFibrationωSETOver : isFibration ωSETOver.Cᴰ
  isFibrationωSETOver = isFibrationComma (Ev₀ ℓ) G Ev₀⊣Δ PullbacksωSET

  CartesianCategoryⱽωSETOver : CartesianCategoryⱽ B (ℓ-suc ℓ) ℓ
  CartesianCategoryⱽωSETOver = CartesianCategoryⱽComma (Ev₀ ℓ) G Ev₀⊣Δ
    PullbacksωSET

  _ : ∀ {X} (a b : ωSETOver.ob[ X ])
    → CartesianCategoryⱽωSETOver .CartesianCategoryⱽ.bpⱽ a b
        .fst .fst .fst .fst 0
      ≡ (Σ[ (x , y) ∈ a .fst .fst .fst 0 × b .fst .fst .fst 0 ]
          a .snd x ≡ b .snd y)
  _ = λ a b → refl

  private
    module ωSETOverFibers = Fibers ωSETOver.Cᴰ

  module _ {X : B.ob} {a : ωSETOverFibers.ob[ X ]}
    (f : ωSETOverFibers.v[ X ] [ ▷ωSETOverOb a , a ]) where
    private
      A = a .fst .fst

      f₀ : ∀ x → a .snd (f .fst .fst zero x) ≡ x
      f₀ x = funExt⁻ (f .snd) x ∙ funExt⁻ (G .F-id) x

      gfixωSETOver-it : ∀ n → ⟨ G ⟅ X ⟆ ⟩ → A .fst n
      gfixωSETOver-it zero x = f .fst .fst zero x
      gfixωSETOver-it (suc n) x = f .fst .fst (suc n) (gfixωSETOver-it n x)

      gfixωSETOver-nat : ∀ n x → A .snd n (gfixωSETOver-it (suc n) x) ≡ gfixωSETOver-it n x
      gfixωSETOver-nat zero x = f .fst .snd zero _ _ (f₀ x)
      gfixωSETOver-nat (suc n) x = f .fst .snd (suc n) _ _ (gfixωSETOver-nat n x)

      gfixωSETOver : ωSETOverFibers.v[ X ] [ TerminalsⱽωSETOver X .fst , a ]
      gfixωSETOver .fst .fst = gfixωSETOver-it
      gfixωSETOver .fst .snd n x x' e = gfixωSETOver-nat n x ∙ cong (gfixωSETOver-it n) e
      gfixωSETOver .snd = f .snd

    guarded-fixed-pointsⱽωSETOver : fixed-pointⱽ ωSETOver.Cᴰ X
      (TerminalsⱽωSETOver X .fst)
      (nextωSETOverHom a ωSETOverFibers.⋆ⱽ f)
    guarded-fixed-pointsⱽωSETOver .fst = gfixωSETOver
    guarded-fixed-pointsⱽωSETOver .snd = ωSETOver≡ ℓ G refl
      ( cong fst (∫CᴰslGraph-reind-fst (CommaRelator (Ev₀ ℓ) G)
          {a = TerminalsⱽωSETOver X .fst} {b = a} _
          (gfixωSETOver ωSETOverFibers.⋆ᴰ
            (nextωSETOverHom a ωSETOverFibers.⋆ⱽ f)))
      ∙ cong (λ k n x → k .fst n (gfixωSETOver-it n x))
          (∫CᴰslGraph-reind-fst (CommaRelator (Ev₀ ℓ) G) {a = a} {b = a} _
            (nextωSETOverHom a ωSETOverFibers.⋆ᴰ f))
      ∙ funExt λ { zero → funExt λ x →
                     cong (f .fst .fst zero) (f₀ x)
                 ; (suc n) → funExt λ x →
                     cong (f .fst .fst (suc n)) (gfixωSETOver-nat n x) })

  ωSETOver-Guarded : GuardedLogic B (ℓ-suc ℓ) ℓ
  ωSETOver-Guarded .GuardedLogic.chosenReindCᴰ = ωSETOver ℓ G
  ωSETOver-Guarded .GuardedLogic.▷ⱽ = ▷ⱽωSETOver
  ωSETOver-Guarded .GuardedLogic.next = nextωSETOver
  ωSETOver-Guarded .GuardedLogic.isFibCᴰ = isFibrationωSETOver
  ωSETOver-Guarded .GuardedLogic.termⱽ = TerminalsⱽωSETOver
  ωSETOver-Guarded .GuardedLogic.gfpⱽ = guarded-fixed-pointsⱽωSETOver

module _ (ℓ : Level) where
  ωSETOverSET-Guarded : GuardedLogic (SET ℓ) (ℓ-suc ℓ) ℓ
  ωSETOverSET-Guarded = ωSETOver-Guarded (Id {C = SET ℓ})
