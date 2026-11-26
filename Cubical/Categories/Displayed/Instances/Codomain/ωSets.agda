{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.ωSets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma
open import Cubical.Data.Nat
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.ωSet
open import Cubical.Categories.NaturalTransformation.Base
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Functor.More using (Idᴰ)
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.FixedPoint
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.Reindex.Cartesian
  using (TerminalsⱽReindexChosenReind)
open import Cubical.Categories.Displayed.Instances.Reindex.Fibration
  using (isFibrationReindexChosenReind)
open import Cubical.Categories.Displayed.Instances.Codomain.Base hiding (Δ)
open import Cubical.Categories.Displayed.Instances.Codomain.Limits
open import Cubical.Categories.Displayed.Instances.Codomain.Fibration
open import Cubical.Categories.Displayed.Instances.Codomain.Guarded
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects.Guarded

open Functor
open Functorᴰ

module _ (ℓ : Level) where
  ΔF : Functor (SET ℓ) (ωSET ℓ)
  ΔF .F-ob X = Δ ⟨ X ⟩ , λ _ → X .snd
  ΔF .F-hom f = (λ _ → f) , λ _ x x' e → cong f e
  ΔF .F-id = refl
  ΔF .F-seq f g = refl

  ωFam : hSet ℓ → Type (ℓ-suc ℓ)
  ωFam X = ⟨ X ⟩ → ωSet ℓ

  module _ {X : hSet ℓ} (P : ωFam X) where
    ∫ωT : ωType ℓ
    ∫ωT .fst n = Σ[ x ∈ ⟨ X ⟩ ] P x .fst .fst n
    ∫ωT .snd n z = z .fst , P (z .fst) .fst .snd n (z .snd)

    ∫ω : ωSet ℓ
    ∫ω = ∫ωT , λ n → isSetΣ (X .snd) λ x → P x .snd n

    πω : ωHom ∫ωT (Δ ⟨ X ⟩)
    πω .fst n = fst
    πω .snd n z z' e = cong fst e

  Σω : {X : hSet ℓ} → ωFam X → Categoryᴰ.ob[ Codomain (ωSET ℓ) ] (ΔF ⟅ X ⟆)
  Σω P = ∫ω P , πω P

  ωSETCod : Categoryᴰ (SET ℓ) (ℓ-suc ℓ) ℓ
  ωSETCod = ChangeOfObjectsᴰ
    (reindexChosenReind (Codomain (ωSET ℓ)) ΔF ⦃ CodomainReind (ωSET ℓ) ⦄) Σω

  ωSETCodReind : ChosenReind ωSETCod
  ωSETCodReind = ChangeOfObjectsReind _ Σω
    (reindexReind (Codomain (ωSET ℓ)) ΔF ⦃ CodomainReind (ωSET ℓ) ⦄)

  private
    module ωSETCod = Categoryᴰ ωSETCod

  module _ {Y : hSet ℓ} (Q : ωFam Y) (y : ⟨ Y ⟩) where
    FibωT : ωType ℓ
    FibωT .fst n = Σ[ w ∈ ∫ωT Q .fst n ] (w .fst ≡ y)
    FibωT .snd n u = ∫ωT Q .snd n (u .fst) , u .snd

    Fibω : ωSet ℓ
    Fibω = FibωT , λ n →
      isSetΣ (∫ω Q .snd n) λ w → isProp→isSet (Y .snd _ _)

  FibωPathP : {Y : hSet ℓ} {Q : ωFam Y} {y y' : ⟨ Y ⟩} (r : y ≡ y') {n : ℕ}
    {u : FibωT Q y .fst n} {u' : FibωT Q y' .fst n} → u .fst ≡ u' .fst
    → PathP (λ i → FibωT Q (r i) .fst n) u u'
  FibωPathP {Y = Y} r {u = u} {u'} p i .fst = p i
  FibωPathP {Y = Y} r {u = u} {u'} p i .snd =
    isProp→PathP (λ i → Y .snd (p i .fst) (r i)) (u .snd) (u' .snd) i

  Pointwiseω : {X Y : hSet ℓ} (h : ⟨ X ⟩ → ⟨ Y ⟩) (P : ωFam X) (Q : ωFam Y)
    → Type ℓ
  Pointwiseω h P Q =
    Σ[ g ∈ (∀ n (z : ∫ωT P .fst n) → FibωT Q (h (z .fst)) .fst n) ]
      (∀ n z z' → ∫ωT P .snd n z ≡ z'
        → ∫ωT Q .snd n (g (suc n) z .fst) ≡ g n z' .fst)

  module _ {X Y : hSet ℓ} {h : ⟨ X ⟩ → ⟨ Y ⟩} {P : ωFam X} {Q : ωFam Y} where
    mkω : Pointwiseω h P Q → ωSETCod.Hom[ h ][ P , Q ]
    mkω g .fst .fst n z = g .fst n z .fst
    mkω g .fst .snd = g .snd
    mkω g .snd = ωHom≡ {Y = ΔF ⟅ Y ⟆} λ i n z → g .fst n z .snd i

    ptω : ωSETCod.Hom[ h ][ P , Q ] → Pointwiseω h P Q
    ptω φ .fst n z .fst = φ .fst .fst n z
    ptω φ .fst n z .snd i = φ .snd i .fst n z
    ptω φ .snd = φ .fst .snd

  module _ {X Y : hSet ℓ} {h h' : ⟨ X ⟩ → ⟨ Y ⟩} {P : ωFam X} {Q : ωFam Y}
    where
    ωSETCodHom≡ : (q : h ≡ h') {φ : ωSETCod.Hom[ h ][ P , Q ]}
      {ψ : ωSETCod.Hom[ h' ][ P , Q ]}
      → φ .fst .fst ≡ ψ .fst .fst
      → PathP (λ i → ωSETCod.Hom[ q i ][ P , Q ]) φ ψ
    ωSETCodHom≡ q p =
      Codomain≡ (ωSET ℓ) (cong (ΔF .F-hom) q) (ωHom≡ {Y = ∫ω Q} p)

  _ : {X Y Z : hSet ℓ} {f : ⟨ X ⟩ → ⟨ Y ⟩} {g : ⟨ Y ⟩ → ⟨ Z ⟩}
    {P : ωFam X} {Q : ωFam Y} {R : ωFam Z}
    (φ : ωSETCod.Hom[ f ][ P , Q ]) (ψ : ωSETCod.Hom[ g ][ Q , R ])
    → ∀ n z → (φ ωSETCod.⋆ᴰ ψ) .fst .fst n z ≡ ψ .fst .fst n (φ .fst .fst n z)
  _ = λ φ ψ n z → refl

  _ : {X Y : hSet ℓ} {f g : ⟨ X ⟩ → ⟨ Y ⟩} {P : ωFam X} {Q : ωFam Y}
    (e : f ≡ g) (φ : ωSETCod.Hom[ f ][ P , Q ])
    → ChosenReind.reind⟨_⟩ ωSETCodReind e φ .fst ≡ φ .fst
  _ = λ e φ → refl

instance
  ωSETCodReindInst : ∀ {ℓ} → ChosenReind (ωSETCod ℓ)
  ωSETCodReindInst = ωSETCodReind _

module _ {ℓ : Level} where
  private
    module ωSETCod = Categoryᴰ (ωSETCod ℓ)
  module _ {X : hSet ℓ} where
    𝟙ω : ωFam ℓ X
    𝟙ω x = ωUnit* , λ _ → isSetUnit*

  module _ {X W : hSet ℓ} {k : ⟨ W ⟩ → ⟨ X ⟩} {c : ωFam ℓ W} where
    !ω : ωSETCod.Hom[ k ][ c , 𝟙ω {X} ]
    !ω = mkω ℓ ((λ n z → (k (z .fst) , tt*) , refl)
      , λ n z z' e → cong (λ z → k (z .fst) , tt*) e)

  private
    R = reindexChosenReind (Codomain (ωSET ℓ)) (ΔF ℓ)
      ⦃ CodomainReind (ωSET ℓ) ⦄

    instance
      RReind : ChosenReind R
      RReind = reindexReind (Codomain (ωSET ℓ)) (ΔF ℓ)
        ⦃ CodomainReind (ωSET ℓ) ⦄

    isoR : ∀ {X : hSet ℓ} {a b : Categoryᴰ.ob[ Codomain (ωSET ℓ) ] (ΔF ℓ ⟅ X ⟆)}
      (e : CatIso (ωSET ℓ) (a .fst) (b .fst))
      → Category._⋆_ (ωSET ℓ) {z = ΔF ℓ ⟅ X ⟆} (e .fst) (b .snd) ≡ a .snd
      → CatIsoⱽ R a b
    isoR e tri =
      reindexCatIsoⱽChosenReind (Codomain (ωSET ℓ)) (ΔF ℓ)
        ⦃ CodomainReind (ωSET ℓ) ⦄
        (CatIsoⱽCodomain (ωSET ℓ) e tri)

  private
    transferredTerminal : Terminalsⱽ (ωSETCod ℓ)
    transferredTerminal X =
      TerminalⱽChangeOfObjects R (Σω ℓ) ⦃ RReind ⦄
        (TerminalsⱽReindexChosenReind (Codomain (ωSET ℓ)) (ΔF ℓ)
          ⦃ CodomainReind (ωSET ℓ) ⦄
          TerminalsⱽCodomain X)
        𝟙ω
        (isoR
          ( πω ℓ 𝟙ω
          , isiso ((λ n x → x , tt*) , λ n x x' p i → p i , tt*)
              (ωHom≡ {Y = ΔF ℓ ⟅ X ⟆} refl)
              (ωHom≡ {Y = ∫ω ℓ 𝟙ω} refl))
          refl)

  TerminalsⱽωSETCod : Terminalsⱽ (ωSETCod ℓ)
  TerminalsⱽωSETCod X .fst = 𝟙ω
  TerminalsⱽωSETCod X .snd = improvePshIso (transferredTerminal X .snd)
    ((λ _ _ → tt) , refl)
    ((λ _ _ → !ω) , funExt λ _ → funExt λ _ → ωSETCodHom≡ ℓ refl refl)

  module _ {X Y : hSet ℓ} (f : ⟨ X ⟩ → ⟨ Y ⟩) where
    Pullω : ωFam ℓ Y → ωFam ℓ X
    Pullω Q x = Fibω ℓ Q (f x)

  module _ {X Y : hSet ℓ} (f : ⟨ Y ⟩ → ⟨ X ⟩) (Q : ωFam ℓ X) where
    private
      V = Pullbackω {L = ∫ω ℓ Q} {M = ΔF ℓ ⟅ X ⟆} {R = ΔF ℓ ⟅ Y ⟆}
        (πω ℓ Q) (ΔF ℓ .F-hom {x = Y} {y = X} f)

      Vext : ∀ {n} {w w' : V .fst .fst n} → w .fst ≡ w' .fst → w ≡ w'
      Vext = PullbackωEq {L = ∫ω ℓ Q} {M = ΔF ℓ ⟅ X ⟆} {R = ΔF ℓ ⟅ Y ⟆}
        (πω ℓ Q) (ΔF ℓ .F-hom {x = Y} {y = X} f)

      toPb : ωHom (∫ωT ℓ (Pullω f Q)) (V .fst)
      toPb .fst n z = (z .snd .fst , z .fst) , z .snd .snd
      toPb .snd n z z' p =
        Vext λ i → p i .snd .fst , p i .fst

      fromPb : ωHom (V .fst) (∫ωT ℓ (Pullω f Q))
      fromPb .fst n w = w .fst .snd , w .fst .fst , w .snd
      fromPb .snd n w w' p = ΣPathP
        ( (λ i → p i .fst .snd)
        , FibωPathP ℓ {Q = Q} (λ i → f (p i .fst .snd))
            λ i → p i .fst .fst)

      transferred : CartesianLift (ωSETCod ℓ) f Q
      transferred =
        CartesianLiftChangeOfObjects R (Σω ℓ) ⦃ RReind ⦄ f
          (isFibrationReindexChosenReind (Codomain (ωSET ℓ)) (ΔF ℓ)
            ⦃ CodomainReind (ωSET ℓ) ⦄
            (isFibrationCodomain PullbacksωSET) (Σω ℓ Q) Y f)
          (Pullω f Q)
          (isoR (toPb , isiso fromPb
              (ωHom≡ {Y = V} refl) (ωHom≡ {Y = ∫ω ℓ (Pullω f Q)} refl))
            (ωHom≡ {Y = ΔF ℓ ⟅ Y ⟆} refl))

      pullωπ : ωSETCod.Hom[ f ][ Pullω f Q , Q ]
      pullωπ = mkω ℓ ((λ n z → z .snd) , λ n z z' e i → e i .snd .fst)

      pullωIntro : ∀ {W} {g : ⟨ W ⟩ → ⟨ Y ⟩} {c : ωFam ℓ W}
        → ωSETCod.Hom[ (λ w → f (g w)) ][ c , Q ]
        → ωSETCod.Hom[ g ][ c , Pullω f Q ]
      pullωIntro {g = g} φ = mkω ℓ
        ( (λ n z → (g (z .fst) , ptω ℓ φ .fst n z) , refl)
        , λ n z z' e → ΣPathP
            ( cong (λ z → g (z .fst)) e
            , FibωPathP ℓ (cong (λ z → f (g (z .fst))) e)
                (φ .fst .snd n z z' e)))

    CartesianLiftωSETCod : CartesianLift (ωSETCod ℓ) f Q
    CartesianLiftωSETCod .fst = Pullω f Q
    CartesianLiftωSETCod .snd = improvePshIso (transferred .snd)
      ( (λ _ hᴰ → hᴰ ωSETCod.⋆ᴰ pullωπ)
      , funExt λ _ → funExt λ hᴰ → ωSETCodHom≡ ℓ refl refl)
      ( (λ _ → pullωIntro)
      , funExt λ _ → funExt λ φ → ωSETCodHom≡ ℓ refl
          (funExt λ n → funExt λ z → ΣPathP (refl , FibωPathP ℓ refl refl)))

  isFibrationωSETCod : isFibration (ωSETCod ℓ)
  isFibrationωSETCod Q Y f = CartesianLiftωSETCod f Q

  private
    module ω = Category (ωSET ℓ)
    module Cod = Fibers (Codomain (ωSET ℓ))

  module _ {B : ωSet ℓ} {a : Cod.ob[ B ]}
    (f : Cod.v[ B ] [ ▷Codomain PullbacksωSET ▷F nextNT a , a ]) where
    private
      A = a .fst
      p = a .snd

      Pext = PullbackωEq {L = ▷ωSet A} {M = ▷ωSet B} {R = B}
        (▷Hom p) next

      f-π : ∀ n w → p .fst n (f .fst .fst n w) ≡ w .fst .snd
      f-π n w i = f .snd i .fst n w

      gfixCodomain-it : ∀ n (b : B .fst .fst n)
        → Σ[ x ∈ A .fst .fst n ] p .fst n x ≡ b
      gfixCodomain-it zero b .fst = f .fst .fst zero ((tt* , b) , refl)
      gfixCodomain-it zero b .snd = f-π zero _
      gfixCodomain-it (suc n) b .fst = f .fst .fst (suc n)
        ( (gfixCodomain-it n (B .fst .snd n b) .fst , b)
        , gfixCodomain-it n (B .fst .snd n b) .snd)
      gfixCodomain-it (suc n) b .snd = f-π (suc n) _

      gfixCodomain-nat : ∀ n b
        → A .fst .snd n (gfixCodomain-it (suc n) b .fst)
          ≡ gfixCodomain-it n (B .fst .snd n b) .fst
      gfixCodomain-nat zero b = f .fst .snd zero _ _ (Pext refl)
      gfixCodomain-nat (suc n) b = f .fst .snd (suc n) _ _
        (Pext (≡-× (gfixCodomain-nat n (B .fst .snd (suc n) b)) refl))

      gfixCodomain : Cod.v[ B ] [ TerminalsⱽCodomain B .fst , a ]
      gfixCodomain .fst .fst n b = gfixCodomain-it n b .fst
      gfixCodomain .fst .snd n b b' e =
        gfixCodomain-nat n b ∙ cong (λ b → gfixCodomain-it n b .fst) e
      gfixCodomain .snd = ωHom≡ {Y = B} λ i n b → gfixCodomain-it n b .snd i

      nf = nextCodomainHom PullbacksωSET ▷F nextNT a

      gfixCodomain-fixed-pt : ∀ n b
        → f .fst .fst n
            (nextCodomainHom PullbacksωSET ▷F nextNT a .fst .fst n
              (gfixCodomain-it n b .fst))
          ≡ gfixCodomain-it n b .fst
      gfixCodomain-fixed-pt zero b =
        cong (f .fst .fst zero) (Pext (≡-× refl (gfixCodomain-it zero b .snd)))
      gfixCodomain-fixed-pt (suc n) b = cong (f .fst .fst (suc n))
        (Pext (≡-× (gfixCodomain-nat n b) (gfixCodomain-it (suc n) b .snd)))

    guarded-fixed-pointsⱽωSET : fixed-pointⱽ (Codomain (ωSET ℓ)) B
      (TerminalsⱽCodomain B .fst)
      (nextCodomainHom PullbacksωSET ▷F nextNT a Cod.⋆ⱽ f)
    guarded-fixed-pointsⱽωSET .fst = gfixCodomain
    guarded-fixed-pointsⱽωSET .snd = Codomain≡ (ωSET ℓ) refl
      ( Codomain-reind-fst (ωSET ℓ) (ω.⋆IdL ω.id)
          (gfixCodomain Cod.⋆ᴰ (nf Cod.⋆ⱽ f))
      ∙ cong (ω._⋆_ {x = B} {y = A} {z = A} (gfixCodomain .fst))
          (Codomain-reind-fst (ωSET ℓ) (ω.⋆IdL ω.id) (nf Cod.⋆ᴰ f))
      ∙ ωHom≡ {Y = A} (funExt λ n → funExt (gfixCodomain-fixed-pt n)))

  module _ {X : hSet ℓ} (P : ωFam ℓ X) where
    ▷ω : ωFam ℓ X
    ▷ω x = ▷ωSet (Fibω ℓ P x)

    private
      V = Pullbackω {L = ▷ωSet (∫ω ℓ P)} {M = ▷ωSet (ΔF ℓ ⟅ X ⟆)}
        {R = ΔF ℓ ⟅ X ⟆} (▷Hom (πω ℓ P)) next

      Vext = PullbackωEq {L = ▷ωSet (∫ω ℓ P)} {M = ▷ωSet (ΔF ℓ ⟅ X ⟆)}
        {R = ΔF ℓ ⟅ X ⟆} (▷Hom (πω ℓ P)) next

      to : ωHom (∫ωT ℓ ▷ω) (V .fst)
      to .fst zero (x , _) = (tt* , x) , refl
      to .fst (suc n) (x , w , e) = (w , x) , e
      to .snd zero z z' q = Vext λ i → tt* , q i .fst
      to .snd (suc n) z z' q = Vext λ i → q i .snd .fst , q i .fst

      from : ωHom (V .fst) (∫ωT ℓ ▷ω)
      from .fst zero ((_ , x) , _) = x , tt*
      from .fst (suc n) ((w , x) , e) = x , w , e
      from .snd zero w w' q i = q i .fst .snd , tt*
      from .snd (suc n) w w' q = ΣPathP
        ( (λ i → q i .fst .snd)
        , FibωPathP ℓ {Q = P} (λ i → q i .fst .snd) λ i → q i .fst .fst)

    ▷ωIso : CatIsoⱽ R (Σω ℓ ▷ω)
      (▷Codomain PullbacksωSET ▷F nextNT (Σω ℓ P))
    ▷ωIso = isoR
      ( to
      , isiso from
          (ωHom≡ {Y = V} (funExt λ
            { zero → funExt λ w → Vext refl
            ; (suc n) → refl }))
          (ωHom≡ {Y = ∫ω ℓ ▷ω} (funExt λ
            { zero → refl
            ; (suc n) → refl })))
      (ωHom≡ {Y = ΔF ℓ ⟅ X ⟆} (funExt λ
        { zero → refl
        ; (suc n) → refl }))

  ωSETCod-Guarded : GuardedLogic (SET ℓ) (ℓ-suc ℓ) ℓ
  ωSETCod-Guarded = GuardedLogicChangeOfObjects
    (reindexGuardedLogicChosenReind (ΔF ℓ)
      (GuardedLogicCodomain PullbacksωSET ▷F nextNT
        guarded-fixed-pointsⱽωSET)
      ⦃ CodomainReind (ωSET ℓ) ⦄)
    ⦃ RReind ⦄ (Σω ℓ) ▷ω ▷ωIso isFibrationωSETCod TerminalsⱽωSETCod
