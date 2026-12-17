{-# OPTIONS --lossy-unification #-}
-- The coherence proofs follow Cruttwell, "Normed Spaces and the Change of Base for Enriched
-- Categories" (2008), §4.1–4.2. In particular his "apply N monoidally" idiom and his interaction
-- lemmas 4.1.1 (unit) and 4.1.3 (associativity).
module Cubical.Categories.Enriched.Unbundled.BaseChange where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Functor

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Enriched.Unbundled.Base
open import Cubical.Categories.Enriched.Unbundled.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Monoidal.NaturalTransformation.Base
open import Cubical.Categories.Reasoning.Core
import Cubical.Categories.Monoidal.Reasoning as MonRes

module OnObjs
  {ℓV ℓV' : Level} {V : MonoidalCategory ℓV ℓV'}
  {ℓU ℓU' : Level} {U : MonoidalCategory ℓU ℓU'}
  (Fl : LaxMonoidalFunctor V U) where

  private
    module V = MonoidalCategory V
    module U = MonoidalCategory U
    module F = LaxMonoidalFunctor Fl
    open LaxMonoidalFunctor Fl
  open NatTrans
  open Reasoning U.C
  open MonRes U

  {-
   Cruttwell Lemma 4.1.1, left unitality
   Given a commuting triangle in V witnessing that some composite
   realises the left unitor of A, applying F monoidally yields the
   corresponding triangle in U for F(A).
   Cruttwell leaves implicit that, to instantiate for unitality, you need
   to post-compose with `F-hom V.id ≡ U.id` in the result
  -}
  lem-411-L : ∀ {A B C : V.ob}
              (f : V.C [ V.unit , B ]) (g : V.C [ A , C ])
              (h : V.C [ B V.⊗ C , A ])
            → V.η⟨ A ⟩ ≡ (f V.⊗ₕ g) V.⋆ h
            → U.η⟨ F-ob A ⟩
              ≡ (ε̂ f U.⊗ₕ F-hom g) U.⋆ μ̂ h
  lem-411-L {A}{B}{C} f g h eq =
      U.η⟨ F-ob A ⟩
        -- ηε-law, then left-whisker the (μ-nat with F(eq) glued on the right).
        ≡⟨ sym (ηε-law A)
         ∙ extendˡ (glueTriR (sym (μ .N-hom (f , g)))
                             (sym (cong F-hom eq ∙ F-seq _ _))) ⟩
      ((ε U.⊗ₕ U.id) U.⋆ (F-hom f U.⊗ₕ F-hom g)) U.⋆ μ̂ h
        -- Cruttwell leaves this step implicit
        ≡⟨ cong (U._⋆ μ̂ h) merge₁ˡ ⟩
      (ε̂ f U.⊗ₕ F-hom g) U.⋆ μ̂ h
        ∎

  -- Right-unit mirror of Lemma 4.1.1.
  lem-411-R : ∀ {A B C : V.ob}
              (f : V.C [ A , B ]) (g : V.C [ V.unit , C ])
              (h : V.C [ B V.⊗ C , A ])
            → V.ρ⟨ A ⟩ ≡ (f V.⊗ₕ g) V.⋆ h
            → U.ρ⟨ F-ob A ⟩
              ≡ (F-hom f U.⊗ₕ ε̂ g) U.⋆ μ̂ h
  lem-411-R {A}{B}{C} f g h eq =
      U.ρ⟨ F-ob A ⟩
        ≡⟨ sym (ρε-law A)
         ∙ extendˡ (glueTriR (sym (μ .N-hom (f , g)))
                             (sym (cong F-hom eq ∙ F-seq _ _))) ⟩
      ((U.id U.⊗ₕ ε) U.⋆ (F-hom f U.⊗ₕ F-hom g)) U.⋆ μ̂ h
        ≡⟨ cong (U._⋆ μ̂ h) merge₂ˡ ⟩
      (F-hom f U.⊗ₕ ε̂ g) U.⋆ μ̂ h
        ∎

  {-
    Cruttwell Lemma 4.1.3, associativity
    Note that the ⋆Assoc pentagon is mirrored compared to Cruttwell
    bc `α` goes the opposite direction
  -}
  lem-413 : ∀ {A B C D E F' : V.ob}
            (f : V.C [ A V.⊗ B , D ]) (g : V.C [ B V.⊗ C , E ])
            (h : V.C [ D V.⊗ C , F' ]) (k : V.C [ A V.⊗ E , F' ])
          → (V.α⟨ A , B , C ⟩ V.⋆ (f V.⊗ₕ V.id)) V.⋆ h
            ≡ (V.id V.⊗ₕ g) V.⋆ k
          → (U.α⟨ F-ob A , F-ob B , F-ob C ⟩ U.⋆ (μ̂ f U.⊗ₕ U.id))
              U.⋆ μ̂ h
            ≡ (U.id U.⊗ₕ μ̂ g) U.⋆ μ̂ k
  lem-413 {A}{B}{C}{D}{E}{F'} f g h k eq =
    let α    = U.α⟨ F-ob A , F-ob B , F-ob C ⟩
        μab  = μ⟨ A , B ⟩
        μdc  = μ⟨ D , C ⟩
        μbc  = μ⟨ B , C ⟩
        μab-c = μ⟨ A V.⊗ B , C ⟩
        μa-bc = μ⟨ A , B V.⊗ C ⟩
        μae  = μ⟨ A , E ⟩

        -- *left parallelogram*: μ-naturality at (f, V.id),
        -- with Ff• id -> Ff • Fid -> F(f⊗id) (this part is elided by Cruttwell)
        nat-f : (F-hom f U.⊗ₕ U.id) U.⋆ μdc
                ≡ μab-c U.⋆ F-hom (f V.⊗ₕ V.id)
        nat-f = cong (λ z → (F-hom f U.⊗ₕ z) U.⋆ μdc) (sym F-id)
                ∙ μ .N-hom (f , V.id)

        -- *right parallelogram*: μ-naturality at (V.id, g).
        nat-g : (U.id U.⊗ₕ F-hom g) U.⋆ μae
                ≡ μa-bc U.⋆ F-hom (V.id V.⊗ₕ g)
        nat-g = cong (λ z → (z U.⊗ₕ F-hom g) U.⋆ μae) (sym F-id)
                ∙ μ .N-hom (V.id , g)

        -- *bottom pentagon*: F applied to the V-pentagon eq.
        F-eq : F-hom V.α⟨ A , B , C ⟩ U.⋆ (F-hom (f V.⊗ₕ V.id) U.⋆ F-hom h)
             ≡ F-hom (V.id V.⊗ₕ g) U.⋆ F-hom k
        F-eq = cong (F-hom V.α⟨ A , B , C ⟩ U.⋆_) (sym (F-seq _ _))
             ∙ sym (F-seq _ _)
             ∙ cong F-hom (sym (V.⋆Assoc _ _ _) ∙ eq)
             ∙ F-seq _ _
    in
      (α U.⋆ (μ̂ f U.⊗ₕ U.id)) U.⋆ μ̂ h
        -- LEFT: bifunctoriality split of μ̂ f ⊗ U.id, then reassoc.
        ≡⟨ cong (U._⋆ μ̂ h) (pushʳ split₁ˡ) ∙ U.⋆Assoc _ _ _ ⟩
      (α U.⋆ (μab U.⊗ₕ U.id))
        U.⋆ ((F-hom f U.⊗ₕ U.id) U.⋆ (μdc U.⋆ F-hom h))
        -- MIDDLE: paste four Cruttwell regions, each visible as a single cong.
        ≡⟨   cong ((α U.⋆ (μab U.⊗ₕ U.id)) U.⋆_) (extendʳ nat-f)   -- LEFT parallelogram
           ∙ sym (U.⋆Assoc _ _ _)
           ∙ cong (U._⋆ (F-hom (f V.⊗ₕ V.id) U.⋆ F-hom h))
                  (αμ-law A B C)                                    -- TOP hexagon
           ∙ U.⋆Assoc _ _ _
           ∙ cong (((U.id U.⊗ₕ μbc) U.⋆ μa-bc) U.⋆_) F-eq           -- BOTTOM pentagon
           ∙ sym (U.⋆Assoc _ _ _)
           ∙ cong (U._⋆ F-hom k) (extendˡ (sym nat-g)) ⟩            -- RIGHT parallelogram
      (((U.id U.⊗ₕ μbc) U.⋆ (U.id U.⊗ₕ F-hom g)) U.⋆ μae) U.⋆ F-hom k
        -- RIGHT: bifunctoriality merge (U.id ⊗ μbc) ⋆ (U.id ⊗ F(g)) = U.id ⊗ μ̂ g, then reassoc.
        ≡⟨ cong (λ z → (z U.⋆ μae) U.⋆ F-hom k) (sym split₂ˡ)
           ∙ U.⋆Assoc _ _ _ ⟩
      (U.id U.⊗ₕ μ̂ g) U.⋆ (μae U.⋆ F-hom k)
        ∎


  module _ {ℓob : Level} {ob : Type ℓob} (C' : EnrichedCategoryStr V ob) where
    private module C' = EnrichedCategoryStr C'
    open EnrichedCategoryStr

    BaseChange : EnrichedCategoryStr U ob
    BaseChange .Hom[_,_] x y = F-ob C'.Hom[ x , y ]
    BaseChange .id = ε̂ C'.id
    BaseChange .seq x y z = μ̂ (C'.seq x y z)
    BaseChange .⋆IdL x y =
      lem-411-L C'.id V.id (C'.seq x x y) (C'.⋆IdL x y)
      ∙ cong (λ k → (ε̂ C'.id U.⊗ₕ k) U.⋆ μ̂ (C'.seq x x y)) F-id
    BaseChange .⋆IdR x y =
      lem-411-R V.id C'.id (C'.seq x y y) (C'.⋆IdR x y)
      ∙ cong (λ k → (k U.⊗ₕ ε̂ C'.id) U.⋆ μ̂ (C'.seq x y y)) F-id
    BaseChange .⋆Assoc x y z w =
      sym (U.⋆Assoc _ _ _)
      ∙ lem-413 (C'.seq x y z) (C'.seq y z w) (C'.seq x z w) (C'.seq x y w)
        (V.⋆Assoc _ _ _ ∙ C'.⋆Assoc x y z w)

  module _
    {ℓobC : Level} {obC : Type ℓobC} {C' : EnrichedCategoryStr V obC}
    {ℓobD : Level} {obD : Type ℓobD} {D' : EnrichedCategoryStr V obD}
    {F-ob : obC → obD} (F' : EnrichedFunctorStr V C' D' F-ob)    
    where
    open EnrichedFunctorStr
    BaseChange1 : EnrichedFunctorStr U (BaseChange C') (BaseChange D') F-ob
    BaseChange1 .F-hom = F.F-hom (F-hom F')
    BaseChange1 .F-id = (U.⋆Assoc _ _ _
           ∙ cong (F.ε U.⋆_) (sym (F.F-seq _ _) ∙ cong F.F-hom (F-id F')))
    -- μ-naturality pushes `μ` past the tensor of `F(F'-hom)`, then
    -- `F-seq F'` (wrapped in `cong F-hom`, with F-seq of F to split/fuse)
    -- rewrites the V-level composite `(F'₁ ⊗ F'₁) ⋆ D'.seq ≡ C'.seq ⋆ F'₁`.
    BaseChange1 .F-seq {X}{Y}{Z} =
        extendʳ (F.μ .N-hom (F-hom F' , F-hom F'))
      ∙ cong (F.μ⟨ _ , _ ⟩ U.⋆_)
             (sym (F.F-seq _ _)
              ∙ cong F.F-hom (F-seq F')
              ∙ F.F-seq _ _)
      ∙ sym (U.⋆Assoc _ _ _)


module _
  {ℓV ℓV' : Level} {V : MonoidalCategory ℓV ℓV'}
  {ℓob : Level} {ob : Type ℓob} (C' : EnrichedCategoryStr V ob) where
  open EnrichedFunctorStr
  open EnrichedCategoryStr
  private
    module V = MonoidalCategory V
    module C' = EnrichedCategoryStr C'

  IdId* : EnrichedFunctorStr V C' (OnObjs.BaseChange IdLax C') (λ x → x)
  IdId* .F-hom = V.id
  IdId* .F-id = V.⋆IdR _ ∙ sym (V.⋆IdL _)
  IdId* .F-seq {X}{Y}{Z} =
      cong (V._⋆ (V.id V.⋆ C'.seq X Y Z)) (V.─⊗─ .Functor.F-id)
    ∙ V.⋆IdL _
    ∙ V.⋆IdL _
    ∙ sym (V.⋆IdR _)

-- Prop 4.3.1 (Cruttwell 2008): a monoidal natural transformation
-- φ : N ⇒ M induces, for each V-enrichment X on C, a W-functor
-- φ*(X) : N*(X) ⇒ M*(X) between the base changes, whose underlying
-- functor is `Id` and whose strength at (x, y) is `φ ⟦ X(x,y) ⟧`.
--
-- (The second half of Prop 4.3.1 — 2-naturality — is deferred because
-- BaseChange is not yet a 2-functor here, only its action on objects.)

open import Cubical.Categories.Monoidal.NaturalTransformation.Base

module OnMorphs
  {ℓob : Level} {ob : Type ℓob}
  {ℓV ℓV' : Level} {V : MonoidalCategory ℓV ℓV'}
  (C' : EnrichedCategoryStr V ob)
  {ℓU ℓU' : Level} {U : MonoidalCategory ℓU ℓU'}
  {Nl Ml : LaxMonoidalFunctor V U}
  (φ : MonoidalNatTrans V U Nl Ml)
  where
  private
    module φ = MonoidalNatTrans φ
    module Nl = LaxMonoidalFunctor Nl
    module Ml = LaxMonoidalFunctor Ml
    module V = MonoidalCategory V
    module U = MonoidalCategory U
    module C' = EnrichedCategoryStr C'
    open Reasoning U.C
    open EnrichedCategoryStr
    open EnrichedFunctorStr

    N* : EnrichedCategoryStr U ob
    N* = OnObjs.BaseChange Nl C'
    M* : EnrichedCategoryStr U ob
    M* = OnObjs.BaseChange Ml C'

  -- Prop 4.3.1: φ*(C') is a U-functor.
  BaseChange : EnrichedFunctorStr U N* M* (λ x → x)
  BaseChange .F-hom = φ.φ ⟦ C'.Hom[ _ , _ ] ⟧
  BaseChange .F-id = glueTriL (φ.φ .NatTrans.N-hom C'.id) φ.ε-law
  BaseChange .F-seq {X}{Y}{Z} = glue (φ.μ-law C'.Hom[ X , Y ] C'.Hom[ Y , Z ])
         (sym (φ.φ .NatTrans.N-hom (C'.seq X Y Z)))
