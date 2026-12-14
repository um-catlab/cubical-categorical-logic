module Cubical.Categories.Monoidal.GuardedTermModel where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Monoidal.NaturalTransformation.Base

open Functor

private
  variable
    ℓV ℓV' : Level

module _ {V : MonoidalCategory ℓV ℓV'} where
  private
    module V = MonoidalCategory V

  module _ (▷Lax : LaxMonoidalFunctor V V) (next : MonoidalNatTrans V V IdLax ▷Lax) where
    private
      ▷F : V.ob → V.ob
      ▷F = ▷Lax .LaxMonoidalFunctor.F .F-ob

      next⟦_⟧ : ∀ X → V.Hom[ X , ▷F X ]
      next⟦ X ⟧ = next .MonoidalNatTrans.N-ob X

    record IsGuardedTermModelStr : Type (ℓ-max ℓV ℓV') where
      field
        fix : ∀ {X} → V.Hom[ ▷F X , X ] → V.Hom[ V.unit , X ]
        fix-fix : ∀ {X} (f : V.Hom[ ▷F X , X ])
          → fix f ≡ (fix f V.⋆ next⟦ X ⟧) V.⋆ f
        fix-uniq : ∀ {X} (f : V.Hom[ ▷F X , X ]) (u : V.Hom[ V.unit , X ])
          → u ≡ (u V.⋆ next⟦ X ⟧) V.⋆ f → u ≡ fix f

record GuardedTermModelStr (V : MonoidalCategory ℓV ℓV') : Type (ℓ-max ℓV ℓV') where
  private
    module V = MonoidalCategory V    
  field
    ▷Lax : LaxMonoidalFunctor V V
    next : MonoidalNatTrans V V IdLax ▷Lax
    isGuardedTermModelStr : IsGuardedTermModelStr ▷Lax next
  open IsGuardedTermModelStr isGuardedTermModelStr public

  ▷F : V.ob → V.ob
  ▷F = ▷Lax .LaxMonoidalFunctor.F .F-ob

  next⟦_⟧ : ∀ X → V.Hom[ X , ▷F X ]
  next⟦ X ⟧ = next .MonoidalNatTrans.N-ob X

  -- TODO: Should this go in Cubical.Categories.Enriched.Unbundled.Enrichment.EnrichedLob ?
  open import Cubical.Categories.Enriched.Unbundled.Base
  open import Cubical.Categories.Enriched.Unbundled.Functor V renaming (EnrichedFunctorStr to EF)
  open import Cubical.Categories.Enriched.Unbundled.BaseChange using (module OnObjs)
  open EnrichedCategoryStr
  module _ {ℓob : Level} {ob : Type ℓob} (C' : EnrichedCategoryStr V ob) where  
    private
      ▸*C' = OnObjs.BaseChange ▷Lax C'
      module ▸*C' = EnrichedCategoryStr ▸*C'
      module C' = EnrichedCategoryStr C'
      open import Cubical.Categories.Reasoning.Core
      module φ = MonoidalNatTrans next
      module ▸ = LaxMonoidalFunctor ▷Lax
      open Reasoning V.C
    Next : EF C' ▸*C' (λ x → x)
    Next .EF.F-hom = φ.φ ⟦ C'.Hom[ _ , _ ] ⟧
    Next .EF.F-id =
        φ.φ .NatTrans.N-hom C'.id
      ∙ cong (V._⋆ ▸.F-hom C'.id) (sym (V.⋆IdL _) ∙ φ.ε-law)
    Next .EF.F-seq {X}{Y}{Z} =
        glue (φ.μ-law C'.Hom[ X , Y ] C'.Hom[ Y , Z ])
             (sym (φ.φ .NatTrans.N-hom (C'.seq X Y Z)))
      ∙ cong (V._⋆ φ.φ .NatTrans.N-ob _) (V.⋆IdL _)

record GuardedTermModel (ℓV ℓV' : Level) : Type (ℓ-suc (ℓ-max ℓV ℓV')) where
  field
    V : MonoidalCategory ℓV ℓV'
    guardedTermModelStr : GuardedTermModelStr V
  open GuardedTermModelStr guardedTermModelStr public
  
  
