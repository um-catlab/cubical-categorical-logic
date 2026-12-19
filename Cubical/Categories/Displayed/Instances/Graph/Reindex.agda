{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Graph.Reindex where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Bifunctor
open import Cubical.Categories.Profunctor.Relator
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Instances.TotalCategory using (∫C)
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.Graph.Base using (Graph)
open import Cubical.Categories.Displayed.Instances.Graph.Presheaf using (Element)
open import Cubical.Categories.Displayed.Instances.Graph.ChosenReind
open import Cubical.Categories.Displayed.Instances.Graph.Fibration
open import Cubical.Categories.Displayed.Instances.SimpleTotalCategoryL
open import Cubical.Categories.Displayed.Instances.TotalCategory.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind

open UniversalElement

private
  variable
    ℓA ℓA' ℓB ℓB' ℓC ℓC' ℓD ℓD' ℓS : Level

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {B : Category ℓB ℓB'}
  (R : C o-[ ℓS ]-* D) (K : Functor B D) where
  private
    module Reindexed = ChosenReindNotation
      (reindexChosenReind (∫CᴰslReind (GraphReind R)) K)
    module Composed = ChosenReindNotation (∫CᴰslReind (GraphReind (R ∘Fr K)))

  _ : ∀ {b} → Reindexed.ob[ b ] ≡ Composed.ob[ b ]
  _ = refl

  _ : ∀ {b b'} {h : B [ b , b' ]} {a a'}
    → Reindexed.Hom[ h ][ a , a' ] ≡ Composed.Hom[ h ][ a , a' ]
  _ = refl

  _ : ∀ {b} {a : Reindexed.ob[ b ]}
    → Reindexed.idᴰ {p = a} .fst ≡ Composed.idᴰ {p = a} .fst
  _ = refl

  _ : ∀ {b b' b''} {h : B [ b , b' ]} {h' : B [ b' , b'' ]} {a a' a''}
    (φ : Reindexed.Hom[ h ][ a , a' ]) (ψ : Reindexed.Hom[ h' ][ a' , a'' ])
    → (φ Reindexed.⋆ᴰ ψ) .fst ≡ (φ Composed.⋆ᴰ ψ) .fst
  _ = λ φ ψ → refl

  _ : ∀ {b b'} {h h' : B [ b , b' ]} {a a'} (e : h ≡ h')
    (φ : Reindexed.Hom[ h ][ a , a' ])
    → Reindexed.reind⟨ e ⟩ φ ≡ Composed.reind⟨ e ⟩ φ
  _ = λ e φ → refl

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'} {A : Category ℓA ℓA'}
  (R : C o-[ ℓS ]-* D) (H : Functor A C) where
  private
    module Reindexed = ChosenReindNotation
      (reindexChosenReind (GraphReind R) (H ×F Id))
    module Composed = ChosenReindNotation (GraphReind (R ∘Fl (H ^opF)))

  _ : ∀ {a d} → Reindexed.ob[ a , d ] ≡ Composed.ob[ a , d ]
  _ = refl

  _ : ∀ {x y} {h : (A ×C D) [ x , y ]} {r s}
    → Reindexed.Hom[ h ][ r , s ] ≡ Composed.Hom[ h ][ r , s ]
  _ = refl

  _ : ∀ {x y} {h h' : (A ×C D) [ x , y ]} {r s} (e : h ≡ h')
    (φ : Reindexed.Hom[ h ][ r , s ])
    → Reindexed.reind⟨ e ⟩ φ ≡ Composed.reind⟨ e ⟩ φ
  _ = λ e φ → refl

module _ {E : Category ℓC ℓC'} {B : Category ℓB ℓB'}
  (M : Functor (E ×C E) E) (I J : Functor B E) where
  private
    module Relations = ChosenReindNotation
      (reindexChosenReind (∫CᴰslReind (GraphReind (HomBif E))) (M ∘F (I ,F J)))
    module Spans = ChosenReindNotation
      (∫CᴰslReind (GraphReind (HomBif E ∘Fr (M ∘F (I ,F J)))))
    module Diagonal = ChosenReindNotation
      (reindexChosenReind
        (∫CᴰslReind (GraphReind (HomBif E ∘Fr (M ∘F (Id ,F Id))))) I)
    module IdentityExtension = ChosenReindNotation
      (∫CᴰslReind (GraphReind (HomBif E ∘Fr (M ∘F (I ,F I)))))

  _ : ∀ {b} → Relations.ob[ b ] ≡ Spans.ob[ b ]
  _ = refl

  _ : ∀ {b b'} {h : B [ b , b' ]} {a a'}
    → Relations.Hom[ h ][ a , a' ] ≡ Spans.Hom[ h ][ a , a' ]
  _ = refl

  _ : ∀ {b b'} {h h' : B [ b , b' ]} {a a'} (e : h ≡ h')
    (φ : Relations.Hom[ h ][ a , a' ])
    → Relations.reind⟨ e ⟩ φ ≡ Spans.reind⟨ e ⟩ φ
  _ = λ e φ → refl

  _ : ∀ {b} → Diagonal.ob[ b ] ≡ IdentityExtension.ob[ b ]
  _ = refl

  _ : ∀ {b b'} {h : B [ b , b' ]} {a a'}
    → Diagonal.Hom[ h ][ a , a' ] ≡ IdentityExtension.Hom[ h ][ a , a' ]
  _ = refl
