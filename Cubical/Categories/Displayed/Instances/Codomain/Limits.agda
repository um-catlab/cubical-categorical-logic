{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Limits where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Pullback.Alt using (Pullbacks; Slice)
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.Codomain.Base

private
  variable
    ℓC ℓC' : Level

open PshHom
open PshIso
open UniversalElement

module _ {C : Category ℓC ℓC'} where
  private
    module C = Category C
    module Cod = Fibers (Codomain C)

  TerminalsⱽCodomain : Terminalsⱽ (Codomain C)
  TerminalsⱽCodomain x .fst = x , C.id
  TerminalsⱽCodomain x .snd .trans .N-ob _ _ = tt
  TerminalsⱽCodomain x .snd .trans .N-hom _ _ _ _ = refl
  TerminalsⱽCodomain x .snd .nIso (Γ , c , k) .fst _ =
    c .snd C.⋆ k , C.⋆IdR _
  TerminalsⱽCodomain x .snd .nIso _ .snd .fst _ = refl
  TerminalsⱽCodomain x .snd .nIso _ .snd .snd h =
    Codomain≡ C refl (sym (h .snd) ∙ C.⋆IdR _)

  module _ (pb : Pullbacks C) where
    private
      pbIso : ∀ {m} (a b : Cod.ob[ m ])
        → PshIso (Slice C m [-, pb (a .snd) (b .snd) .vertex ])
            (BinProductProf (Slice C m) ⟅ a , b ⟆)
      pbIso a b = UniversalElementNotation.asPshIso (pb (a .snd) (b .snd))

    BinProductsⱽCodomain : BinProductsⱽ (Codomain C)
    BinProductsⱽCodomain {m} a b .fst = pb (a .snd) (b .snd) .vertex
    BinProductsⱽCodomain {m} a b .snd .trans .N-ob (Γ , c , k) =
      pbIso a b .trans .N-ob (c .fst , c .snd C.⋆ k)
    BinProductsⱽCodomain {m} a b .snd .trans .N-hom
      (Δ , d , k') (Γ , c , k) (γ , γᴰ , e) h =
      cong (pbIso a b .trans .N-ob (d .fst , d .snd C.⋆ k'))
        (Codomain≡ C refl (Codomain-reind-fst C e _))
      ∙ pbIso a b .trans .N-hom _ _ σ h
      ∙ ΣPathP
        ( Codomain≡ C refl (sym (Codomain-reind-fst C e _))
        , Codomain≡ C refl (sym (Codomain-reind-fst C e _)))
      where
      σ : Slice C m [ (d .fst , d .snd C.⋆ k') , (c .fst , c .snd C.⋆ k) ]
      σ .fst = γᴰ .fst
      σ .snd =
        sym (C.⋆Assoc _ _ _)
        ∙ cong (C._⋆ k) (γᴰ .snd)
        ∙ C.⋆Assoc _ _ _
        ∙ cong (d .snd C.⋆_) e
    BinProductsⱽCodomain {m} a b .snd .nIso (Γ , c , k) =
      pbIso a b .nIso (c .fst , c .snd C.⋆ k)
