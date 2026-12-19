{-# OPTIONS --prop --lossy-unification #-}
module Cubical.Categories.Displayed.CBPV.Unary.Instances.GenElt.Sets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.TotalCategory
open import Cubical.Categories.Instances.Sets hiding (PullbacksSET)
open import Cubical.Categories.Instances.WalkingArrow
  renaming (WalkingArrow to KIND; l to 𝓥; r to 𝓒)
open import Cubical.Categories.Presheaf.Morphism.Alt

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Instances.Reindex.Cartesian
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.Fibration
open import Cubical.Categories.Displayed.Instances.Weaken
open import Cubical.Categories.Displayed.Instances.GenElt.Sets
open import Cubical.Categories.Displayed.Instances.GenElt.Colimits
open import Cubical.Categories.Displayed.Instances.GenElt.Fibration
open import Cubical.Categories.Instances.Sets.Properties
open import Cubical.Categories.Displayed.Limits.CartesianV'
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.CBPV.Unary.Additive
open import Cubical.Categories.Displayed.CBPV.Unary.MultiplicativeAdditive
open import Cubical.Categories.Displayed.CBPV.Unary.Base
open import Cubical.Categories.Displayed.CBPV.Unary.Instances.Sets

module _ (ℓ : Level) where
  SetCBPVGenElt : ChosenReindCategoryᴰ (∫C (SetCBPV ℓ)) (ℓ-suc ℓ) ℓ
  SetCBPVGenElt =
    reindexChosenReind (GENELTReind (SET ℓ)) (weakenΠ KIND (SET ℓ))

  private
    module SetCBPVGenElt = ChosenReindNotation SetCBPVGenElt

    SETGenEltCCⱽ^op : CartesianCategoryⱽ (SET ℓ ^op) (ℓ-suc ℓ) ℓ
    SETGenEltCCⱽ^op = cartesiancategoryⱽ (ChosenReind^op (GENELTReind (SET ℓ)))
      (InitialsⱽGENELT InitialSET)
      (BinCoProductsⱽGENELT BinCoProductsSET) isOpfibrationGENELT

    module Cart = CartesianCategoryⱽ
      (CartesianCategoryⱽReindex SETGenEltCCⱽ (weakenΠ KIND (SET ℓ)))
    module OpCart = CartesianCategoryⱽ
      (CartesianCategoryⱽReindex SETGenEltCCⱽ^op (SetCBPVΠTotal^op ℓ))

  SetCBPVGenElt-Uⱽ : hasUⱽ SetCBPVGenElt.Cᴰ
  SetCBPVGenElt-Uⱽ f Bᴰ =
    reindexCartesianLift (GENELTReind (SET ℓ))
      (weakenΠ KIND (SET ℓ))
      (_ , f) Bᴰ
      (isFibrationGENELT PullbacksSET Bᴰ _ f)

  SetCBPVGenElt-Fⱽ : hasFⱽ SetCBPVGenElt.Cᴰ
  SetCBPVGenElt-Fⱽ f Aᴰ =
    f*Aᴰ .fst ,
    pshiso
      (pshhom
        (λ x → f*Aᴰ .snd .PshIso.trans .PshHom.N-ob x)
        (λ c c' g p → f*Aᴰ .snd .PshIso.trans .PshHom.N-hom c c' g p))
      (f*Aᴰ .snd .PshIso.nIso)
    where
    f*Aᴰ = reindexCartesianLift
      (ChosenReind^op (GENELTReind (SET ℓ)))
      (SetCBPVΠ^op ℓ) (_ , f)
      Aᴰ
      (isOpfibrationGENELT Aᴰ _ f)

  SetCBPVGenEltⱽ : MultCBPVCatⱽ (SetCBPV ℓ) (ℓ-suc ℓ) ℓ
  SetCBPVGenEltⱽ .fst = SetCBPVGenElt
  SetCBPVGenEltⱽ .snd .fst = SetCBPVGenElt-Uⱽ
  SetCBPVGenEltⱽ .snd .snd = SetCBPVGenElt-Fⱽ

  SetCBPVGenElt-Initialsⱽ : ValueInitialsⱽ SetCBPVGenElt.Cᴰ
  SetCBPVGenElt-Initialsⱽ A =
    init' .fst ,
    pshiso
      (pshhom
        (λ x → init' .snd .PshIso.trans .PshHom.N-ob x)
        (λ _ _ _ _ → refl))
      (init' .snd .PshIso.nIso)
    where
    init' = OpCart.termⱽ (𝓥 , A)

  SetCBPVGenElt-BinCoProductsⱽ : ValueBinCoProductsⱽ SetCBPVGenElt.Cᴰ
  SetCBPVGenElt-BinCoProductsⱽ A₁ᴰ A₂ᴰ =
    bcp' .fst ,
    pshiso
      (pshhom
        (λ x → bcp' .snd .PshIso.trans .PshHom.N-ob x)
        (λ x y f p → bcp' .snd .PshIso.trans .PshHom.N-hom x y f p))
      (bcp' .snd .PshIso.nIso)
    where
    bcp' = OpCart.bpⱽ A₁ᴰ A₂ᴰ

  SetCBPVGenElt-OpcartesianLifts :
    hasVerticalOpcartesianLiftsAt SetCBPVGenElt.Cᴰ 𝓥
  SetCBPVGenElt-OpcartesianLifts f Aᴰ =
    lift' .fst ,
    pshiso
      (pshhom
        (λ x → lift' .snd .PshIso.trans .PshHom.N-ob x)
        (λ x y g p → lift' .snd .PshIso.trans .PshHom.N-hom x y g p))
      (lift' .snd .PshIso.nIso)
    where
    lift' = OpCart.cartesianLifts Aᴰ _ (_ , f)

  SetMultAddCBPVGenEltⱽ : MultAddCBPVCatⱽ (SetCBPV ℓ) (ℓ-suc ℓ) ℓ
  SetMultAddCBPVGenEltⱽ .fst = SetCBPVGenEltⱽ
  SetMultAddCBPVGenEltⱽ .snd .fst A = Cart.termⱽ (𝓥 , A)
  SetMultAddCBPVGenEltⱽ .snd .snd .fst = Cart.bpⱽ
  SetMultAddCBPVGenEltⱽ .snd .snd .snd .fst f Bᴰ =
    Cart.cartesianLifts Bᴰ _ (_ , f)
  SetMultAddCBPVGenEltⱽ .snd .snd .snd .snd .fst = SetCBPVGenElt-Initialsⱽ
  SetMultAddCBPVGenEltⱽ .snd .snd .snd .snd .snd .fst =
    SetCBPVGenElt-BinCoProductsⱽ
  SetMultAddCBPVGenEltⱽ .snd .snd .snd .snd .snd .snd .fst =
    SetCBPVGenElt-OpcartesianLifts
  SetMultAddCBPVGenEltⱽ .snd .snd .snd .snd .snd .snd .snd .fst B =
    Cart.termⱽ (𝓒 , B)
  SetMultAddCBPVGenEltⱽ .snd .snd .snd .snd .snd .snd .snd .snd .fst = Cart.bpⱽ
  SetMultAddCBPVGenEltⱽ .snd .snd .snd .snd .snd .snd .snd .snd .snd f Bᴰ =
    Cart.cartesianLifts Bᴰ _ (_ , f)

module _
  {ℓ ℓ' : Level}
  (C : CBPVCat ℓ ℓ')
  (A : Categoryᴰ.ob[ C ] 𝓥)
  (S : Section (∫F (points C A))
    (ChosenReindCategoryᴰ.Cᴰ (SetCBPVGenElt ℓ')))
  where
  private
    module C = Categoryᴰ C

  canonicalize : ∀ {k} {X : C.ob[ k ]} (M : C.Hom[ _ ][ A , X ])
    → fiber (S .Section.F-obᴰ (_ , A) .snd) C.idᴰ
    → fiber (S .Section.F-obᴰ (_ , X) .snd) M
  canonicalize M seed .fst = S .Section.F-homᴰ (_ , M) .fst (seed .fst)
  canonicalize M seed .snd =
    funExt⁻ (S .Section.F-homᴰ (_ , M) .snd) (seed .fst)
    ∙∙ cong (C._⋆ᴰ M) (seed .snd)
    ∙∙ C.⋆IdLᴰ M
