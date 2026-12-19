{-# OPTIONS --lossy-unification #-}
module Gluing.CartesianClosedCategory.Conservativity.OverCartesianCategories
  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Quiver.Base
open import Cubical.Data.Quiver.More using (mapQuiverOver)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.PropositionalTruncation
import Cubical.Data.Equality as Eq

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Functors.More
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Presheaf
open import Cubical.Categories.Limits.Cartesian.Base
open import Cubical.Categories.Limits.CartesianClosed.Base
open import Cubical.Categories.Limits.Terminal as Term
open import Cubical.Categories.Limits.Terminal.More as Term

open import Cubical.Categories.Instances.BinProduct
import Cubical.Categories.Instances.Free.CartesianCategory.Base as FCC
open import Cubical.Categories.Instances.Free.CartesianCategory.Uniqueness
  using (FreeCartesianCatFunctor≅)
import Cubical.Categories.Instances.Free.CartesianClosedCategory.Base as FCCC

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Adjoint.Identity
open import Cubical.Categories.Limits.LocallyCartesianClosed
  using (SliceExponentials→DependentProducts)
open import Cubical.Categories.Presheaf.LocallyCartesianClosed
  using (Pullbacks𝓟 ; SliceExponentials𝓟)
open import Cubical.Categories.Displayed.Limits.CartesianV' as V'
open import Cubical.Categories.Displayed.Instances.PropertyOver
open import Cubical.Categories.Displayed.Instances.PropertyOver.Cartesian
open import Cubical.Categories.Displayed.Instances.GenElt.Presheaves
open import Cubical.Categories.Presheaf.CCC
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.StrictHom
open import Cubical.Categories.Presheaf.Nerve
open import Cubical.Categories.Limits.BinProduct.More

open import Gluing.Conservativity

private
  variable ℓQ : Level

open Category
open Functor
open Categoryᴰ
open Section
open PshHomStrict
open PshHom
open NatTrans

module _ (B : Type ℓQ) (Q : QuiverOver B ℓQ) where
  private
    module Q = QuiverOver Q
    ×Q = mapQuiverOver FCC.↑_ Q
    ×⇒Q = mapQuiverOver FCCC.↑_ Q

  FREE-1,× : CartesianCategory _ _
  FREE-1,× = FCC.FreeCartesianCategory B ×Q

  private
    module FREE-1,× = CartesianCategory FREE-1,×

  FREE-1,×,⇒ : CartesianClosedCategory _ _
  FREE-1,×,⇒ = FCCC.FreeCartesianClosedCategory B ×⇒Q

  private
    module FREE-1,×,⇒ = CartesianClosedCategory FREE-1,×,⇒
    ℓ = ℓQ

  ⊆ : Functor FREE-1,×.C FREE-1,×,⇒.C
  ⊆ = FCC.rec B ×Q FREE-1,×,⇒.CC FCCC.↑_ FCCC.gen

  extension : Functor FREE-1,×,⇒.C (PRESHEAF FREE-1,×.C _)
  extension = FCCC.rec B ×⇒Q (CCC-PRESHEAF FREE-1,×.C ℓQ)
    (λ o → YOStrict ⟅ FCC.↑ o ⟆) (λ f → YOStrict ⟪ FCC.gen f ⟫)

  YO≅ext⊆ : NatIso YOStrict (extension ∘F ⊆)
  YO≅ext⊆ = FreeCartesianCatFunctor≅ B ×Q
      (YOStrict , YOStrict-pres-bp FREE-1,×.bp)
      (extension ∘F ⊆ , ext-⊆-bp)
      yo-pres-terminal
      ext-⊆-pres-terminal
      (λ o → PRESHEAF FREE-1,×.C _ .Category.id , idCatIso .snd)
        (λ e → refl , tt)
    where
    PSH-bp = Cartesian-PRESHEAF FREE-1,×.C ℓQ .CartesianCategory.bp

    ext-⊆-bp : preservesProvidedBinProducts (extension ∘F ⊆)
      FREE-1,×.bp
    ext-⊆-bp c c' =
      PSH-bp ((extension ∘F ⊆) .F-ob c , (extension ∘F ⊆) .F-ob c')
        .UniversalElement.universal

    FCC⊤ : Terminal FREE-1,×.C
    FCC⊤ = Terminal'ToTerminal
      (FCC.FreeCartesianCategory B ×Q .CartesianCategory.term)

    yo-pres-terminal : preservesTerminal FREE-1,×.C (PRESHEAF FREE-1,×.C _)
      YOStrict
    yo-pres-terminal =
      preserveOnePreservesAll FREE-1,×.C (PRESHEAF FREE-1,×.C _) YOStrict FCC⊤
      λ P → theHom P , unique P
      where
      module FCC⊤ = TerminalNotation (terminalToUniversalElement FCC⊤)
      theHom : ∀ P → PshHomStrict P (YOStrict ⟅ FCC⊤ .fst ⟆)
      theHom P .N-ob c _ = FCC⊤.!t
      theHom P .N-hom c c' f p' p e = FCC⊤.𝟙extensionality
      unique : ∀ P → (f : PshHomStrict P (YOStrict ⟅ FCC⊤ .fst ⟆))
        → theHom P ≡ f
      unique P f = makePshHomStrictPath (funExt₂ λ c p → FCC⊤.𝟙extensionality)

    ext-⊆-pres-terminal : preservesTerminal FREE-1,×.C (PRESHEAF FREE-1,×.C _)
      (extension ∘F ⊆)
    ext-⊆-pres-terminal =
      preserveOnePreservesAll FREE-1,×.C (PRESHEAF FREE-1,×.C _)
        (extension ∘F ⊆) FCC⊤
      λ P → theHom P , unique P
      where
      theHom : ∀ P → PshHomStrict P ((extension ∘F ⊆) ⟅ FCC⊤ .fst ⟆)
      theHom P .N-ob c _ = tt*
      theHom P .N-hom c c' f p' p e = refl
      unique : ∀ P → (f : PshHomStrict P ((extension ∘F ⊆) ⟅ FCC⊤ .fst ⟆))
        → theHom P ≡ f
      unique P f = makePshHomStrictPath (funExt₂ λ c p → refl)

  ⊆-Faithful : isFaithful ⊆
  ⊆-Faithful =
    isFaithful-GF→isFaithful-F ⊆ extension
      (isFaithful≅ (symNatIso YO≅ext⊆) isFaithfulYOStrict)

  private
    nerve-pres-bp :
      preservesProvidedBinProducts (nerve ⊆)
       (FREE-1,×,⇒.CC .CartesianCategory.bp)
    nerve-pres-bp =
      RightAdjointProf-pres-bp ⊆ (FREE-1,×,⇒.CC .CartesianCategory.bp)

  S : Section (nerve ⊆) (GENELT (PresheafCategory FREE-1,×.C ℓ))
  S = FCCC.elimLocalComma B ×⇒Q (𝓟-CC FREE-1,×.C ℓ-zero) Id
    (nerve ⊆ , nerve-pres-bp)
    IdentityAdjunction (Pullbacks𝓟 FREE-1,×.C _)
      (SliceExponentials𝓟 FREE-1,×.C ℓ-zero)
    (SliceExponentials→DependentProducts _ (Pullbacks𝓟 FREE-1,×.C _)
      (SliceExponentials𝓟 FREE-1,×.C ℓ-zero))
    (λ o → ImageOb ⊆ (FCC.↑ o)) λ e → ImageHom ⊆ (FCC.gen e)

  imageElement : (o Γ : FCC.Ob B) (g : FREE-1,×.C [ Γ , o ])
    → fiber (S .F-obᴰ (⊆ ⟅ o ⟆) .snd .N-ob Γ) (⊆ ⟪ g ⟫)
  imageElement (FCC.↑ x) Γ g = g , refl
  imageElement FCC.⊤ Γ g = ⊆ ⟪ g ⟫ , refl
  imageElement (l FCC.× r) Γ g =
    ( ( ((imageElement l Γ g₁ .fst , ⊆ ⟪ g ⟫) , imageElement l Γ g₁ .snd)
      , ((imageElement r Γ g₂ .fst , ⊆ ⟪ g ⟫) , imageElement r Γ g₂ .snd))
    , refl)
    , refl
    where
    g₁ = g FREE-1,×.⋆ FCC.π₁
    g₂ = g FREE-1,×.⋆ FCC.π₂

  private
    RetrTy : FCC.Ob B → Type _
    RetrTy y =
      ∀ x → (f : FREE-1,×,⇒.C [ ⊆ ⟅ x ⟆ , ⊆ ⟅ y ⟆ ]) →
        Σ[ g ∈ FREE-1,×.C [ x , y ] ] ⊆ ⟪ g ⟫ ≡ f

    RetrTyCCᴰ : CartesianCategoryᴰ FREE-1,× _ _
    RetrTyCCᴰ = CartesianPropertyOver RetrTy
      retr⊤
      (retr× _ _)
      where
        retr⊤ : RetrTy FREE-1,×.𝟙ue.vertex
        retr⊤ o f = FCC.! , sym (FCCC.!η f)
        retr× : (A B : FREE-1,×.ob) → RetrTy A → RetrTy B
          → RetrTy (FREE-1,×.×ue.vertex A B)
        retr× A B fullA fullB o f =
          FCC.⟨_,_⟩ (fullAf1 .fst) (fullBf2 .fst)
          , cong₂ FCCC.⟨_,_⟩ (fullAf1 .snd) (fullBf2 .snd) ∙ sym (FCCC.×η f)
          where
            fullAf1 = fullA o (f FREE-1,×,⇒.⋆ FCCC.π₁)
            fullBf2 = fullB o (f FREE-1,×,⇒.⋆ FCCC.π₂)

    fullSection : GlobalSection (PropertyOver FREE-1,×.C RetrTy)
    fullSection = FCC.elim B ×Q RetrTyCCᴰ baseFullness (λ _ → tt)
      where
      baseFullness : ∀ y → RetrTy (FCC.↑ y)
      baseFullness y o f = imagePreimage ⊆ (S .F-homᴰ f)
        ( imageElement o o FREE-1,×.id .fst
        , imageElement o o FREE-1,×.id .snd ∙ ⊆ .F-id)

  ⊆-Full : isFull ⊆
  ⊆-Full x y f = ∣ (fullSection .F-obᴰ y x f) ∣₁

  ⊆-FullyFaithful : isFullyFaithful ⊆
  ⊆-FullyFaithful = isFull+Faithful→isFullyFaithful {F = ⊆} ⊆-Full ⊆-Faithful
