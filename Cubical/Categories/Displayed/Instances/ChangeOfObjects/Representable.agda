{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.ChangeOfObjects.Representable
  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Presheaf.Constructions.Unit
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects.Base

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' ℓDᴰ ℓDᴰ' ℓX ℓP ℓQ : Level

open Iso
open isIsoᴰ
open Functorᴰ

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  ⦃ cr : ChosenReind Cᴰ ⦄ {x : Category.ob C}
  {aᴰ bᴰ : Categoryᴰ.ob[_] Cᴰ x} (i : CatIsoⱽ Cᴰ aᴰ bᴰ) where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    module CR = ChosenReindNotation Cᴰ

    isos : ∀ ((Γ , Γᴰ , f) : (Cᴰ / (C [-, x ])) .Category.ob)
      → Iso (Cᴰ.Hom[ f ][ Γᴰ , aᴰ ]) (Cᴰ.Hom[ f ][ Γᴰ , bᴰ ])
    isos _ .fun h = h CR.⋆ᴰⱽ i .fst
    isos _ .inv h = h CR.⋆ᴰⱽ i .snd .invᴰ
    isos _ .sec h = Cᴰ.rectifyOut $
      CR.reind-∫≡ _ _
      ∙ Cᴰ.⟨ CR.reind-∫≡ _ _ ⟩⋆⟨ refl ⟩
      ∙ Cᴰ.⋆Assoc _ _ _
      ∙ Cᴰ.⟨ refl ⟩⋆⟨ Cᴰ.≡in (i .snd .secᴰ) ⟩
      ∙ Cᴰ.⋆IdR _
    isos _ .ret h = Cᴰ.rectifyOut $
      CR.reind-∫≡ _ _
      ∙ Cᴰ.⟨ CR.reind-∫≡ _ _ ⟩⋆⟨ refl ⟩
      ∙ Cᴰ.⋆Assoc _ _ _
      ∙ Cᴰ.⟨ refl ⟩⋆⟨ Cᴰ.≡in (i .snd .retᴰ) ⟩
      ∙ Cᴰ.⋆IdR _

  CatIsoⱽ→PshIsoⱽ : PshIsoⱽ (Cᴰ [-][-, aᴰ ]) (Cᴰ [-][-, bᴰ ])
  CatIsoⱽ→PshIsoⱽ = Isos→PshIso isos λ _ _ _ _ → Cᴰ.rectifyOut $
    CR.reind-∫≡ _ _
    ∙ Cᴰ.⟨ Cᴰ.reind-filler⁻ _ ⟩⋆⟨ refl ⟩
    ∙ Cᴰ.⋆Assoc _ _ _
    ∙ Cᴰ.⟨ refl ⟩⋆⟨ sym (CR.reind-∫≡ _ _) ⟩
    ∙ Cᴰ.reind-filler _

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  ⦃ cr : ChosenReind Cᴰ ⦄ {Dᴰ : Categoryᴰ C ℓDᴰ ℓDᴰ'}
  (G : Functorⱽ Dᴰ Cᴰ) {x : Category.ob C}
  (ff : ∀ a → PshIsoⱽ (Dᴰ [-][-, a ])
    (reindPsh (G /Fⱽ idPshHom {P = C [-, x ]}) (Cᴰ [-][-, G .F-obᴰ a ])))
  where

  reflectRepresentableⱽ : {Pⱽ : Presheafⱽ x Cᴰ ℓP}
    {Qⱽ : Presheafⱽ x Dᴰ ℓQ} (repr : Representableⱽ Cᴰ x Pⱽ)
    (a : Categoryᴰ.ob[_] Dᴰ x) → CatIsoⱽ Cᴰ (G .F-obᴰ a) (repr .fst)
    → PshIso (reindPsh (G /Fⱽ idPshHom) Pⱽ) Qⱽ
    → Representableⱽ Dᴰ x Qⱽ
  reflectRepresentableⱽ repr a i α .fst = a
  reflectRepresentableⱽ repr a i α .snd =
    ff a
    ⋆PshIso reindPshIso _ (CatIsoⱽ→PshIsoⱽ i ⋆PshIso repr .snd)
    ⋆PshIso α

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ')
  {X : Category.ob C → Type ℓX} (F : ∀ {c} → X c → Categoryᴰ.ob[_] Cᴰ c)
  ⦃ cr : ChosenReind Cᴰ ⦄ where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    module Cᴰ^op = Fibers (Cᴰ ^opᴰ)
    D = ChangeOfObjectsᴰ Cᴰ F

    reind≡ : ∀ {y z} {f g : C [ y , z ]} {e e' : f ≡ g} {a b}
      {φ : Cᴰ.Hom[ f ][ a , b ]} → Cᴰ.reind e φ ≡ Cᴰ.reind e' φ
    reind≡ {φ = φ} = cong (λ p → Cᴰ.reind p φ) (C.isSetHom _ _ _ _)

    reind^op≡ : ∀ {y z} {f g : C [ z , y ]} {e e' : f ≡ g} {a b}
      {φ : Cᴰ^op.Hom[ f ][ a , b ]} → Cᴰ^op.reind e φ ≡ Cᴰ^op.reind e' φ
    reind^op≡ {φ = φ} = cong (λ p → Cᴰ^op.reind p φ) (C.isSetHom _ _ _ _)

  module _ {x : C.ob} where
    private
      reflect = reflectRepresentableⱽ (πᴰ Cᴰ F) {x = x}
        λ _ → Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind≡

      reflect^op = reflectRepresentableⱽ (πᴰ^op Cᴰ F) {x = x}
        λ _ → Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind^op≡

    TerminalⱽChangeOfObjects : (term : Terminalⱽ Cᴰ x)
      (a : X x) → CatIsoⱽ Cᴰ (F a) (term .fst) → Terminalⱽ D x
    TerminalⱽChangeOfObjects term a i =
      reflect term a i (reindPsh-Unit _)

    BinProductⱽChangeOfObjects : {a b : X x}
      (bp : BinProductⱽ Cᴰ (F a) (F b))
      (a×b : X x) → CatIsoⱽ Cᴰ (F a×b) (bp .fst) → BinProductⱽ D a b
    BinProductⱽChangeOfObjects bp a×b i =
      reflect bp a×b i
        (Isos→PshIso (λ _ → idIso) λ _ _ _ _ → ΣPathP (reind≡ , reind≡))

    InitialⱽChangeOfObjects : (init : Initialⱽ Cᴰ x)
      (a : X x) → CatIsoⱽ (Cᴰ ^opᴰ) (F a) (init .fst) → Initialⱽ D x
    InitialⱽChangeOfObjects init a i =
      reflect^op init a i (reindPsh-Unit _)

    BinCoProductⱽChangeOfObjects : {a b : X x}
      (bcp : BinCoProductⱽ Cᴰ (F a) (F b))
      (a+b : X x) → CatIsoⱽ (Cᴰ ^opᴰ) (F a+b) (bcp .fst)
      → BinCoProductⱽ D a b
    BinCoProductⱽChangeOfObjects bcp a+b i =
      reflect^op bcp a+b i
        (Isos→PshIso (λ _ → idIso) λ _ _ _ _ →
          ΣPathP (reind^op≡ , reind^op≡))

  module _ {x y : C.ob} (f : C [ y , x ]) {q : X x} where
    CartesianLiftChangeOfObjects : (cl : CartesianLift Cᴰ f (F q))
      (f*q : X y) → CatIsoⱽ Cᴰ (F f*q) (cl .fst) → CartesianLift D f q
    CartesianLiftChangeOfObjects cl f*q i =
      reflectRepresentableⱽ (πᴰ Cᴰ F)
        (λ _ → Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind≡)
        cl f*q i
        (Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind≡)

  module _ {x y : C.ob} (f : C [ x , y ]) {p : X x} where
    OpcartesianLiftChangeOfObjects : (ol : CartesianLift (Cᴰ ^opᴰ) f (F p))
      (f!p : X y) → CatIsoⱽ (Cᴰ ^opᴰ) (F f!p) (ol .fst)
      → CartesianLift (D ^opᴰ) f p
    OpcartesianLiftChangeOfObjects ol f!p i =
      reflectRepresentableⱽ (πᴰ^op Cᴰ F)
        (λ _ → Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind^op≡)
        ol f!p i
        (Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind^op≡)
