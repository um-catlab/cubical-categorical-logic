{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.ChangeOfObjects.Representable
  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Presheaf.Constructions.Unit
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects.Base

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' ℓDᴰ ℓDᴰ' ℓX ℓP ℓQ : Level

open Iso
open Functorᴰ

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {Dᴰ : Categoryᴰ C ℓDᴰ ℓDᴰ'}
  (G : Functorⱽ Dᴰ Cᴰ) {x : Category.ob C}
  (ff : ∀ a → PshIsoⱽ (Dᴰ [-][-, a ])
    (reindPsh (G /Fⱽ idPshHom {P = C [-, x ]}) (Cᴰ [-][-, G .F-obᴰ a ])))
  where

  restrictRepresentableⱽ : {Pⱽ : Presheafⱽ x Cᴰ ℓP}
    {Qⱽ : Presheafⱽ x Dᴰ ℓQ} (repr : Representableⱽ Cᴰ x Pⱽ)
    (a : Categoryᴰ.ob[_] Dᴰ x)
    → PshIso (reindPsh (G /Fⱽ idPshHom) (Cᴰ [-][-, G .F-obᴰ a ]))
        (reindPsh (G /Fⱽ idPshHom) (Cᴰ [-][-, repr .fst ]))
    → PshIso (reindPsh (G /Fⱽ idPshHom) Pⱽ) Qⱽ
    → Representableⱽ Dᴰ x Qⱽ
  restrictRepresentableⱽ repr a j α .fst = a
  restrictRepresentableⱽ repr a j α .snd = improvePshIso
    ( ff a
    ⋆PshIso j
    ⋆PshIso reindPshIso _ (repr .snd)
    ⋆PshIso α)
    ( (λ y p → α .PshIso.trans .PshHom.N-ob y
        (repr .snd .PshIso.trans .PshHom.N-ob _
          (j .PshIso.trans .PshHom.N-ob y
            (ff a .PshIso.trans .PshHom.N-ob y p))))
    , refl)
    ( (λ y q → ff a .PshIso.nIso y .fst
        (j .PshIso.nIso y .fst
          (repr .snd .PshIso.nIso _ .fst (α .PshIso.nIso y .fst q))))
    , refl)

module _ {C : Category ℓC ℓC'} (Cᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ')
  {Dᴰ : Categoryᴰ C ℓDᴰ ℓDᴰ'} where
  private
    module C = Category C
    module CR = ChosenReindNotation Cᴰ
    module Cᴰ = Fibers CR.Cᴰ
    module Dᴰ = Categoryᴰ Dᴰ

  module _ (G : Functorⱽ Dᴰ CR.Cᴰ) {x : Category.ob C}
    {a : Dᴰ.ob[ x ]} {r : Cᴰ.ob[ x ]} where

    module _ (ε : Cᴰ.Hom[ C.id ][ G .F-obᴰ a , r ])
      (lift : ∀ {Γ} {b : Dᴰ.ob[ Γ ]} {g : C [ Γ , x ]}
        → Cᴰ.Hom[ g ][ G .F-obᴰ b , r ]
        → Cᴰ.Hom[ g ][ G .F-obᴰ b , G .F-obᴰ a ])
      (sec : ∀ {Γ} {b : Dᴰ.ob[ Γ ]} {g : C [ Γ , x ]}
        (h : Cᴰ.Hom[ g ][ G .F-obᴰ b , r ]) → lift h CR.⋆ᴰⱽ ε ≡ h)
      (ret : ∀ {Γ} {b : Dᴰ.ob[ Γ ]} {g : C [ Γ , x ]}
        (h : Cᴰ.Hom[ g ][ G .F-obᴰ b , G .F-obᴰ a ]) → lift (h CR.⋆ᴰⱽ ε) ≡ h)
      where
      CoreflectionPshIsoⱽ :
        PshIso (reindPsh (G /Fⱽ idPshHom) (CR.Cᴰ [-][-, G .F-obᴰ a ]))
          (reindPsh (G /Fⱽ idPshHom) (CR.Cᴰ [-][-, r ]))
      CoreflectionPshIsoⱽ =
        Isos→PshIso (λ _ → iso (CR._⋆ᴰⱽ ε) lift sec ret) λ _ _ _ _ →
          Cᴰ.rectifyOut $
          CR.reind-∫≡ _ _
          ∙ Cᴰ.⟨ Cᴰ.reind-filler⁻ _ ⟩⋆⟨ refl ⟩
          ∙ Cᴰ.⋆Assoc _ _ _
          ∙ Cᴰ.⟨ refl ⟩⋆⟨ sym (CR.reind-∫≡ _ _) ⟩
          ∙ Cᴰ.reind-filler _

module _ {C : Category ℓC ℓC'} (Cᴰ : ChosenReindCategoryᴰ C ℓCᴰ ℓCᴰ')
  {X : Category.ob C → Type ℓX}
  (F : ∀ {c} → X c → Categoryᴰ.ob[_] (ChosenReindCategoryᴰ.Cᴰ Cᴰ) c) where
  private
    module C = Category C
    module CR = ChosenReindNotation Cᴰ
    module Cᴰ = Fibers CR.Cᴰ
    module Cᴰ^op = Fibers (CR.Cᴰ ^opᴰ)
    D = ChangeOfObjectsᴰ CR.Cᴰ F

    reind≡ : ∀ {y z} {f g : C [ y , z ]} {e e' : f ≡ g} {a b}
      {φ : Cᴰ.Hom[ f ][ a , b ]} → Cᴰ.reind e φ ≡ Cᴰ.reind e' φ
    reind≡ {φ = φ} = cong (λ p → Cᴰ.reind p φ) (C.isSetHom _ _ _ _)

    reind^op≡ : ∀ {y z} {f g : C [ z , y ]} {e e' : f ≡ g} {a b}
      {φ : Cᴰ^op.Hom[ f ][ a , b ]} → Cᴰ^op.reind e φ ≡ Cᴰ^op.reind e' φ
    reind^op≡ {φ = φ} = cong (λ p → Cᴰ^op.reind p φ) (C.isSetHom _ _ _ _)

  module _ {x : C.ob} where
    private
      restrict = restrictRepresentableⱽ (πᴰ CR.Cᴰ F) {x = x}
        λ _ → Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind≡

      restrict^op = restrictRepresentableⱽ (πᴰ^op CR.Cᴰ F) {x = x}
        λ _ → Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind^op≡

    TerminalⱽChangeOfObjects : (a : X x)
      → PshIsoⱽ (CR.Cᴰ [-][-, F a ]) UnitPshᴰ → Terminalⱽ D x
    TerminalⱽChangeOfObjects a α =
      restrict (F a , α) a idPshIso (reindPsh-Unit _)

    BinProductⱽChangeOfObjects : {a b : X x} (a×b : X x)
      → PshIsoⱽ (CR.Cᴰ [-][-, F a×b ])
          ((CR.Cᴰ [-][-, F a ]) ×ⱽPsh (CR.Cᴰ [-][-, F b ]))
      → BinProductⱽ D a b
    BinProductⱽChangeOfObjects a×b α =
      restrict (F a×b , α) a×b idPshIso
        (Isos→PshIso (λ _ → idIso) λ _ _ _ _ → ΣPathP (reind≡ , reind≡))

    InitialⱽChangeOfObjects : (a : X x)
      → PshIsoⱽ ((CR.Cᴰ ^opᴰ) [-][-, F a ]) UnitPshᴰ → Initialⱽ D x
    InitialⱽChangeOfObjects a α =
      restrict^op (F a , α) a idPshIso (reindPsh-Unit _)

    BinCoProductⱽChangeOfObjects : {a b : X x} (a+b : X x)
      → PshIsoⱽ ((CR.Cᴰ ^opᴰ) [-][-, F a+b ])
          (((CR.Cᴰ ^opᴰ) [-][-, F a ]) ×ⱽPsh ((CR.Cᴰ ^opᴰ) [-][-, F b ]))
      → BinCoProductⱽ D a b
    BinCoProductⱽChangeOfObjects a+b α =
      restrict^op (F a+b , α) a+b idPshIso
        (Isos→PshIso (λ _ → idIso) λ _ _ _ _ →
          ΣPathP (reind^op≡ , reind^op≡))

  module _ {x y : C.ob} (f : C [ y , x ]) {q : X x} where
    CartesianLiftChangeOfObjects : (f*q : X y)
      → PshIsoⱽ (CR.Cᴰ [-][-, F f*q ])
          (CartesianLiftPshSpec (C [-, _ ]) CR.Cᴰ (CR.Cᴰ [-][-, F q ]) f)
      → CartesianLift D f q
    CartesianLiftChangeOfObjects f*q α =
      restrictRepresentableⱽ (πᴰ CR.Cᴰ F)
        (λ _ → Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind≡)
        (F f*q , α) f*q idPshIso
        (Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind≡)

  module _ {x y : C.ob} (f : C [ x , y ]) {p : X x} where
    OpcartesianLiftChangeOfObjects : (f!p : X y)
      → PshIsoⱽ ((CR.Cᴰ ^opᴰ) [-][-, F f!p ])
          (CartesianLiftPshSpec ((C ^op) [-, _ ]) (CR.Cᴰ ^opᴰ)
            ((CR.Cᴰ ^opᴰ) [-][-, F p ]) f)
      → CartesianLift (D ^opᴰ) f p
    OpcartesianLiftChangeOfObjects f!p α =
      restrictRepresentableⱽ (πᴰ^op CR.Cᴰ F)
        (λ _ → Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind^op≡)
        (F f!p , α) f!p idPshIso
        (Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind^op≡)

    module _ (ol : CartesianLift (CR.Cᴰ ^opᴰ) f (F p)) (f!p : X y)
      (η : Cᴰ.Hom[ C.id ][ ol .fst , F f!p ])
      (lift : ∀ {Γ} {c : X Γ} {g : C [ y , Γ ]}
        → Cᴰ.Hom[ g ][ ol .fst , F c ] → Cᴰ.Hom[ g ][ F f!p , F c ])
      (sec : ∀ {Γ} {c : X Γ} {g : C [ y , Γ ]}
        (h : Cᴰ.Hom[ g ][ ol .fst , F c ]) → η CR.⋆ⱽᴰ lift h ≡ h)
      (ret : ∀ {Γ} {c : X Γ} {g : C [ y , Γ ]}
        (h : Cᴰ.Hom[ g ][ F f!p , F c ]) → lift (η CR.⋆ⱽᴰ h) ≡ h)
      where
      ReflectedOpcartesianLiftChangeOfObjects : CartesianLift (D ^opᴰ) f p
      ReflectedOpcartesianLiftChangeOfObjects =
        restrictRepresentableⱽ (πᴰ^op CR.Cᴰ F)
          (λ _ → Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind^op≡)
          ol f!p
          (CoreflectionPshIsoⱽ (ChosenReind^op Cᴰ) (πᴰ^op CR.Cᴰ F)
            η lift sec ret)
          (Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind^op≡)
