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
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.Exponential
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.UniversalQuantifier
open import Cubical.Categories.Displayed.Instances.ChangeOfObjects.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Base
  using (×LRⱽPshᴰ-β₁ⱽ ; ×LRⱽPshᴰ-β₂ⱽ)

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

  reflectRepresentableⱽ : {Pⱽ : Presheafⱽ x Cᴰ ℓP}
    {Qⱽ : Presheafⱽ x Dᴰ ℓQ} (repr : Representableⱽ Cᴰ x Pⱽ)
    (a : Categoryᴰ.ob[_] Dᴰ x) → CatIsoⱽ Cᴰ (G .F-obᴰ a) (repr .fst)
    → PshIso (reindPsh (G /Fⱽ idPshHom) Pⱽ) Qⱽ
    → Representableⱽ Dᴰ x Qⱽ
  reflectRepresentableⱽ repr a i =
    restrictRepresentableⱽ repr a (reindPshIso _ (CatIsoⱽ→PshIsoⱽ i))

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  ⦃ cr : ChosenReind Cᴰ ⦄ {Dᴰ : Categoryᴰ C ℓDᴰ ℓDᴰ'}
  (G : Functorⱽ Dᴰ Cᴰ) {x : Category.ob C}
  {a : Categoryᴰ.ob[_] Dᴰ x} {r : Categoryᴰ.ob[_] Cᴰ x} where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    module Dᴰ = Categoryᴰ Dᴰ
    module CR = ChosenReindNotation Cᴰ

  module _ (ε : Cᴰ.Hom[ C.id ][ G .F-obᴰ a , r ])
    (lift : ∀ {Γ} {b : Dᴰ.ob[ Γ ]} {g : C [ Γ , x ]}
      → Cᴰ.Hom[ g ][ G .F-obᴰ b , r ] → Cᴰ.Hom[ g ][ G .F-obᴰ b , G .F-obᴰ a ])
    (sec : ∀ {Γ} {b : Dᴰ.ob[ Γ ]} {g : C [ Γ , x ]}
      (h : Cᴰ.Hom[ g ][ G .F-obᴰ b , r ]) → lift h CR.⋆ᴰⱽ ε ≡ h)
    (ret : ∀ {Γ} {b : Dᴰ.ob[ Γ ]} {g : C [ Γ , x ]}
      (h : Cᴰ.Hom[ g ][ G .F-obᴰ b , G .F-obᴰ a ]) → lift (h CR.⋆ᴰⱽ ε) ≡ h)
    where
    CoreflectionPshIsoⱽ :
      PshIso (reindPsh (G /Fⱽ idPshHom) (Cᴰ [-][-, G .F-obᴰ a ]))
        (reindPsh (G /Fⱽ idPshHom) (Cᴰ [-][-, r ]))
    CoreflectionPshIsoⱽ =
      Isos→PshIso (λ _ → iso (CR._⋆ᴰⱽ ε) lift sec ret) λ _ _ _ _ →
        Cᴰ.rectifyOut $
        CR.reind-∫≡ _ _
        ∙ Cᴰ.⟨ Cᴰ.reind-filler⁻ _ ⟩⋆⟨ refl ⟩
        ∙ Cᴰ.⋆Assoc _ _ _
        ∙ Cᴰ.⟨ refl ⟩⋆⟨ sym (CR.reind-∫≡ _ _) ⟩
        ∙ Cᴰ.reind-filler _

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ')
  {X : Category.ob C → Type ℓX} (F : ∀ {c} → X c → Categoryᴰ.ob[_] Cᴰ c)
  ⦃ cr : ChosenReind Cᴰ ⦄ where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    module Cᴰ^op = Fibers (Cᴰ ^opᴰ)
    module CR = ChosenReindNotation Cᴰ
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

    module _ (ol : CartesianLift (Cᴰ ^opᴰ) f (F p)) (f!p : X y)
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
        restrictRepresentableⱽ (πᴰ^op Cᴰ F)
          (λ _ → Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind^op≡)
          ol f!p
          (CoreflectionPshIsoⱽ (πᴰ^op Cᴰ F) η lift sec ret)
          (Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind^op≡)

  private
    G : ∀ {x} → Functor (D / (C [-, x ])) (Cᴰ / (C [-, x ]))
    G = πᴰ Cᴰ F /Fⱽ idPshHom

    ff : ∀ {x} (a : X x) → PshIsoⱽ (D [-][-, a ])
      (reindPsh (G {x}) (Cᴰ [-][-, F a ]))
    ff _ = Isos→PshIso (λ _ → idIso) λ _ _ _ _ → reind≡

    precompIso : ∀ {x y} {f : C [ x , y ]} {a b : Cᴰ.ob[ x ]}
      {c : Cᴰ.ob[ y ]} → CatIsoⱽ Cᴰ a b
      → Iso (Cᴰ.Hom[ f ][ b , c ]) (Cᴰ.Hom[ f ][ a , c ])
    precompIso i .fun h = i .fst CR.⋆ⱽᴰ h
    precompIso i .inv h = i .snd .invᴰ CR.⋆ⱽᴰ h
    precompIso i .sec h = Cᴰ.rectifyOut $
      CR.reind-∫≡ _ _
      ∙ Cᴰ.⟨ refl ⟩⋆⟨ CR.reind-∫≡ _ _ ⟩
      ∙ sym (Cᴰ.⋆Assoc _ _ _)
      ∙ Cᴰ.⟨ Cᴰ.≡in (i .snd .retᴰ) ⟩⋆⟨ refl ⟩
      ∙ Cᴰ.⋆IdL _
    precompIso i .ret h = Cᴰ.rectifyOut $
      CR.reind-∫≡ _ _
      ∙ Cᴰ.⟨ refl ⟩⋆⟨ CR.reind-∫≡ _ _ ⟩
      ∙ sym (Cᴰ.⋆Assoc _ _ _)
      ∙ Cᴰ.⟨ Cᴰ.≡in (i .snd .secᴰ) ⟩⋆⟨ refl ⟩
      ∙ Cᴰ.⋆IdL _

  module _ {x : C.ob} {a : X x} (lr : isLRⱽObᴰ Cᴰ (F a))
    (v : ∀ {Γ} → X Γ → C [ Γ , x ] → X Γ)
    (i : ∀ {Γ} (c : X Γ) (k : C [ Γ , x ])
      → CatIsoⱽ Cᴰ (F (v c k)) (lr (F c) k .fst)) where
    LRⱽChangeOfObjects : isLRⱽObᴰ D a
    LRⱽChangeOfObjects c k =
      reflectRepresentableⱽ (πᴰ Cᴰ F) ff (lr (F c) k) (v c k) (i c k)
        (Isos→PshIso (λ _ → idIso) λ _ _ _ _ → ΣPathP (reind≡ , reind≡))

    private
      module LRC = LRⱽPresheafᴰNotation Cᴰ (LRⱽObᴰ→LRⱽ Cᴰ (F a , lr))
      module Pa = PresheafᴰNotation Cᴰ (C [-, x ]) (Cᴰ [-][-, F a ])

      ×C = ×LRⱽPshᴰ (LRⱽObᴰ→LRⱽ Cᴰ (F a , lr))
      ×D = ×LRⱽPshᴰ (LRⱽObᴰ→LRⱽ D (a , LRⱽChangeOfObjects))

      module _ {Δ Γ} {d : X Δ} {c : X Γ} {k' : C [ Δ , x ]}
        {k : C [ Γ , x ]}
        (f : (D / (C [-, x ])) [ (Δ , d , k') , (Γ , c , k) ]) where
        private
          C⟪f⟫ = ×C .Functor.F-hom (G .Functor.F-hom f) .snd .fst
          D⟪f⟫ = ×D .Functor.F-hom f .snd .fst
          i₀ = i d k' .fst
          i₁ = i c k .fst

          π₁i : (i₀ Cᴰ.⋆ᴰ LRC.π₁ⱽ) Cᴰ.∫≡ ((Cᴰ.idᴰ CR.⋆ᴰⱽ i₀) LRC.⋆π₁ⱽ)
          π₁i = sym (LRC.⋆π₁ⱽ-natural i₀ Cᴰ.idᴰ)
            ∙ LRC.⟨ Cᴰ.⋆IdR _ ∙ sym (Cᴰ.⋆IdL _) ∙ sym (CR.reind-∫≡ _ _) ⟩⋆π₁ⱽ

          π₂i : (i₀ Pa.⋆ᴰ LRC.π₂ⱽ) Pa.∫≡ ((Cᴰ.idᴰ CR.⋆ᴰⱽ i₀) LRC.⋆π₂ⱽ)
          π₂i = sym (LRC.⋆π₂ⱽ-natural i₀ Cᴰ.idᴰ)
            ∙ LRC.⟨ Cᴰ.⋆IdR _ ∙ sym (Cᴰ.⋆IdL _) ∙ sym (CR.reind-∫≡ _ _) ⟩⋆π₂ⱽ

        square : (i₀ Cᴰ.⋆ᴰ C⟪f⟫) Cᴰ.∫≡ (D⟪f⟫ Cᴰ.⋆ᴰ i₁)
        square = LRC.extensionalityᴰ
          ( LRC.⋆π₁ⱽ-natural i₀ C⟪f⟫
          ∙ Cᴰ.⟨ refl ⟩⋆⟨ ×LRⱽPshᴰ-β₁ⱽ (F a) lr (G .Functor.F-hom f) ⟩
          ∙ sym (Cᴰ.⋆Assoc _ _ _)
          ∙ Cᴰ.⟨ π₁i ⟩⋆⟨ refl ⟩
          ∙ sym (×LRⱽPshᴰ-β₁ⱽ a LRⱽChangeOfObjects f)
          ∙ LRC.⟨ CR.reind-∫≡ _ _ ⟩⋆π₁ⱽ)
          ( LRC.⋆π₂ⱽ-natural i₀ C⟪f⟫
          ∙ Pa.⟨ refl ⟩⋆⟨ ×LRⱽPshᴰ-β₂ⱽ (F a) lr (G .Functor.F-hom f) ⟩
          ∙ π₂i
          ∙ sym (×LRⱽPshᴰ-β₂ⱽ a LRⱽChangeOfObjects f)
          ∙ LRC.⟨ CR.reind-∫≡ _ _ ⟩⋆π₂ⱽ)

    module _ {b : X x} (exp : Exponentialⱽ Cᴰ (F a , lr) (F b)) (e : X x)
      (j : CatIsoⱽ Cᴰ (F e) (exp .fst)) where
      ExponentialⱽChangeOfObjects : Exponentialⱽ D (a , LRⱽChangeOfObjects) b
      ExponentialⱽChangeOfObjects =
        reflectRepresentableⱽ (πᴰ Cᴰ F) ff exp e j
          (Isos→PshIso (λ (Γ , c , k) → precompIso (i c k)) λ _ _ f h →
            Cᴰ.rectifyOut $
            CR.reind-∫≡ _ _
            ∙ Cᴰ.⟨ refl ⟩⋆⟨ Cᴰ.reind-filler⁻ _ ⟩
            ∙ sym (Cᴰ.⋆Assoc _ _ _)
            ∙ Cᴰ.⟨ square f ⟩⋆⟨ refl ⟩
            ∙ Cᴰ.⋆Assoc _ _ _
            ∙ Cᴰ.⟨ refl ⟩⋆⟨ sym (CR.reind-∫≡ _ _) ⟩
            ∙ Cᴰ.reind-filler _)

  module _ {A : C.ob} (-×A : BinProductsWith C A)
    (π* : ∀ Γ → Quadrable Cᴰ (BinProductsWithNotation.π₁ -×A {b = Γ}))
    (w : ∀ {Γ} → X Γ → X (BinProductsWithNotation._×a -×A Γ))
    (j : ∀ {Γ} (c : X Γ) → CatIsoⱽ Cᴰ (F (w c)) (π* Γ (F c) .fst)) where
    private
      module -×A = BinProductsWithNotation -×A

    QuadrableChangeOfObjects : ∀ Γ → Quadrable D (-×A.π₁ {b = Γ})
    QuadrableChangeOfObjects Γ c =
      CartesianLiftChangeOfObjects -×A.π₁ (π* Γ (F c)) (w c) (j c)

    private
      wkC = wkA Cᴰ A -×A π*
      wkD = wkA D A -×A QuadrableChangeOfObjects

      module _ {Γ Δ₀ Δ} {d : X Δ₀} {c : X Δ} {γ₀ : C [ Δ₀ , Γ ]}
        {γ : C [ Δ , Γ ]}
        (f : (D / (C [-, Γ ])) [ (Δ₀ , d , γ₀) , (Δ , c , γ) ]) where
        private
          module Ld = CartesianLiftNotation Cᴰ (π* Δ₀ (F d))
          module Lc = CartesianLiftNotation Cᴰ (π* Δ (F c))
          module LDd = CartesianLiftNotation D (QuadrableChangeOfObjects Δ₀ d)
          module LDc = CartesianLiftNotation D (QuadrableChangeOfObjects Δ c)
          C⟪f⟫ = wkC Γ .Functor.F-hom (G .Functor.F-hom f) .snd .fst
          D⟪f⟫ = wkD Γ .Functor.F-hom f .snd .fst
          j₀ = j d .fst
          j₁ = j c .fst

          πj : (j₀ Cᴰ.⋆ᴰ Ld.πⱽ) Cᴰ.∫≡ LDd.πⱽ
          πj = sym (Ld.⋆πⱽ≡⋆ᴰπⱽ j₀)
            ∙ Ld.⟨ sym (Cᴰ.⋆IdL _) ∙ sym (CR.reind-∫≡ _ _) ⟩⋆πⱽ

        wkSquare : (j₀ Cᴰ.⋆ᴰ C⟪f⟫) Cᴰ.∫≡ (D⟪f⟫ Cᴰ.⋆ᴰ j₁)
        wkSquare = Lc.extensionalityᴰ (C.⋆IdL _ ∙ sym (C.⋆IdR _))
          ( Lc.⋆πⱽ≡⋆ᴰπⱽ _
          ∙ Cᴰ.⋆Assoc _ _ _
          ∙ Cᴰ.⟨ refl ⟩⋆⟨ Lc.βᴰ' _ ∙ Cᴰ.reind-filler⁻ _ ⟩
          ∙ sym (Cᴰ.⋆Assoc _ _ _)
          ∙ Cᴰ.⟨ πj ⟩⋆⟨ refl ⟩
          ∙ Cᴰ.reind-filler _
          ∙ sym (LDc.βᴰ' _)
          ∙ sym (LDc.⋆πⱽ≡⋆ᴰπⱽ _)
          ∙ Lc.⟨ CR.reind-∫≡ _ _ ⟩⋆πⱽ)

    module _ {Γ} {Aᴰ : X (Γ -×A.×a)}
      (∀C : UniversalQuantifier Cᴰ A -×A π* (F Aᴰ)) (e : X Γ)
      (k : CatIsoⱽ Cᴰ (F e) (∀C .fst)) where
      UniversalQuantifierChangeOfObjects :
        UniversalQuantifier D A -×A QuadrableChangeOfObjects Aᴰ
      UniversalQuantifierChangeOfObjects =
        reflectRepresentableⱽ (πᴰ Cᴰ F) ff ∀C e k
          (Isos→PshIso (λ (Δ , c , γ) → precompIso (j c)) λ _ _ f h →
            Cᴰ.rectifyOut $
            CR.reind-∫≡ _ _
            ∙ Cᴰ.⟨ refl ⟩⋆⟨ Cᴰ.reind-filler⁻ _ ⟩
            ∙ sym (Cᴰ.⋆Assoc _ _ _)
            ∙ Cᴰ.⟨ wkSquare f ⟩⋆⟨ refl ⟩
            ∙ Cᴰ.⋆Assoc _ _ _
            ∙ Cᴰ.⟨ refl ⟩⋆⟨ sym (CR.reind-∫≡ _ _) ⟩
            ∙ Cᴰ.reind-filler _)
