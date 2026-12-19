{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Presheaf.Uncurried.Eq.Conversion.CartesianV where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.Dependent
open import Cubical.Foundations.Equiv.Dependent.More
open import Cubical.Foundations.Structure
open import Cubical.Foundations.More hiding (_≡[_]_; rectify)
open import Cubical.Foundations.HLevels.More

open import Cubical.Data.Unit
open import Cubical.Data.Sigma
import Cubical.Data.Equality as Eq

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functors.More
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.NaturalTransformation.More
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.TotalCategory
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Constructions
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable hiding (Elements)
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.More

open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind
open import Cubical.Categories.Displayed.Section.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Functor.More
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.NaturalTransformation.More
open import Cubical.Categories.Displayed.BinProduct
open import Cubical.Categories.Displayed.Instances.Terminal as Unitᴰ
import Cubical.Categories.Displayed.Instances.Sets.Base as Setᴰ
open import Cubical.Categories.Displayed.Instances.BinProduct.More
open import Cubical.Categories.Displayed.Instances.Graph.Presheaf
open import Cubical.Categories.Displayed.Instances.Reindex.Eq.Base
open import Cubical.Categories.Displayed.Instances.Opposite

import Cubical.Categories.Displayed.Presheaf.Base as Curried
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Eq.Base

import Cubical.Categories.Displayed.Limits.CartesianV' as Path
import Cubical.Categories.Displayed.Presheaf.Uncurried.Base as Path
import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable as Path
import Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions as Path
import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration as Path
import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties as Path

open import Cubical.Categories.Displayed.Presheaf.Uncurried.Eq.Conversion.Base

private
  variable
    ℓ ℓ' ℓᴰ ℓᴰ' : Level
    ℓA ℓB ℓAᴰ ℓBᴰ : Level
    ℓC ℓC' ℓCᴰ ℓCᴰ' : Level
    ℓD ℓD' ℓDᴰ ℓDᴰ' : Level
    ℓE ℓE' ℓEᴰ ℓEᴰ' : Level
    ℓP ℓQ ℓR ℓPᴰ ℓPᴰ' ℓQᴰ ℓQᴰ' ℓRᴰ : Level


module _ {C : Category ℓC ℓC'} {P : Presheaf C ℓP} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module C = Category C
    module P = PresheafNotation P
    module Cᴰ = Fibers Cᴰ

  EqUnitⱽ≅PathUnitⱽ : Path.PshIsoⱽ
    (EqPresheafᴰ→PathPresheafᴰ P Cᴰ (UnitⱽPsh Cᴰ P)) Path.UnitPshᴰ
  EqUnitⱽ≅PathUnitⱽ = reindPsh-Unit (Path/→Eq/ P Cᴰ)

  -- reindPsh F (Pᴰ ×ⱽPsh Qᴰ) ≅ reindPsh F Pᴰ ×ⱽPsh reindPsh F Qᴰ
  Eq×ⱽ≅Path×ⱽ : ∀ {Pᴰ : Presheafᴰ P Cᴰ ℓPᴰ}{Qᴰ : Presheafᴰ P Cᴰ ℓQᴰ}
    → Path.PshIsoⱽ (EqPresheafᴰ→PathPresheafᴰ P Cᴰ (Pᴰ ×ⱽPsh Qᴰ))
                   (EqPresheafᴰ→PathPresheafᴰ P Cᴰ Pᴰ Path.×ⱽPsh EqPresheafᴰ→PathPresheafᴰ P Cᴰ Qᴰ)
  Eq×ⱽ≅Path×ⱽ = reindPsh× (Path/→Eq/ P Cᴰ) _ _

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
  fibrationNatIso : ∀ {Γ x} (⋆AssocC : ReprEqAssoc C) (f : C [ Γ , x ])
    → NatIso {C = Cᴰ Path./ (C [-, Γ ])}{D = Cᴰ / (C [-, x ])}
             (((Idᴰ /Fⱽ yoRecEq (C [-, x ]) (⋆AssocC x) f) ∘F Path/→Eq/ (C [-, Γ ]) Cᴰ))
             ((Path/→Eq/ (C [-, x ]) Cᴰ ∘F (Idᴰ Path./Fⱽ yoRec (C [-, x ]) f)))
  fibrationNatIso {Γ}{x} ⋆AssocC f = isosToNatIso
    (λ obPath/@(Δ , Δᴰ , g) → idCatIso)
    λ Θ3 Δ3 morPath@(δ , δᴰ , δg≡h) → Hom/≡ $ Cᴰ.⋆IdR _ ∙ sym (Cᴰ.⋆IdL _)

module _ {C : Category ℓC ℓC'} (⋆AssocC : ReprEqAssoc C)(Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module Cᴰ = Fibers Cᴰ
  EqTerminalⱽ→Terminalⱽ : ∀ {x} → Reprⱽ
      (UnitⱽPsh Cᴰ (C [-, x ]))
    → Path.Terminalⱽ (TransportReind Cᴰ) x
  EqTerminalⱽ→Terminalⱽ {x} termⱽ =
    EqReprⱽ→PathReprⱽ (UnitⱽPsh Cᴰ (C [-, x ])) termⱽ
    Path.◁PshIsoⱽ EqUnitⱽ≅PathUnitⱽ Cᴰ

  EqTerminalsⱽ→Terminalsⱽ : Terminalsⱽ Cᴰ → Path.Terminalsⱽ (TransportReind Cᴰ)
  EqTerminalsⱽ→Terminalsⱽ termsⱽ x = EqTerminalⱽ→Terminalⱽ (termsⱽ x)

  EqBinProductⱽ→BinProductⱽ : ∀ {x} {xᴰ yᴰ : Cᴰ.ob[ x ]} → Reprⱽ
      ((Cᴰ [-][-, xᴰ ]) ×ⱽPsh (Cᴰ [-][-, yᴰ ]))
    → Path.BinProductⱽ (TransportReind Cᴰ) xᴰ yᴰ
  EqBinProductⱽ→BinProductⱽ {xᴰ = xᴰ} {yᴰ = yᴰ} bpⱽ =
    EqReprⱽ→PathReprⱽ
      ((Cᴰ [-][-, xᴰ ]) ×ⱽPsh (Cᴰ [-][-, yᴰ ]))
      bpⱽ
    Path.◁PshIsoⱽ Eq×ⱽ≅Path×ⱽ Cᴰ
    Path.⋆PshIsoⱽ ×PshIso Representable≅ Representable≅

  EqBinProductⱽ→BinProductⱽ-π₁ : ∀ {x} {xᴰ yᴰ : Cᴰ.ob[ x ]}
    (bpⱽ : Reprⱽ ((Cᴰ [-][-, xᴰ ]) ×ⱽPsh (Cᴰ [-][-, yᴰ ])))
    → Path.BinProductⱽNotation.π₁ (TransportReind Cᴰ)
        (EqBinProductⱽ→BinProductⱽ bpⱽ)
      ≡ bpⱽ .snd .PshIsoEq.isos (x , bpⱽ .fst , Category.id C)
          .Iso.fun Cᴰ.idᴰ .fst
  EqBinProductⱽ→BinProductⱽ-π₁ bpⱽ = refl

  EqBinProductⱽ→BinProductⱽ-π₂ : ∀ {x} {xᴰ yᴰ : Cᴰ.ob[ x ]}
    (bpⱽ : Reprⱽ ((Cᴰ [-][-, xᴰ ]) ×ⱽPsh (Cᴰ [-][-, yᴰ ])))
    → Path.BinProductⱽNotation.π₂ (TransportReind Cᴰ)
        (EqBinProductⱽ→BinProductⱽ bpⱽ)
      ≡ bpⱽ .snd .PshIsoEq.isos (x , bpⱽ .fst , Category.id C)
          .Iso.fun Cᴰ.idᴰ .snd
  EqBinProductⱽ→BinProductⱽ-π₂ bpⱽ = refl

  EqBinProductsⱽ→BinProductsⱽ : BinProductsⱽ Cᴰ → Path.BinProductsⱽ
    (TransportReind Cᴰ)
  EqBinProductsⱽ→BinProductsⱽ bpⱽ xᴰ yᴰ =
    EqBinProductⱽ→BinProductⱽ (bpⱽ xᴰ yᴰ)

  EqCartesianLift→CartesianLift : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) Γ (f : C [ Γ , x ])
    → CartesianLift Cᴰ ⋆AssocC f xᴰ
    → Path.CartesianLift (TransportReind Cᴰ) f xᴰ
  EqCartesianLift→CartesianLift {x} xᴰ Γ f f*xᴰ = EqReprⱽ→PathReprⱽ _ f*xᴰ
    Path.◁PshIsoⱽ reindPsh-square (Path/→Eq/ (C [-, Γ ]) Cᴰ) (Idᴰ /Fⱽ yoRecEq (C [-, x ]) (⋆AssocC x) f) (Idᴰ Path./Fⱽ yoRec (C [-, x ]) f) (Path/→Eq/ (C [-, x ]) Cᴰ) (Cᴰ [-][-, xᴰ ]) (fibrationNatIso Cᴰ ⋆AssocC f)
    Path.⋆PshIsoⱽ reindPshIso (Idᴰ Path./Fⱽ yoRec (C [-, x ]) f) Representable≅

  EqCartesianLift→CartesianLift-πⱽ : ∀ {x} (xᴰ : Cᴰ.ob[ x ]) Γ
    (f : C [ Γ , x ]) (f*xᴰ : CartesianLift Cᴰ ⋆AssocC f xᴰ)
    → Path.CartesianLiftNotation.πⱽ (TransportReind Cᴰ)
        (EqCartesianLift→CartesianLift xᴰ Γ f f*xᴰ)
      ≡ f*xᴰ .snd .PshIsoEq.isos (Γ , f*xᴰ .fst , Category.id C)
          .Iso.fun Cᴰ.idᴰ
  EqCartesianLift→CartesianLift-πⱽ {x} xᴰ Γ f f*xᴰ = P.⋆IdL _
    where module P = PresheafNotation (Cᴰ [-][-, xᴰ ])

  EqFibration→Fibration : Fibration Cᴰ ⋆AssocC → Path.isFibration
    (TransportReind Cᴰ)
  EqFibration→Fibration isFib {x} xᴰ Γ f = EqCartesianLift→CartesianLift xᴰ Γ f (isFib f xᴰ)

  EqCCⱽ→CCⱽ : isCartesianⱽ ⋆AssocC Cᴰ → Path.CartesianCategoryⱽ C ℓCᴰ ℓCᴰ'
  EqCCⱽ→CCⱽ cartⱽCᴰ .Path.CartesianCategoryⱽ.chosenReindCᴰ = TransportReind Cᴰ
  EqCCⱽ→CCⱽ cartⱽCᴰ .Path.CartesianCategoryⱽ.termⱽ = EqTerminalsⱽ→Terminalsⱽ (cartⱽCᴰ .fst)
  EqCCⱽ→CCⱽ cartⱽCᴰ .Path.CartesianCategoryⱽ.bpⱽ xᴰ yᴰ =
    EqBinProductsⱽ→BinProductsⱽ (cartⱽCᴰ .snd .fst) xᴰ yᴰ
  EqCCⱽ→CCⱽ cartⱽCᴰ .Path.CartesianCategoryⱽ.cartesianLifts {x = x} xᴰ Γ f =
    EqFibration→Fibration (cartⱽCᴰ .snd .snd) xᴰ Γ f

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  TransportReind^op→ChosenReind^op : ∀ {x} {Pⱽ : Path.Presheafⱽ x (Cᴰ ^opᴰ) ℓP}
    → Path.Representableⱽ (TransportReind (Cᴰ ^opᴰ)) x Pⱽ
    → Path.Representableⱽ (ChosenReind^op (TransportReind Cᴰ)) x Pⱽ
  TransportReind^op→ChosenReind^op repr .fst = repr .fst
  TransportReind^op→ChosenReind^op repr .snd =
    pshiso
      (pshhom (λ c → repr .snd .PshIso.trans .PshHom.N-ob c)
        (λ c c' g p → repr .snd .PshIso.trans .PshHom.N-hom c c' g p))
      (repr .snd .PshIso.nIso)

  BinProductⱽTransportReind^op→ChosenReind^op : ∀ {x}
    {xᴰ yᴰ : Categoryᴰ.ob[_] Cᴰ x}
    → Path.BinProductⱽ (TransportReind (Cᴰ ^opᴰ)) xᴰ yᴰ
    → Path.BinProductⱽ (ChosenReind^op (TransportReind Cᴰ)) xᴰ yᴰ
  BinProductⱽTransportReind^op→ChosenReind^op bp .fst = bp .fst
  BinProductⱽTransportReind^op→ChosenReind^op bp .snd =
    pshiso
      (pshhom (λ c → bp .snd .PshIso.trans .PshHom.N-ob c)
        (λ c c' g p → bp .snd .PshIso.trans .PshHom.N-hom c c' g p))
      (bp .snd .PshIso.nIso)

  CartesianLiftTransportReind^op→ChosenReind^op :
    ∀ {x y} {f : (C ^op) [ x , y ]} {yᴰ : Categoryᴰ.ob[_] Cᴰ y}
    → Path.CartesianLift (TransportReind (Cᴰ ^opᴰ)) f yᴰ
    → Path.CartesianLift (ChosenReind^op (TransportReind Cᴰ)) f yᴰ
  CartesianLiftTransportReind^op→ChosenReind^op l .fst = l .fst
  CartesianLiftTransportReind^op→ChosenReind^op l .snd =
    pshiso
      (pshhom (λ c → l .snd .PshIso.trans .PshHom.N-ob c)
        (λ c c' g p → l .snd .PshIso.trans .PshHom.N-hom c c' g p))
      (l .snd .PshIso.nIso)

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  (Cᴰᴰ : Categoryᴰ (∫C Cᴰ) ℓDᴰ ℓDᴰ') where
  CartesianLiftTransportReind^opᴰᴰ→ChosenReind^opᴰᴰ :
    ∀ {x y} {f : ∫C (Cᴰ ^opᴰ) [ x , y ]} {yᴰ : Categoryᴰ.ob[_] Cᴰᴰ y}
    → Path.CartesianLift (TransportReind (Cᴰᴰ ^opᴰᴰ)) f yᴰ
    → Path.CartesianLift (ChosenReind^opᴰᴰ (TransportReind Cᴰᴰ)) f yᴰ
  CartesianLiftTransportReind^opᴰᴰ→ChosenReind^opᴰᴰ l .fst = l .fst
  CartesianLiftTransportReind^opᴰᴰ→ChosenReind^opᴰᴰ l .snd =
    pshiso
      (pshhom (λ c → l .snd .PshIso.trans .PshHom.N-ob c)
        (λ c c' g p → l .snd .PshIso.trans .PshHom.N-hom c c' g p))
      (l .snd .PshIso.nIso)
