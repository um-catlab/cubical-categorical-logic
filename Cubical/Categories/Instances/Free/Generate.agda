module Cubical.Categories.Instances.Free.Generate where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false; not; if_then_else_)
open import Cubical.Data.List.Base using
  (List; []; _∷_; _++_; map; length; drop)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_)
open import Cubical.Data.Sigma.Base using (_×_; _,_; snd)
open import Cubical.Data.Quiver.Base using (QuiverOver)
open import Agda.Builtin.Nat using (_==_; _<_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.String using (primStringEquality)
open import Cubical.Reflection.Term using (baseName)
import Agda.Builtin.Reflection as R
open R using (Name; Term; TC; Arg; arg; abs; returnTC; quantity-ω)
open import Cubical.Reflection.Base using (_>>=_; _>>_; v; varg)
open import Cubical.Reflection.More using (mapTC; forTC; typeErrorStr)
open import Cubical.Reflection.HITDecl
  using (Tele; splitPi; piTel; closeTel; parPats; module Rewrite; appArgs;
    truncTy; zipL; hω; ctorsOf)

private
  record Field : Type where
    constructor field'
    field
      name : Name
      pars : ℕ
      body : Term

  fieldsOf : List Name → TC (List Field)
  fieldsOf [] = returnTC []
  fieldsOf (r ∷ rs) = do
    ty ← R.getType r
    R.record-type _ fs ← R.getDefinition r
      where _ → typeErrorStr "expected a record of constructors"
    let p = length (piTel ty)
    here ← mapTC (λ { (arg _ f) → R.getType f >>= λ fty →
      R.withReduceDefs (false , quote _≡_ ∷ []) (R.normalise fty) >>= λ fty →
      returnTC (field' f p (snd (splitPi (suc p) fty))) }) fs
    rest ← fieldsOf rs
    returnTC (here ++ rest)

  makesOb : Field → Bool
  makesOb (field' _ p b) = go 0 b
    where
    go : ℕ → Term → Bool
    go k (R.pi _ (abs _ t)) = go (suc k) t
    go k (R.var i _) = i == k + p ∸ 1
    go k _ = false

  filterL : (Field → Bool) → List Field → List Field
  filterL P [] = []
  filterL P (f ∷ fs) = if P f then f ∷ filterL P fs else filterL P fs

  Lookup = Name → Maybe (ℕ × Bool × Name)

  lookupIn : List (Field × Bool × Name) → Lookup
  lookupIn [] _ = nothing
  lookupIn ((field' f p _ , b , c) ∷ fs) g with R.primQNameEquality f g
  ... | true = just (p , b , c)
  ... | false = lookupIn fs g

  module _ (Ob Hom : Name) (m : ℕ) (lookup : Lookup) where
    par : ℕ → ℕ → Term
    par k d = v (k + m ∸ 1 ∸ d)

    dataArgs : ℕ → List (Arg Term)
    dataArgs k =
      hω (par k 0) ∷ varg (par k 1)
        ∷ (if m == 3 then varg (par k 2) ∷ [] else [])

    obAt : ℕ → Term
    obAt k = R.def Ob (hω (par k 0) ∷ varg (par k 1) ∷ [])

    constructorType : ℕ → Term → Term
    constructorType p = Rewrite.go onVar onDef 0
      where
      param : ℕ → ℕ → Term
      param k 0 = par k 0
      param k 1 = obAt k
      param k 2 = R.def Hom (dataArgs k)
      param k _ = R.unknown
      onVar : ℕ → ℕ → List (Arg Term) → Term
      onVar k i as =
        if i < k then R.var i as else appArgs (param k (p ∸ (i ∸ k))) as
      onDef : ℕ → Name → List (Arg Term) → Term
      onDef k f as with lookup f
      ... | nothing = R.def f as
      ... | just (q , true , c) = R.con c (drop (suc q) as)
      ... | just (q , false , c) = R.def c (dataArgs k ++ drop (suc q) as)

  levelTy : Term
  levelTy = R.def (quote Level) []

  typeAt : Term → Term
  typeAt ℓ = R.agda-sort (R.set ℓ)

generateOb : List Name → Name → List Name → TC ⊤
generateOb rs Ob [] = typeErrorStr "generateOb: no constructor names"
generateOb rs Ob (up ∷ cs) = do
  fs ← fieldsOf rs
  let obs = filterL makesOb fs
      Δ : Tele
      Δ = ("ℓ" , hω levelTy) ∷ ("B" , varg (typeAt (v 0))) ∷ []
      upTy = R.pi (varg (v 0)) (abs "b" (R.def Ob (hω (v 2) ∷ varg (v 1) ∷ [])))
      ctor = λ (f , c) → c , quantity-ω ,
        constructorType Ob Ob 2 (λ _ → nothing) (Field.pars f) (Field.body f)
  R.declareData Ob 2 (closeTel Δ (typeAt (v 1)))
  R.defineData Ob ((up , quantity-ω , upTy) ∷ map ctor (zipL obs cs))

generateHom : List Name → Name → Name → List Name → TC ⊤
generateHom rs Ob Hom [] = typeErrorStr "generateHom: no constructor names"
generateHom rs Ob Hom (gen ∷ cs) = do
  fs ← fieldsOf rs
  obcs ← R.getDefinition Ob >>= λ where
    (R.data-type _ cs) → returnTC cs
    _ → returnTC []
  let obFs = filterL makesOb fs
      homFs = filterL (λ f → not (makesOb f)) fs
  helpers ← mapTC (λ f → R.freshName (baseName (Field.name f))) homFs
  let lookup =
        lookupIn (map (λ (f , c) → f , true , c) (zipL obFs (drop 1 obcs))
                     ++ map (λ (f , h) → f , false , h) (zipL homFs helpers))
      Δ : Tele
      Δ = ("ℓ" , hω levelTy) ∷ ("B" , varg (typeAt (v 0)))
        ∷ ("Q" , varg (R.def (quote QuiverOver)
             (hω (v 1) ∷ varg (R.def Ob (hω (v 1) ∷ varg (v 0) ∷ []))
               ∷ varg (v 1) ∷ []))) ∷ []
      sortTy = R.pi (varg (obB 0))
        (abs "A" (R.pi (varg (obB 1)) (abs "B" (typeAt (v 4)))))
      genTy = R.pi (varg (quiver (quote QuiverOver.mor) 0 []))
        (abs "e" (R.def Hom (hω (v 3) ∷ varg (v 2) ∷ varg (v 1)
          ∷ varg (quiver (quote QuiverOver.dom) 1 (varg (v 0) ∷ []))
          ∷ varg (quiver (quote QuiverOver.cod) 1 (varg (v 0) ∷ [])) ∷ [])))
      tys = map
        (λ f → constructorType Ob Hom 3 lookup (Field.pars f) (Field.body f))
          homFs
      names = zipL cs tys
  R.declareData Hom 3 (closeTel Δ sortTy)
  forTC (zipL helpers tys) λ (h , ty) → R.declareDef (varg h) (closeTel Δ ty)
  R.defineData Hom ((gen , quantity-ω , genTy)
    ∷ map (λ (c , ty) → c , quantity-ω , ty) names
    ++ map (λ c → c , quantity-ω , truncTy Hom Δ sortTy)
      (drop (length homFs) cs))
  forTC (zipL helpers cs) λ (h , c) →
    R.defineFun h (R.clause Δ (parPats Δ) (R.con c []) ∷ [])
  where
  obB : ℕ → Term
  obB k = R.def Ob (hω (v (k + 2)) ∷ varg (v (k + 1)) ∷ [])
  quiver : Name → ℕ → List (Arg Term) → Term
  quiver f k e =
    R.def f (hω (v (k + 2)) ∷ hω (obB k) ∷ hω (v (k + 2)) ∷ varg (v k) ∷ e)

macro
  constructorsOf : Name → Name → Term → TC ⊤
  constructorsOf Ob Hom hole = do
    ty ← R.inferType hole >>= R.normalise
    R.def r _ ← returnTC ty
      where _ → typeErrorStr "constructorsOf: the goal is not a record type"
    R.record-type c fs ← R.getDefinition r
      where _ → typeErrorStr "constructorsOf: the goal is not a record type"
    obs ← R.getDefinition Ob >>= λ where
      (R.data-type _ cs) → returnTC cs
      _ → returnTC []
    homs ← ctorsOf Hom
    args ← mapTC
      (λ { (arg i f) → named (obs ++ homs) f >>= λ k
        → returnTC (arg i (R.con k [])) }) fs
    R.unify hole (R.con c args)
    where
    named : List Name → Name → TC Name
    named [] f = typeErrorStr "constructorsOf: no constructor named as a field"
    named (k ∷ ks) f with primStringEquality (baseName k) (baseName f)
    ... | true = returnTC k
    ... | false = named ks f
