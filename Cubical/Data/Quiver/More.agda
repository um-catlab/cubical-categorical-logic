module Cubical.Data.Quiver.More where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Quiver.Base

private
  variable
    ℓA ℓB ℓ : Level

mapQuiverOver : {A : Type ℓA} {B : Type ℓB} → (A → B) → QuiverOver A ℓ
  → QuiverOver B ℓ
mapQuiverOver f Q .QuiverOver.mor = QuiverOver.mor Q
mapQuiverOver f Q .QuiverOver.dom e = f (QuiverOver.dom Q e)
mapQuiverOver f Q .QuiverOver.cod e = f (QuiverOver.cod Q e)
