module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Function.Basic

/-! # Changing one endpoint choice -/

public section

namespace UWCommons.KleeMinty.DeformedCube

variable {n : ℕ}

/-- Flip the choice at `i` and leave every other choice as it was. -/
abbrev flipChoice (a : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update a i (!a i)

@[simp] theorem flipChoice_same (a : Fin n → Bool) (i : Fin n) : flipChoice a i i = !a i :=
  Function.update_self i (!a i) a

@[simp] theorem flipChoice_of_ne (a : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flipChoice a i j = a j :=
  Function.update_of_ne h (!a i) a

end UWCommons.KleeMinty.DeformedCube
