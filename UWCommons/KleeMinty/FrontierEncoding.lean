module

public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
import all CslibFrontier.Algorithms.Lean.Simplex.KleeMinty

/-!
# Encoding equations for the pinned Frontier simplex module

Samuel Schlesinger's Cslib Frontier development is licensed under Apache 2.0.
At revision `3edaa3e`, the definitions `flipped` and `var` are public,
and their bodies are unexposed. These two equations provide the interface
that the normalized dictionary proofs need from those bodies.
-/

public section

open Cslib.Algorithms.Lean.Simplex.KleeMinty

namespace UWCommons.KleeMinty.Chvatal

theorem frontier_flipped_eq (N k : ℕ) :
    flipped N k = (N.testBit k ^^ N.testBit (k + 1)) := by
  rw [flipped]

theorem frontier_var_eq {n : ℕ} (i : Fin n) (b : Bool) :
    var i b = (if b then Fin.castAdd n i else Fin.natAdd n i) := by
  rw [var]

end UWCommons.KleeMinty.Chvatal
