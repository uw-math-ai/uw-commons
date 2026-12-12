module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.LinearAlgebra.Dual.Defs

/-! # The common kernel of a family of active normals -/

public section

namespace UWCommons.ConvexGeometry

variable {𝕜 E ι : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {f : ι → Module.Dual 𝕜 E}

/-- The directions parallel to the hyperplanes with indices in `A`. -/
def activeDirection (f : ι → Module.Dual 𝕜 E) (A : Set ι) : Submodule 𝕜 E :=
  ⨅ j : A, LinearMap.ker (f j.val)

theorem mem_activeDirection {A : Set ι} {v : E} :
    v ∈ activeDirection f A ↔ ∀ j ∈ A, f j v = 0 := by
  simp [activeDirection, Submodule.mem_iInf]

@[simp] theorem activeDirection_empty (f : ι → Module.Dual 𝕜 E) : activeDirection f ∅ = ⊤ := by
  ext v
  simp [mem_activeDirection]

end UWCommons.ConvexGeometry
