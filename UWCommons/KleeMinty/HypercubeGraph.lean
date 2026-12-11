module

public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import UWCommons.KleeMinty.Graph

/-!
# Neighbors of a deformed cube vertex

The endpoint map identifies geometric neighbors with neighbors in PaperLib's
Boolean hypercube graph. This transports the single-coordinate update and degree
theorems to the rational instance of Klee and Minty's cube construction (§4,
pp. 162–163).
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {n : ℕ} {ε : ℚ}

/-- `endpointPoint` identifies the neighbors of a Boolean vertex with the
geometric neighbors of its endpoint point. -/
noncomputable def hypercubeNeighborEquiv (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (a : Fin n → Bool) :
    (SimpleGraph.hypercubeGraph n).neighborSet a ≃
      {y : Fin n → ℚ // Adjacent ε (endpointPoint ε a) y} := by
  have hadj (b : Fin n → Bool) :
      Adjacent ε (endpointPoint ε a) (endpointPoint ε b) ↔ (SimpleGraph.hypercubeGraph n).Adj a b :=
    (adjacent_endpointPoint_iff hε₀ hε a b).trans SimpleGraph.hypercubeGraph_adj.symm
  refine Equiv.ofBijective (fun b => ⟨endpointPoint ε b, (hadj b).mpr b.property⟩) ⟨?_, ?_⟩
  · intro b c h
    exact Subtype.ext (endpointPoint_injective_of_lt_half hε₀ hε n (congrArg Subtype.val h))
  · rintro ⟨y, hy⟩
    obtain ⟨b, rfl⟩ := (mem_extremePoints_iff hε₀ hε).mp hy.mem_extremePoints.2
    exact ⟨⟨b, (hadj b).mp hy⟩, rfl⟩

@[simp] theorem hypercubeNeighborEquiv_apply_val (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Bool) (b : (SimpleGraph.hypercubeGraph n).neighborSet a) :
    (hypercubeNeighborEquiv hε₀ hε a b).val = endpointPoint ε b := by
  unfold hypercubeNeighborEquiv
  rfl

/-- Flipping the choice at each coordinate enumerates the geometric neighbors. -/
noncomputable def endpointNeighbors (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (a : Fin n → Bool) :
    Fin n ≃ {y : Fin n → ℚ // Adjacent ε (endpointPoint ε a) y} := by
  have adj_iff (b : Fin n → Bool) :
      (SimpleGraph.hypercubeGraph n).Adj a b ↔ ∃ i, b = flipChoice a i := by
    simpa only [flipChoice] using
      (SimpleGraph.hypercubeGraph_adj_iff_exists_update_not (x := a) (y := b))
  refine (Equiv.ofBijective
    (fun i => (⟨flipChoice a i, (adj_iff _).mpr ⟨i, rfl⟩⟩ :
      (SimpleGraph.hypercubeGraph n).neighborSet a)) ⟨?_, ?_⟩).trans
    (hypercubeNeighborEquiv hε₀ hε a)
  · intro i j h
    have hchoices : flipChoice a i = flipChoice a j := congrArg Subtype.val h
    have hflip : Function.update a i (!a i) = Function.update a j (!a j) := by
      simpa only [flipChoice] using hchoices
    rcases Function.update_eq_update_iff.mp hflip with ⟨hij, _⟩ | ⟨hi, _⟩
    · exact hij
    · exact (Bool.not_ne_self (a i) hi).elim
  · rintro ⟨b, hb⟩
    obtain ⟨i, rfl⟩ := (adj_iff b).mp hb
    exact ⟨i, rfl⟩

@[simp] theorem endpointNeighbors_apply_val (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Bool) (i : Fin n) :
    (endpointNeighbors hε₀ hε a i).val = endpointPoint ε (flipChoice a i) := by
  unfold endpointNeighbors
  exact hypercubeNeighborEquiv_apply_val hε₀ hε a _

/-- Every geometric vertex has degree `n`. -/
theorem card_neighbors (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {x : Fin n → ℚ}
    (hx : x ∈ (feasibleSet ε n).extremePoints ℚ) :
    Nat.card {y : Fin n → ℚ // Adjacent ε x y} = n := by
  obtain ⟨a, rfl⟩ := (mem_extremePoints_iff hε₀ hε).mp hx
  rw [← Nat.card_congr (hypercubeNeighborEquiv hε₀ hε a), Nat.card_eq_fintype_card,
    SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.degree_hypercubeGraph]

end UWCommons.KleeMinty.DeformedCube
