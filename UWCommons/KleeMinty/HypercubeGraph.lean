module

public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import UWCommons.KleeMinty.Graph

/-! This module is part of the normalized Klee--Minty source mapping recorded
in `formalizations/klee-minty-vertices.json`. -/

/-!
# Neighbors of a deformed cube vertex

The endpoint map identifies geometric neighbors with neighbors in PaperLib's
Boolean hypercube graph. This transports distance and edge counts to the
normalized deformed cube.
-/

public section

open Set

namespace UWCommons.KleeMinty.DeformedCube

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {n : ℕ} {ε : K}

/-- The endpoint map identifies the Boolean hypercube with the geometric graph. -/
noncomputable def hypercubeGraphIso (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    SimpleGraph.hypercubeGraph n ≃g vertexGraph ε n where
  toEquiv := endpointVertexEquiv hε₀ hε
  map_rel_iff' := by
    intro a b
    rw [vertexGraph_adj, endpointVertexEquiv_apply_val, endpointVertexEquiv_apply_val,
      adjacent_endpointPoint_iff hε₀ hε, SimpleGraph.hypercubeGraph_adj]

@[simp] theorem hypercubeGraphIso_apply_val (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (a : Fin n → Bool) :
    (hypercubeGraphIso hε₀ hε a).val = endpointPointOver ε a := by
  unfold hypercubeGraphIso
  exact endpointVertexEquiv_apply_val hε₀ hε a

/-- The graph distance is the number of endpoint choices that differ. -/
theorem dist_vertexGraph (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (a b : Fin n → Bool) :
    (vertexGraph ε n).dist (endpointVertexEquiv hε₀ hε a) (endpointVertexEquiv hε₀ hε b) =
      hammingDist a b :=
  ((hypercubeGraphIso hε₀ hε).dist_eq a b).trans (SimpleGraph.dist_hypercubeGraph a b)

/-- Any two vertices can be joined by a shortest walk of at most `n` edges. -/
theorem exists_shortest_walk_length_le (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (x y : (feasibleSet ε n).extremePoints K) :
    ∃ p : (vertexGraph ε n).Walk x y, p.length = (vertexGraph ε n).dist x y ∧ p.length ≤ n := by
  have hconnected := (hypercubeGraphIso hε₀ hε).connected_iff.mp (SimpleGraph.connected_hypercubeGraph n)
  obtain ⟨p, hp⟩ := hconnected.exists_walk_length_eq_dist x y
  refine ⟨p, hp, ?_⟩
  obtain ⟨a, rfl⟩ := (endpointVertexEquiv hε₀ hε).surjective x
  obtain ⟨b, rfl⟩ := (endpointVertexEquiv hε₀ hε).surjective y
  rw [hp, dist_vertexGraph hε₀ hε]
  exact hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)

/-- `endpointPointOver` identifies the neighbors of a Boolean vertex with the
geometric neighbors of its endpoint point. -/
noncomputable def hypercubeNeighborEquiv (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (a : Fin n → Bool) :
    (SimpleGraph.hypercubeGraph n).neighborSet a ≃
      {y : Fin n → K // Adjacent ε (endpointPointOver ε a) y} :=
  ((hypercubeGraphIso hε₀ hε).mapNeighborSet a).trans
    { toFun := fun y => ⟨y.val.val, by
        have h := y.property
        change (vertexGraph ε n).Adj (endpointVertexEquiv hε₀ hε a) y.val at h
        simpa only [vertexGraph_adj, endpointVertexEquiv_apply_val] using h⟩
      invFun := fun y => ⟨⟨y.val, y.property.mem_extremePoints.2⟩, by
        change (vertexGraph ε n).Adj (endpointVertexEquiv hε₀ hε a) _
        simpa only [vertexGraph_adj, endpointVertexEquiv_apply_val] using y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[simp] theorem hypercubeNeighborEquiv_apply_val (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Bool) (b : (SimpleGraph.hypercubeGraph n).neighborSet a) :
    (hypercubeNeighborEquiv hε₀ hε a b).val = endpointPointOver ε b := by
  unfold hypercubeNeighborEquiv
  exact hypercubeGraphIso_apply_val hε₀ hε b.val

private noncomputable def hypercubeFlipNeighbors (a : Fin n → Bool) :
    Fin n ≃ (SimpleGraph.hypercubeGraph n).neighborSet a := by
  refine Equiv.ofBijective (fun i => ⟨Function.update a i (!a i),
    SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩⟩) ⟨?_, ?_⟩
  · intro i j h
    by_contra hij
    have hi := congrFun (congrArg Subtype.val h) i
    change Function.update a i (!a i) i = Function.update a j (!a j) i at hi
    rw [Function.update_self, Function.update_of_ne hij] at hi
    exact Bool.not_ne_self (a i) hi
  · rintro ⟨b, hb⟩
    obtain ⟨i, rfl⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hb
    exact ⟨i, rfl⟩

/-- Flipping the choice at each coordinate enumerates the geometric neighbors. -/
noncomputable def endpointNeighbors (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (a : Fin n → Bool) :
    Fin n ≃ {y : Fin n → K // Adjacent ε (endpointPointOver ε a) y} :=
  (hypercubeFlipNeighbors a).trans (hypercubeNeighborEquiv hε₀ hε a)

@[simp] theorem endpointNeighbors_apply_val (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (a : Fin n → Bool) (i : Fin n) :
    (endpointNeighbors hε₀ hε a i).val = endpointPointOver ε (Function.update a i (!a i)) := by
  change (hypercubeNeighborEquiv hε₀ hε a (hypercubeFlipNeighbors a i)).val = _
  rw [hypercubeNeighborEquiv_apply_val]
  rfl

/-- Every geometric vertex has degree `n`. -/
theorem card_neighbors (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {x : Fin n → K}
    (hx : x ∈ (feasibleSet ε n).extremePoints K) :
    Nat.card {y : Fin n → K // Adjacent ε x y} = n := by
  obtain ⟨a, rfl⟩ := (mem_extremePoints_iff hε₀ hε).mp hx
  exact (Nat.card_congr (endpointNeighbors hε₀ hε a)).symm.trans (Nat.card_fin n)

/-- The number of unoriented geometric edges. PaperLib counts the edges of
the ordinary hypercube, and the endpoint graph isomorphism transports that count. -/
theorem card_geometric_edges (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) :
    Nat.card (vertexGraph ε n).edgeSet = n * 2 ^ (n - 1) := by
  classical
  let : Fintype ((feasibleSet ε n).extremePoints K) :=
    Fintype.ofEquiv (Fin n → Bool) (endpointVertexEquiv hε₀ hε)
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
    ← (hypercubeGraphIso hε₀ hε).card_edgeFinset_eq, SimpleGraph.card_edgeFinset_hypercubeGraph]

end UWCommons.KleeMinty.DeformedCube
