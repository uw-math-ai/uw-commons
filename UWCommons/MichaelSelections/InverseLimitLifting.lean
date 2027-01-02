module

public import PaperLib.Topology.Category.FiniteFiberLimit
public import UWCommons.MichaelSelections.SelectionApplications

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Topology.Maps.LocalSections

/-!
# Relative lifting into countable inverse limits

Let `C` and `D` be inverse sequences. Let each `C n` be a subset of a
first-countable Hausdorff locally convex real space, and let the maps
`φ n : C n → D n` commute with the bonding maps. Suppose that `φ 0`
and each comparison map from `C (n + 1)` to the pullback of `φ n` and
the bonding map of `D` are open surjections with complete convex fibers
in their ambient vector spaces. For every paracompact Hausdorff space
`X`, a continuous map from `X` to the limit of `D` lifts into the limit
of `C`, extending any compatible continuous lift on a closed subset of
`X`. If the limit of `D` is paracompact Hausdorff, the induced limit map
is an open surjection with a continuous section through each point of
the source. It is continuous when the level maps are continuous.

Openness and surjectivity at every level alone are insufficient. From the
constant tower of bounded real sequences to the tower of finite real prefixes,
the level maps are open linear surjections with complete affine fibers. The
induced map on limits misses every unbounded sequence.

This applies the prescribed-selection form of Ernest Michael,
*Continuous Selections. I*, Annals of Mathematics **63** (1956), 361–382,
Example 1.3* and Theorem 3.2″, <https://doi.org/10.2307/1969615>,
at the initial level and then over each pullback. PaperLib provides
`Topology.InverseLimit`, its universal continuous lift, and
`PaperLib.Topology.InverseLimit.liftMap` for the map on limits.
-/

public section

open Set Filter Topology
open _root_.Topology (InverseSeq InverseLimit)
open PaperLib.Topology.InverseLimit (liftMap liftMap_apply)

namespace UWCommons.MichaelSelections

universe u v w

section StagewiseLifting

variable {C : InverseSeq.{u}} {D : InverseSeq.{v}}
  [∀ n, TopologicalSpace (C.obj n)] [∀ n, TopologicalSpace (D.obj n)]
  {φ : ∀ n, C.obj n → D.obj n}
  (hφ : ∀ n (c : C.obj (n + 1)), φ n (C.bond n c) = D.bond n (φ (n + 1) c))

/-- The pullback pairs that can be prescribed for one step of a comparison of
inverse sequences. The first coordinate is a source level and the second is
the next target level. -/
abbrev inverseSeqPullback (n : ℕ) :=
  { q : C.obj n × D.obj (n + 1) // φ n q.1 = D.bond n q.2 }

/-- The map into the pullback of the previous source level and the next target
level, obtained from the bonding and comparison maps. -/
@[expose] def inverseSeqPullbackMap (n : ℕ) (c : C.obj (n + 1)) :
    inverseSeqPullback (φ := φ) n :=
  ⟨(C.bond n c, φ (n + 1) c), hφ n c⟩

/-- A relative lift at level zero and relative lifts into each pullback assemble
into a relative lift into the inverse limit. -/
private theorem exists_lift_extend_inverseLimit_of_stagewise
    {X : Type w} [TopologicalSpace X] {A : Set X}
    (b : C(X, InverseLimit D)) (g : C(A, InverseLimit C))
    (initial : ∃ f : C(X, C.obj 0), (∀ x, φ 0 (f x) = b x 0) ∧
      ∀ a : A, f a.val = g a 0)
    (step : ∀ (n : ℕ) (f : C(X, C.obj n)), (∀ x, φ n (f x) = b x n) →
      (∀ a : A, f a.val = g a n) →
      ∃ f' : C(X, C.obj (n + 1)), (∀ x, C.bond n (f' x) = f x) ∧
        (∀ x, φ (n + 1) (f' x) = b x (n + 1)) ∧
        ∀ a : A, f' a.val = g a (n + 1)) :
    ∃ f : C(X, InverseLimit C), (∀ x, liftMap φ hφ (f x) = b x) ∧ f.restrict A = g := by
  classical
  let Solution (n : ℕ) := { f : C(X, C.obj n) //
    (∀ x, φ n (f x) = b x n) ∧ ∀ a : A, f a.val = g a n }
  obtain ⟨f₀, h₀, h₀g⟩ := initial
  have next (n : ℕ) (f : Solution n) :
      ∃ f' : Solution (n + 1), ∀ x, C.bond n (f'.val x) = f.val x := by
    obtain ⟨f', hf', hφ', hg'⟩ := step n f.val f.property.1 f.property.2
    exact ⟨⟨f', hφ', hg'⟩, hf'⟩
  let f : ∀ n, Solution n := Nat.rec ⟨f₀, h₀, h₀g⟩ fun n fn ↦ (next n fn).choose
  have hf (n : ℕ) (x : X) : C.bond n ((f (n + 1)).val x) = (f n).val x :=
    (next n (f n)).choose_spec x
  let F : C(X, InverseLimit C) := ⟨InverseLimit.lift C (fun n ↦ (f n).val) hf,
    InverseLimit.continuous_lift _ _ fun n ↦ (f n).val.continuous⟩
  refine ⟨F, fun x ↦ InverseLimit.ext (fun n ↦ (f n).property.1 x), ?_⟩
  exact ContinuousMap.ext fun a ↦ InverseLimit.ext fun n ↦ (f n).property.2 a

end StagewiseLifting

section PullbackLifting

variable {E : ℕ → Type u} [∀ n, AddCommGroup (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, UniformSpace (E n)] [∀ n, T2Space (E n)] [∀ n, IsUniformAddGroup (E n)]
  [∀ n, ContinuousSMul ℝ (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  [∀ n, FirstCountableTopology (E n)]
  {S : ∀ n, Set (E n)} {D : InverseSeq.{v}} [∀ n, TopologicalSpace (D.obj n)]
  {p : ∀ n, S (n + 1) → S n} {φ : ∀ n, S n → D.obj n}

/-- The inverse sequence of the given subsets and their bonding maps. -/
abbrev subsetInverseSeq (p : ∀ n, S (n + 1) → S n) : InverseSeq.{u} := ⟨fun n ↦ S n, p⟩

variable (hφ : ∀ n (z : S (n + 1)), φ n (p n z) = D.bond n (φ (n + 1) z))

/-- The limit map of continuous level maps admits relative lifts over every
paracompact Hausdorff parameter space when the initial and pullback maps are
open surjections with complete convex fibers. -/
theorem exists_lift_extend_inverseLimit_of_completeConvex
    (h₀o : IsOpenMap (φ 0)) (h₀s : Function.Surjective (φ 0))
    (h₀c : ∀ z, IsComplete (Subtype.val '' (φ 0 ⁻¹' ({z} : Set (D.obj 0)))))
    (h₀v : ∀ z, Convex ℝ (Subtype.val '' (φ 0 ⁻¹' ({z} : Set (D.obj 0)))))
    (ho : ∀ n, IsOpenMap (inverseSeqPullbackMap (C := subsetInverseSeq p) hφ n))
    (hs : ∀ n, Function.Surjective (inverseSeqPullbackMap (C := subsetInverseSeq p) hφ n))
    (hc : ∀ n (z : inverseSeqPullback (C := subsetInverseSeq p) (φ := φ) n),
      IsComplete ((Subtype.val : S (n + 1) → E (n + 1)) ''
        (inverseSeqPullbackMap (C := subsetInverseSeq p) hφ n ⁻¹' {z})))
    (hv : ∀ n (z : inverseSeqPullback (C := subsetInverseSeq p) (φ := φ) n),
      Convex ℝ ((Subtype.val : S (n + 1) → E (n + 1)) ''
        (inverseSeqPullbackMap (C := subsetInverseSeq p) hφ n ⁻¹' {z})))
    {X : Type w} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (b : C(X, InverseLimit D)) {A : Set X} (hA : IsClosed A)
    (g : C(A, InverseLimit (subsetInverseSeq p)))
    (hg : ∀ a : A, liftMap φ hφ (g a) = b a.val) :
    ∃ f : C(X, InverseLimit (subsetInverseSeq p)),
      (∀ x, liftMap φ hφ (f x) = b x) ∧ f.restrict A = g := by
  let bLevel (n : ℕ) : C(X, D.obj n) :=
    ⟨fun x ↦ b x n, (InverseLimit.continuous_proj n).comp b.continuous⟩
  let gLevel (n : ℕ) : C(A, S n) :=
    ⟨fun a ↦ g a n, (InverseLimit.continuous_proj n).comp g.continuous⟩
  have hgLevel (a : A) (n : ℕ) : φ n (gLevel n a) = bLevel n a.val :=
    congrArg (InverseLimit.proj D n) (hg a)
  refine exists_lift_extend_inverseLimit_of_stagewise hφ b g ?_ ?_
  · obtain ⟨f, hf, hfg⟩ := exists_lift_extend_of_isOpenMap_of_isComplete h₀o
      (bLevel 0) (fun x ↦ h₀s (bLevel 0 x)) (fun x ↦ h₀c (bLevel 0 x))
      (fun x ↦ h₀v (bLevel 0 x)) hA (gLevel 0) (fun a ↦ hgLevel a 0)
    exact ⟨f, hf, fun a ↦ DFunLike.congr_fun hfg a⟩
  · intro n f hf hfg
    let q : C(X, inverseSeqPullback (C := subsetInverseSeq p) (φ := φ) n) :=
      ⟨fun x ↦ ⟨(f x, bLevel (n + 1) x), (hf x).trans (InverseLimit.bond_proj (b x) n).symm⟩,
        (f.continuous.prodMk (bLevel (n + 1)).continuous).subtype_mk _⟩
    have hq (a : A) : inverseSeqPullbackMap (C := subsetInverseSeq p) hφ n
        (gLevel (n + 1) a) = q a.val := by
      apply Subtype.ext
      exact Prod.ext ((InverseLimit.bond_proj (g a) n).trans (hfg a).symm) (hgLevel a _)
    obtain ⟨f', hf', hf'g⟩ := exists_lift_extend_of_isOpenMap_of_isComplete
      (ho n) q (fun x ↦ hs n (q x)) (fun x ↦ hc n (q x)) (fun x ↦ hv n (q x))
      hA (gLevel (n + 1)) hq
    exact ⟨f', fun x ↦ congrArg (fun z ↦ z.val.1) (hf' x),
      fun x ↦ congrArg (fun z ↦ z.val.2) (hf' x), fun a ↦ DFunLike.congr_fun hf'g a⟩


/-- Over a paracompact Hausdorff target limit, the relative lifting theorem
gives a continuous section through every source thread and proves that the
limit map is open and surjective. Continuous comparison maps also make the
limit map continuous. -/
theorem openSurjection_liftMap_of_completeConvex
    (hcont : ∀ n, Continuous (φ n))
    (h₀o : IsOpenMap (φ 0)) (h₀s : Function.Surjective (φ 0))
    (h₀c : ∀ z, IsComplete (Subtype.val '' (φ 0 ⁻¹' ({z} : Set (D.obj 0)))))
    (h₀v : ∀ z, Convex ℝ (Subtype.val '' (φ 0 ⁻¹' ({z} : Set (D.obj 0)))))
    (ho : ∀ n, IsOpenMap (inverseSeqPullbackMap (C := subsetInverseSeq p) hφ n))
    (hs : ∀ n, Function.Surjective (inverseSeqPullbackMap (C := subsetInverseSeq p) hφ n))
    (hc : ∀ n (z : inverseSeqPullback (C := subsetInverseSeq p) (φ := φ) n),
      IsComplete ((Subtype.val : S (n + 1) → E (n + 1)) ''
        (inverseSeqPullbackMap (C := subsetInverseSeq p) hφ n ⁻¹' {z})))
    (hv : ∀ n (z : inverseSeqPullback (C := subsetInverseSeq p) (φ := φ) n),
      Convex ℝ ((Subtype.val : S (n + 1) → E (n + 1)) ''
        (inverseSeqPullbackMap (C := subsetInverseSeq p) hφ n ⁻¹' {z})))
    [T2Space (InverseLimit D)] [ParacompactSpace (InverseLimit D)] :
    IsOpenQuotientMap (liftMap (C := subsetInverseSeq p) (D := D) φ hφ) ∧ ∀ c : InverseLimit (subsetInverseSeq p),
      ∃ s : C(InverseLimit D, InverseLimit (subsetInverseSeq p)),
        Function.RightInverse s (liftMap φ hφ) ∧ s (liftMap φ hφ c) = c := by
  let q := liftMap (C := subsetInverseSeq p) (D := D) φ hφ
  have hrel {A : Set (InverseLimit D)} (hA : IsClosed A)
      (g : C(A, InverseLimit (subsetInverseSeq p))) (hg : ∀ a : A, q (g a) = a.val) :
      ∃ f : C(InverseLimit D, InverseLimit (subsetInverseSeq p)),
        Function.RightInverse f q ∧ f.restrict A = g :=
    exists_lift_extend_inverseLimit_of_completeConvex hφ h₀o h₀s h₀c h₀v ho hs hc hv
      (ContinuousMap.id _) hA g hg
  have hsections (c : InverseLimit (subsetInverseSeq p)) :
      ∃ s : C(InverseLimit D, InverseLimit (subsetInverseSeq p)),
        Function.RightInverse s q ∧ s (q c) = c := by
    let g := ContinuousMap.const ({q c} : Set (InverseLimit D)) c
    obtain ⟨s, hs, hsg⟩ := hrel isClosed_singleton g (fun a ↦
      (mem_singleton_iff.mp a.property).symm)
    exact ⟨s, hs, DFunLike.congr_fun hsg ⟨q c, mem_singleton _⟩⟩
  have hsurj : Function.Surjective q := by
    intro d
    let g : C((∅ : Set (InverseLimit D)), InverseLimit (subsetInverseSeq p)) :=
      ⟨fun a ↦ a.property.elim, continuous_of_discreteTopology⟩
    obtain ⟨s, hs, _⟩ := hrel isClosed_empty g fun a ↦ a.property.elim
    exact ⟨s d, hs d⟩
  have hopen : IsOpenMap q := by
    apply IsOpenMap.of_local_sections
    intro c
    obtain ⟨s, hs, hsc⟩ := hsections c
    exact ⟨s, s.continuous.continuousAt, hsc, Eventually.of_forall hs⟩
  have hq : Continuous q := by
    refine (Topology.InverseLimit.isInducing_val (C := D)).continuous_iff.mpr ?_
    exact continuous_pi fun n ↦ (hcont n).comp (InverseLimit.continuous_proj n)
  exact ⟨⟨hsurj, hq, hopen⟩, hsections⟩

end PullbackLifting


section RealPrefixes

open BoundedContinuousFunction

/-- The bonding map between successive finite real coordinate spaces. -/
@[expose] def realPrefixBond (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.castSucc

/-- The inverse sequence of the finite initial segments of a real sequence. -/
abbrev realPrefixInverseSeq : InverseSeq :=
  ⟨fun n ↦ Fin n → ℝ, fun n ↦ realPrefixBond n⟩

/-- The source tower for the truncation example, constant at the Banach
space of bounded real sequences. -/
abbrev boundedRealSequenceInverseSeq : InverseSeq := InverseSeq.const (ℕ →ᵇ ℝ)

/-- Truncate a bounded real sequence to its first (n) entries. -/
@[expose] noncomputable def truncateBoundedRealSequence (n : ℕ) : (ℕ →ᵇ ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    let e : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x i.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    e.mkContinuous 1 fun x ↦ by
      simpa only [e, LinearMap.coe_mk, AddHom.coe_mk, one_mul] using x.norm_coe_le_norm i.val

@[simp] theorem truncateBoundedRealSequence_apply (n : ℕ) (x : ℕ →ᵇ ℝ) (i : Fin n) :
    truncateBoundedRealSequence n x i = x i.val := rfl

/-- Every finite real prefix can be extended by a zero at the next level. -/
theorem surjective_realPrefixBond (n : ℕ) : Function.Surjective (realPrefixBond n) := by
  intro a
  refine ⟨fun i ↦ if hi : i.val < n then a ⟨i.val, hi⟩ else 0, ?_⟩
  funext i
  change (if hi : i.val < n then a ⟨i.val, hi⟩ else 0) = a i
  rw [dite_eq_left i.isLt]

/-- Every finite real prefix is the truncation of a bounded real sequence. -/
theorem surjective_truncateBoundedRealSequence (n : ℕ) :
    Function.Surjective (truncateBoundedRealSequence n) := by
  intro a
  let x (i : ℕ) : ℝ := if hi : i < n then a ⟨i, hi⟩ else 0
  have hx (i : ℕ) : ‖x i‖ ≤ ‖a‖ := by
    dsimp only [x]
    split
    · exact norm_le_pi_norm a _
    · simpa only [norm_zero] using norm_nonneg a
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete x ‖a‖ hx, ?_⟩
  funext i
  rw [truncateBoundedRealSequence_apply]
  exact dite_eq_left i.isLt

/-- Truncation commutes with the bonding maps from the constant tower. -/
theorem truncateBoundedRealSequence_compatible (n : ℕ) (x : ℕ →ᵇ ℝ) :
    truncateBoundedRealSequence n (boundedRealSequenceInverseSeq.bond n x) =
      realPrefixInverseSeq.bond n (truncateBoundedRealSequence (n + 1) x) := rfl

/-- The source and target bonding maps, and the comparison maps, are all
continuous open surjections. The comparison fibers are complete and convex. -/
theorem truncateBoundedRealSequence_stageProperties (n : ℕ) :
    IsOpenMap (realPrefixBond n) ∧ Function.Surjective (realPrefixBond n) ∧
      IsOpenMap (truncateBoundedRealSequence n) ∧
      Function.Surjective (truncateBoundedRealSequence n) ∧
      ∀ a : Fin n → ℝ,
        IsComplete (truncateBoundedRealSequence n ⁻¹' {a}) ∧
          Convex ℝ (truncateBoundedRealSequence n ⁻¹' {a}) := by
  have hb := surjective_realPrefixBond n
  have ht := surjective_truncateBoundedRealSequence n
  refine ⟨(realPrefixBond n).isOpenMap hb, hb, (truncateBoundedRealSequence n).isOpenMap ht,
    ht, fun a ↦ ⟨(isClosed_singleton.preimage (truncateBoundedRealSequence n).continuous).isComplete,
      (convex_singleton a).linear_preimage (truncateBoundedRealSequence n).toLinearMap⟩⟩

/-- Every level map is an open linear surjection with complete affine fibers,
but the limit map is not surjective. The compatible prefixes of the sequence
(k mapsto k) have no bounded lift. -/
theorem not_surjective_liftMap_truncateBoundedRealSequence :
    ¬ Function.Surjective (liftMap (C := boundedRealSequenceInverseSeq) (D := realPrefixInverseSeq)
      (fun n ↦ truncateBoundedRealSequence n) truncateBoundedRealSequence_compatible) := by
  let y : InverseLimit realPrefixInverseSeq := ⟨fun _ i ↦ i.val, fun _ ↦ rfl⟩
  intro h
  obtain ⟨x, hxy⟩ := h y
  have hconst (n : ℕ) : x n = x 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (InverseLimit.bond_proj x n).trans ih
  have hvalue (n : ℕ) : x 0 n = (n : ℝ) := by
    rw [← hconst (n + 1)]
    exact congrArg (fun z : InverseLimit realPrefixInverseSeq ↦ z (n + 1) (Fin.last n)) hxy
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x 0‖
  exact hn.not_ge ((hvalue n) ▸ (x 0).apply_le_norm n)

end RealPrefixes

end UWCommons.MichaelSelections
