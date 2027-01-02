module

public import UWCommons.MichaelSelections.ParaconvexNormedPlanes
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import PaperLib.Analysis.NormedSpace.Orthogonality

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.InnerProductSpace.OfNorm

/-!
# The dual projection criterion for Klee's bound

In a finite-dimensional real normed space, every subset is `1`-paraconvex
if and only if every hyperplane of the strong dual is the range of a
contractive linear projection. This reformulates the bound attributed to
V. L. Klee, *Circumspheres and inner products*, Math. Scand. **8** (1960),
363–370, in Michael's *Paraconvex Sets*, p. 373,
<https://doi.org/10.7146/math.scand.a-10583>. In dimension three these
hyperplanes are exactly the two-dimensional subspaces of the dual.

The transpose of a projection along a line projects onto its annihilator.
Conversely, a projection onto that annihilator removes `f(v)` times a
single functional from each `f` in the dual. The resulting linear operator
on the original space is contractive by the bidual norm formula.

In a strictly convex space, the bound is also equivalent to additivity
of Birkhoff–James orthogonality in its first argument. A contractive
projection along a line sends each coset to its unique vector of least
norm. Conversely, if the set of least-norm representatives is a subspace,
projection onto it along the line is linear and contractive.
-/

public section

open Metric NormedSpace Set

namespace UWCommons.MichaelSelections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem finrank_strongDual [FiniteDimensional ℝ E] :
    Module.finrank ℝ (StrongDual ℝ E) = Module.finrank ℝ E :=
  (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ E).symm.finrank_eq.trans
    Subspace.dual_finrank_eq

private theorem surjective_inclusionInDoubleDual [FiniteDimensional ℝ E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  let e := NormedSpace.inclusionInDoubleDualLi (E := E) ℝ
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := e.toLinearMap) (by rw [finrank_strongDual, finrank_strongDual])).mp e.injective

private theorem exists_contracting_projection_onto_annihilator {v : E}
    (L : StrongDual ℝ E) (hLv : L v = 1) (hL : ∀ x, ‖x - L x • v‖ ≤ ‖x‖) :
    ∃ Q : StrongDual ℝ E →L[ℝ] StrongDual ℝ E, ‖Q‖ ≤ 1 ∧
      (∀ f, (Q f) v = 0) ∧ ∀ f, f v = 0 → Q f = f := by
  let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - L.smulRight v
  let Q : StrongDual ℝ E →L[ℝ] StrongDual ℝ E := (ContinuousLinearMap.compL ℝ E E ℝ).flip P
  have hP (x : E) : P x = x - L x • v := rfl
  refine ⟨Q, ContinuousLinearMap.opNorm_le_bound Q zero_le_one fun f ↦ ?_, ?_, ?_⟩
  · rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
    intro x
    change ‖f (P x)‖ ≤ ‖f‖ * ‖x‖
    exact f.le_opNorm_of_le ((hP x).symm ▸ hL x)
  · intro f
    change f (P v) = 0
    simp [hP, hLv]
  · intro f hf
    ext x
    change f (P x) = f x
    rw [hP, map_sub, map_smul, hf, smul_zero, sub_zero]

private theorem exists_contracting_projection_along_line_of_annihilator {v : E} (hv : v ≠ 0)
    (Q : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) (hQ : ‖Q‖ ≤ 1)
    (hvanish : ∀ f, (Q f) v = 0) (hfix : ∀ f, f v = 0 → Q f = f) :
    ∃ L : StrongDual ℝ E, L v = 1 ∧ ∀ x, ‖x - L x • v‖ ≤ ‖x‖ := by
  obtain ⟨g, _, hg⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  change g v = ‖v‖ at hg
  let f₀ : StrongDual ℝ E := ‖v‖⁻¹ • g
  have hf₀ : f₀ v = 1 := by
    change ‖v‖⁻¹ * g v = 1
    rw [hg, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let L := f₀ - Q f₀
  refine ⟨L, by change f₀ v - (Q f₀) v = 1; simp [hf₀, hvanish], fun x ↦ ?_⟩
  refine NormedSpace.norm_le_dual_bound ℝ (x - L x • v) (norm_nonneg x) ?_
  intro f
  have he := hfix (f - f v • f₀) (by change f v - f v * f₀ v = 0; simp [hf₀])
  have hfx : f (x - L x • v) = (Q f) x := by
    have hx := congrArg (fun k : StrongDual ℝ E ↦ k x) he
    rw [map_sub, map_smul] at hx
    change (Q f) x - f v * (Q f₀) x = f x - f v * f₀ x at hx
    rw [map_sub, map_smul]
    change f x - (f₀ x - (Q f₀) x) * f v = (Q f) x
    linarith
  rw [hfx, mul_comm]
  have hnorm : ‖Q f‖ ≤ ‖f‖ := by
    simpa only [one_mul] using ContinuousLinearMap.le_of_opNorm_le Q hQ f
  exact ((Q f).le_opNorm x).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))

/-- In finite dimension, the universal paraconvexity bound of one is
equivalent to contractive complementability of every hyperplane in the
strong dual. The condition on `W` is that the quotient has dimension one. -/
theorem forall_isParaconvex_one_iff_dual_hyperplanes [FiniteDimensional ℝ E] :
    (∀ S : Set E, IsParaconvex 1 S) ↔
      ∀ W : Submodule ℝ (StrongDual ℝ E), Module.finrank ℝ (StrongDual ℝ E ⧸ W) = 1 →
        ∃ Q : StrongDual ℝ E →L[ℝ] StrongDual ℝ E, ‖Q‖ ≤ 1 ∧
          (∀ f, Q f ∈ W) ∧ ∀ f ∈ W, Q f = f := by
  rw [forall_isParaconvex_one_iff_exists_contracting_projections]
  constructor
  · intro h W hW
    let e : (StrongDual ℝ E ⧸ W) ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by simpa using hW)
    let φ : StrongDual ℝ (StrongDual ℝ E) := (e.toLinearMap.comp W.mkQ).toContinuousLinearMap
    obtain ⟨v, hv⟩ := surjective_inclusionInDoubleDual φ
    have hmem (f : StrongDual ℝ E) : f ∈ W ↔ f v = 0 := by
      rw [← NormedSpace.dual_def, hv]
      change f ∈ W ↔ e (W.mkQ f) = 0
      rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hv₀ : v ≠ 0 := by
      intro he
      have htop : W = ⊤ := eq_top_iff.mpr (fun f _ ↦ (hmem f).mpr (by simp [he]))
      have hdim := W.finrank_quotient_add_finrank
      rw [hW, htop, finrank_top] at hdim
      omega
    obtain ⟨L, hLv, hL⟩ := h v hv₀
    obtain ⟨Q, hQ, hQv, hfix⟩ := exists_contracting_projection_onto_annihilator L hLv hL
    exact ⟨Q, hQ, fun f ↦ (hmem _).mpr (hQv f), fun f hf ↦ hfix f ((hmem _).mp hf)⟩
  · intro h v hv
    let ev := (NormedSpace.inclusionInDoubleDual ℝ E v).toLinearMap
    have hev : Function.Surjective ev := by
      obtain ⟨g, _, hg⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
      change g v = ‖v‖ at hg
      intro a
      refine ⟨(a / ‖v‖) • g, ?_⟩
      change (a / ‖v‖) * g v = a
      rw [hg, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
    have hcodim : Module.finrank ℝ (StrongDual ℝ E ⧸ LinearMap.ker ev) = 1 := by
      simpa using (ev.quotKerEquivOfSurjective hev).finrank_eq
    obtain ⟨Q, hQ, hQW, hfix⟩ := h _ hcodim
    exact exists_contracting_projection_along_line_of_annihilator hv Q hQ hQW hfix

private theorem exists_threeDimensional_superset (hE : 3 ≤ Module.rank ℝ E)
    (P : Submodule ℝ E) [FiniteDimensional ℝ P] {n : ℕ} (hP : Module.finrank ℝ P + n = 3) :
    ∃ W : Submodule ℝ E, P ≤ W ∧ Module.finrank ℝ W = 3 := by
  induction n generalizing P with
  | zero => exact ⟨P, le_rfl, by simpa using hP⟩
  | succ n ih =>
    have hPtop : P ≠ ⊤ := by
      intro htop
      have hlt : (↑(Module.finrank ℝ P) : Cardinal) < 3 := by
        exact_mod_cast (show Module.finrank ℝ P < 3 by omega)
      rw [Module.finrank_eq_rank, htop, rank_top] at hlt
      exact hlt.not_ge hE
    obtain ⟨z, hz⟩ := SetLike.exists_notMem_of_ne_top P hPtop
    let Q := P ⊔ ℝ ∙ z
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq P (ℝ ∙ z)
    have hdis := Submodule.disjoint_span_singleton_of_notMem hz
    have hz₀ : z ≠ 0 := fun he ↦ hz (he ▸ P.zero_mem)
    rw [hdis.eq_bot, finrank_bot, add_zero, finrank_span_singleton hz₀] at hdim
    change Module.finrank ℝ Q = Module.finrank ℝ P + 1 at hdim
    obtain ⟨W, hQW, hW⟩ := ih Q (by omega)
    exact ⟨W, le_sup_left.trans hQW, hW⟩

/-- For real normed spaces of algebraic dimension at least three,
compatibility with an inner product can be tested on the three-dimensional
subspaces. The parallelogram identity only involves two vectors, so this
test also works in infinite dimension without completeness. -/
theorem nonempty_innerProductSpace_iff_forall_threeDimensional_submodule
    (hE : 3 ≤ Module.rank ℝ E) :
    Nonempty (InnerProductSpace ℝ E) ↔ ∀ W : Submodule ℝ E, Module.finrank ℝ W = 3 →
      Nonempty (InnerProductSpace ℝ W) := by
  constructor
  · rintro ⟨h⟩ W _
    exact ⟨InnerProductSpace.ofNorm ℝ fun x y ↦
      @parallelogram_law_with_norm_mul ℝ E _ _ h x y⟩
  · intro h
    refine ⟨InnerProductSpace.ofNorm ℝ (fun x y ↦ ?_)⟩
    let P := (ℝ ∙ x) ⊔ (ℝ ∙ y)
    have hp : Module.finrank ℝ P ≤ 2 :=
      (Submodule.finrank_add_le_finrank_add_finrank (ℝ ∙ x) (ℝ ∙ y)).trans
        (Nat.add_le_add (finrank_span_le_card {x}) (finrank_span_le_card {y}))
    obtain ⟨W, hPW, hW⟩ := exists_threeDimensional_superset hE P
      (n := 3 - Module.finrank ℝ P) (by omega)
    obtain ⟨hInner⟩ := h W hW
    let : InnerProductSpace ℝ W := hInner
    have hxP : x ∈ P := (le_sup_left : (ℝ ∙ x) ≤ P) (Submodule.mem_span_singleton_self x)
    have hyP : y ∈ P := (le_sup_right : (ℝ ∙ y) ≤ P) (Submodule.mem_span_singleton_self y)
    let xW : W := ⟨x, hPW hxP⟩
    let yW : W := ⟨y, hPW hyP⟩
    exact parallelogram_law_with_norm_mul ℝ xW yW

private theorem isBirkhoffOrthogonal_iff_contractingProjection [StrictConvexSpace ℝ E]
    {v x : E} (hv : v ≠ 0) (L : E →L[ℝ] ℝ) (hLv : L v = 1)
    (hL : ∀ y, ‖y - L y • v‖ ≤ ‖y‖) : IsBirkhoffOrthogonal ℝ x v ↔ L x = 0 := by
  constructor
  · intro hx
    have hx' := isBirkhoffOrthogonal_def.mp hx
    let y := x - L x • v
    have hy : ‖x‖ = ‖y‖ :=
      le_antisymm (by simpa only [y, sub_eq_add_neg, neg_smul] using hx' (-L x)) (hL x)
    by_contra hn
    have hne : x ≠ y := fun heq ↦ by
      have hz : L x • v = 0 := sub_eq_self.mp heq.symm
      exact (smul_ne_zero hn hv) hz
    have hlt := (norm_midpoint_lt_iff hy).mpr hne
    have heq : (1 / 2 : ℝ) • (x + y) = x + (-(L x) / 2) • v := by
      dsimp [y]
      module
    rw [heq] at hlt
    exact (hx' _).not_gt hlt
  · intro hx
    apply isBirkhoffOrthogonal_def.mpr
    intro t
    have heq : x + t • v - L (x + t • v) • v = x := by
      rw [map_add, map_smul, hLv, hx, smul_eq_mul, mul_one, zero_add, add_sub_cancel_right]
    simpa only [heq] using hL (x + t • v)

/-- Additivity of Birkhoff–James orthogonality in its first argument
gives the universal paraconvexity bound one. Strict convexity gives the
converse because the vector of least norm in a coset is unique. -/
theorem forall_isParaconvex_one_iff_birkhoffOrthogonal_add_left [StrictConvexSpace ℝ E] :
    (∀ S : Set E, IsParaconvex 1 S) ↔
      ∀ x y v : E, IsBirkhoffOrthogonal ℝ x v → IsBirkhoffOrthogonal ℝ y v →
        IsBirkhoffOrthogonal ℝ (x + y) v := by
  rw [forall_isParaconvex_one_iff_exists_contracting_projections]
  constructor
  · intro h x y v hx hy
    by_cases hv : v = 0
    · simp [hv]
    obtain ⟨L, hLv, hL⟩ := h v hv
    have he (z : E) := isBirkhoffOrthogonal_iff_contractingProjection (x := z) hv L hLv hL
    exact (he _).mpr (by simp [(he x).mp hx, (he y).mp hy])
  · intro hadd v hv
    let H : Submodule ℝ E :=
      { carrier := {x | IsBirkhoffOrthogonal ℝ x v}
        add_mem' := fun {x y} ↦ hadd x y v
        zero_mem' := by simp
        smul_mem' := fun a _ hx ↦ IsBirkhoffOrthogonal.smul_left hx a }
    let P := ℝ ∙ v
    have hHP : IsCompl H P := by
      constructor
      · rw [Submodule.disjoint_def]
        intro x hxH hxP
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxP
        have hle := isBirkhoffOrthogonal_def.mp (show IsBirkhoffOrthogonal ℝ (a • v) v from hxH) (-a)
        simpa only [neg_smul, add_neg_cancel, norm_zero, norm_le_zero_iff] using hle
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        obtain ⟨a, ha⟩ := exists_add_smul_isBirkhoffOrthogonal v x
        rw [add_comm] at ha
        exact Submodule.mem_sup.mpr ⟨x + a • v, ha, (-a) • v,
          P.smul_mem (-a) (Submodule.mem_span_singleton_self v), by simp [add_assoc]⟩
    let L := (LinearEquiv.coord ℝ E v hv).toLinearMap.comp (P.projectionOnto H hHP.symm)
    have hLv : L v = 1 := by
      change LinearEquiv.coord ℝ E v hv (P.projectionOnto H hHP.symm v) = 1
      rw [show P.projectionOnto H hHP.symm v = ⟨v, Submodule.mem_span_singleton_self v⟩ from
        Submodule.projectionOnto_apply_left hHP.symm ⟨v, Submodule.mem_span_singleton_self v⟩]
      exact LinearEquiv.coord_self ℝ E v hv
    have hproj (x : E) : L x • v = P.projection H hHP.symm x :=
      LinearEquiv.coord_apply_smul ℝ E v hv (P.projectionOnto H hHP.symm x)
    have hL (x : E) : ‖x - L x • v‖ ≤ ‖x‖ := by
      have hx : x - L x • v ∈ H := by
        rw [hproj]
        exact Submodule.sub_projection_mem hHP.symm x
      simpa only [sub_add_cancel] using
        isBirkhoffOrthogonal_def.mp (show IsBirkhoffOrthogonal ℝ (x - L x • v) v from hx) (L x)
    have hnorm (x : E) : ‖L x‖ ≤ (2 / ‖v‖) * ‖x‖ := by
      have hb : ‖L x‖ * ‖v‖ ≤ 2 * ‖x‖ := calc
        _ = ‖x - (x - L x • v)‖ := by rw [sub_sub_cancel, norm_smul]
        _ ≤ ‖x‖ + ‖x - L x • v‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [hL x]
      calc
        ‖L x‖ ≤ (2 * ‖x‖) / ‖v‖ := (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr hb
        _ = _ := by ring
    exact ⟨L.mkContinuous (2 / ‖v‖) hnorm, hLv, hL⟩

end UWCommons.MichaelSelections
