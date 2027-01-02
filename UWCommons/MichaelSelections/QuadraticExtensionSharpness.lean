module

public import UWCommons.MichaelSelections.QuadraticExtensions
public import Mathlib.Analysis.Complex.Circle

import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.Tactic.FinCases
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Sharpness of the square-defect retraction criterion

The compact space of equally weighted empirical measures of three points
of the circle contains the circle as the closed subspace of point masses.
Averaging continuous functions over each triple gives a positive unital
linear extension whose square defect on functions bounded by one is at
most `8 / 9`.

There is no retraction onto the circle of point masses. Composing a
retraction with the triple map would give a continuous symmetric ternary
operation on the circle equal to the identity on the diagonal. On the
fundamental group, symmetry would make the three coordinate generators
have the same image. The diagonal generator would have degree three
times an integer and degree one.

This gives the optimal threshold in the quantitative version of the
quadratic-extension criterion discussed by Arens, *Extensions of
functions in fully normal spaces*, p. 12,
<https://doi.org/10.2140/pjm.1952.2.11>.
-/

public section

open Set Topology Function

namespace UWCommons.MichaelSelections

/-- The circle has no continuous ternary operation invariant on the
three coordinate axes and equal to the identity on the diagonal.
In particular, there is no continuous symmetric ternary mean. -/
theorem not_exists_circle_ternary_mean :
    ¬ ∃ m : C(Fin 3 → Circle, Circle),
      (∀ x, m (fun _ ↦ x) = x) ∧
      ∀ (i j : Fin 3) (x : Circle),
        m (fun k ↦ if k = i then x else 1) = m (fun k ↦ if k = j then x else 1) := by
  rintro ⟨m, hm, hsymm⟩
  let base : Fin 3 → Circle := fun _ ↦ 1
  let γ := Circle.expLoop
  let g : FundamentalGroup Circle 1 := .fromPath (.mk γ)
  let D : Path base base := Path.pi (fun _ ↦ γ)
  let P (i : Fin 3) : Path base base := Path.pi (fun j ↦ if j = i then γ else .refl 1)
  let d : FundamentalGroup (Fin 3 → Circle) base := .fromPath (.mk D)
  let a (i : Fin 3) : FundamentalGroup (Fin 3 → Circle) base := .fromPath (.mk (P i))
  let π (i : Fin 3) : FundamentalGroup (Fin 3 → Circle) base →* FundamentalGroup Circle 1 :=
    FundamentalGroup.map ⟨fun v ↦ v i, continuous_apply i⟩ base
  have π_injective {p q : FundamentalGroup (Fin 3 → Circle) base}
      (h : ∀ i, π i p = π i q) : p = q := by
    change (∀ i, FundamentalGroup.fromPath (Path.Homotopic.proj i p.toPath) =
      FundamentalGroup.fromPath (Path.Homotopic.proj i q.toPath)) at h
    apply CategoryTheory.End.ext
    change p.toPath = q.toPath
    rw [← Path.Homotopic.pi_proj p.toPath, ← Path.Homotopic.pi_proj q.toPath]
    exact congrArg Path.Homotopic.pi (funext fun i ↦ congrArg FundamentalGroup.toPath (h i))
  have hD (i : Fin 3) : π i d = g := by
    change FundamentalGroup.fromPath (Path.Homotopic.proj i (.mk D)) = _
    dsimp only [D]
    rw [← Path.Homotopic.pi_lift, Path.Homotopic.proj_pi]
  have hP (i j : Fin 3) : π j (a i) = if j = i then g else 1 := by
    change FundamentalGroup.fromPath (Path.Homotopic.proj j (.mk (P i))) = _
    dsimp only [P]
    rw [← Path.Homotopic.pi_lift, Path.Homotopic.proj_pi]
    split
    · rfl
    · change FundamentalGroup.fromPath (.mk (.refl (1 : Circle))) =
        FundamentalGroup.fromPath (.refl 1)
      rw [Path.Homotopic.Quotient.mk_refl]
  have hprod : d = a 0 * a 1 * a 2 := by
    apply π_injective
    intro i
    rw [hD, map_mul, map_mul, hP, hP, hP]
    fin_cases i <;> simp
  let M : FundamentalGroup (Fin 3 → Circle) base →* FundamentalGroup Circle 1 :=
    FundamentalGroup.mapOfEq m (hm 1)
  have hMd : M d = g := by
    dsimp only [M]
    rw [FundamentalGroup.mapOfEq_apply]
    apply congrArg FundamentalGroup.fromPath
    change (Path.Homotopic.Quotient.map (.mk D) m).cast _ _ = .mk γ
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply]
    exact hm (γ t)
  have hMa (i j : Fin 3) : M (a i) = M (a j) := by
    dsimp only [M]
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    apply congrArg FundamentalGroup.fromPath
    change (Path.Homotopic.Quotient.map (.mk (P i)) m).cast _ _ =
      (Path.Homotopic.Quotient.map (.mk (P j)) m).cast _ _
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    have hpi (k : Fin 3) (l : Fin 3) :
        P k t l = if l = k then γ t else 1 := by
      change (if l = k then γ else Path.refl (1 : Circle)) t = _
      split <;> rfl
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply]
    rw [show P i t = _ from funext (hpi i), show P j t = _ from funext (hpi j)]
    exact hsymm i j (γ t)
  let e := Circle.fundamentalGroupMulEquiv 1
  have h := congrArg (fun u ↦ (e u).toAdd) hMd
  simp only [hprod, map_mul, hMa 1 0, hMa 2 0] at h
  change (e (M (a 0))).toAdd + (e (M (a 0))).toAdd + (e (M (a 0))).toAdd =
    (e g).toAdd at h
  rw [show e g = Multiplicative.ofAdd 1 from Circle.fundamentalGroupMulEquiv_expLoop] at h
  change _ + _ + _ = (1 : ℤ) at h
  omega

private theorem variance_three_le {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) :
    (a ^ 2 + b ^ 2 + c ^ 2) / 3 - ((a + b + c) / 3) ^ 2 ≤ 8 / 9 := by
  have ordered (a b c : ℝ) (hlo : -1 ≤ a) (hhi : c ≤ 1) (hab : a ≤ b) (hbc : b ≤ c) :
      (a ^ 2 + b ^ 2 + c ^ 2) / 3 - ((a + b + c) / 3) ^ 2 ≤ 8 / 9 := by
    have hgap := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc)
    have hwidth := mul_nonneg (by linarith : 0 ≤ 2 - (c - a)) (by linarith : 0 ≤ 2 + (c - a))
    nlinarith
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ordered a b c ha₁ hc₂ hab hbc
    · rcases le_total a c with hac | hca
      · convert ordered a c b ha₁ hb₂ hac hcb using 1; ring
      · convert ordered c a b hc₁ hb₂ hca hab using 1; ring
  · rcases le_total a c with hac | hca
    · convert ordered b a c hb₁ hc₂ hba hac using 1; ring
    · rcases le_total b c with hbc | hcb
      · convert ordered b c a hb₁ ha₂ hbc hca using 1; ring
      · convert ordered c b a hc₁ ha₂ hcb hba using 1; ring

/-- A compact Hausdorff space with a compact nonretract supporting a
positive unital extension with square defect at most `8 / 9`.
The ambient space is a compact subspace of a real product. -/
theorem exists_positive_extension_at_critical_square_defect :
    ∃ (K : Set (C(Circle, ℝ) → ℝ)) (A : Set K), IsCompact K ∧ IsCompact A ∧
      (¬ ∃ r : C(K, A), ∀ a : A, r a = a) ∧
      ∃ T : C(A, ℝ) →ₗ[ℝ] C(K, ℝ), T 1 = 1 ∧
        (∀ f : C(A, ℝ), (∀ a, 0 ≤ f a) → ∀ x, 0 ≤ T f x) ∧
        (∀ (f : C(A, ℝ)) (a : A), T f a = f a) ∧
        ∀ f : C(A, ℝ), (∀ a, |f a| ≤ 1) → ∀ x, T (f ^ 2) x - (T f x) ^ 2 ≤ 8 / 9 := by
  let avg (v : Fin 3 → Circle) (f : C(Circle, ℝ)) : ℝ := (f (v 0) + f (v 1) + f (v 2)) / 3
  have havg : Continuous avg := continuous_pi fun f ↦
    (((f.continuous.comp (continuous_apply 0)).add (f.continuous.comp (continuous_apply 1))).add
      (f.continuous.comp (continuous_apply 2))).div_const 3
  let K := range avg
  let p : C(Fin 3 → Circle, K) :=
    ⟨rangeFactorization avg, havg.subtype_mk _⟩
  have hp : Surjective p := Set.rangeFactorization_surjective
  let e : C(Circle, K) := ⟨fun x ↦ p (fun _ ↦ x), p.continuous.comp
    (continuous_pi fun _ ↦ continuous_id)⟩
  have heval (x : Circle) (f : C(Circle, ℝ)) : (e x).val f = f x := by
    change (f x + f x + f x) / 3 = f x
    ring
  have heinj : Injective e := by
    intro x y he
    by_contra hne
    obtain ⟨f, hfx, hfy, _⟩ := exists_continuous_zero_one_of_isClosed
      (s := {x}) (t := {y}) isClosed_singleton isClosed_singleton (disjoint_singleton.mpr hne)
    have h := congrArg (fun z : K ↦ z.val f) he
    change (e x).val f = (e y).val f at h
    rw [heval, heval, hfx (mem_singleton _), hfy (mem_singleton _)] at h
    exact zero_ne_one h
  let A : Set K := range e
  let j : Circle ≃ₜ A := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (rangeFactorization e)
      ⟨fun _ _ h ↦ heinj (congrArg Subtype.val h), Set.rangeFactorization_surjective⟩)
    (e.continuous.subtype_mk _)
  have hj (x : Circle) : ((j x : A) : K) = e x := rfl
  refine ⟨K, A, isCompact_range havg, isCompact_range e.continuous, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    apply not_exists_circle_ternary_mean
    refine ⟨⟨fun v ↦ j.symm (r (p v)), j.symm.continuous.comp (r.continuous.comp p.continuous)⟩,
      fun x ↦ ?_, fun i k x ↦ ?_⟩
    · change j.symm (r (e x)) = x
      rw [← hj x, hr, j.symm_apply_apply]
    · change j.symm (r (p (fun l ↦ if l = i then x else 1))) =
        j.symm (r (p (fun l ↦ if l = k then x else 1)))
      congr 2
      apply Subtype.ext
      funext f
      change avg (fun l ↦ if l = i then x else 1) f = avg (fun l ↦ if l = k then x else 1) f
      fin_cases i <;> fin_cases k <;> simp [avg, Fin.isValue, Fin.reduceEq] <;> ring
  · let J : C(Circle, A) := ⟨j, j.continuous⟩
    let F (f : C(A, ℝ)) (z : K) := z.val (f.comp J)
    have hF (f : C(A, ℝ)) : Continuous (F f) :=
      (continuous_apply _).comp continuous_subtype_val
    have hFp (f : C(A, ℝ)) (v : Fin 3 → Circle) :
        F f (p v) = (f (j (v 0)) + f (j (v 1)) + f (j (v 2))) / 3 := rfl
    let T : C(A, ℝ) →ₗ[ℝ] C(K, ℝ) :=
      { toFun := fun f ↦ ⟨F f, hF f⟩
        map_add' := fun f g ↦ ContinuousMap.ext fun z ↦ by
          obtain ⟨v, rfl⟩ := hp z
          change F (f + g) (p v) = F f (p v) + F g (p v)
          simp only [hFp, ContinuousMap.add_apply]
          ring
        map_smul' := fun r f ↦ ContinuousMap.ext fun z ↦ by
          obtain ⟨v, rfl⟩ := hp z
          change F (r • f) (p v) = r * F f (p v)
          simp only [hFp, ContinuousMap.smul_apply, smul_eq_mul]
          ring }
    refine ⟨T, ContinuousMap.ext fun z ↦ ?_, fun f hf z ↦ ?_, fun f a ↦ ?_,
      fun f hf z ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := hp z
      change F 1 (p v) = 1
      rw [hFp]
      norm_num
    · obtain ⟨v, rfl⟩ := hp z
      change 0 ≤ F f (p v)
      rw [hFp]
      exact div_nonneg (add_nonneg (add_nonneg (hf _) (hf _)) (hf _)) (by norm_num)
    · obtain ⟨x, rfl⟩ := j.surjective a
      change F f (j x : K) = f (j x)
      rw [hj]
      exact heval x (f.comp J)
    · obtain ⟨v, rfl⟩ := hp z
      change F (f ^ 2) (p v) - F f (p v) ^ 2 ≤ 8 / 9
      simp only [hFp, ContinuousMap.pow_apply]
      exact variance_three_le (hf _) (hf _) (hf _)

end UWCommons.MichaelSelections
