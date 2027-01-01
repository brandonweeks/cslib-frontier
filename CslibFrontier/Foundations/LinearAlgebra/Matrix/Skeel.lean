/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SolvePerturbation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PowPerturbation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Componentwise perturbation of a square system

[GolubVanLoan2013], §2.6.5, Theorem 2.6.3, (2.6.12), p. 91.
The printed δ in the smallness condition is undefined. Following the proof,
we use the common perturbation parameter ε there. Invertibility of A is
explicit since the condition number uses its inverse.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A E : Matrix ι ι ℝ} {x y b f : ι → ℝ} {ε : ℝ}

omit [DecidableEq ι] in
private theorem row_action_le (E : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    |(E *ᵥ x) i| ≤ (∑ j, |E i j|) * ‖x‖ := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, ← Real.norm_eq_abs (x j)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)

omit [DecidableEq ι] in
private theorem residual_bound (hx : A *ᵥ x = b)
    (hε : 0 ≤ ε) (he : ∀ i j, |E i j| ≤ ε * |A i j|) (hf : ∀ i, |f i| ≤ ε * |b i|)
    (y : ι → ℝ) (i : ι) :
    |(f - E *ᵥ y) i| ≤ (∑ j, |A i j|) * (ε * (‖x‖ + ‖y‖)) := by
  subst b
  have hrow : ∑ j, |E i j| ≤ ε * ∑ j, |A i j| := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => he i j
  refine (abs_sub _ _).trans ((add_le_add ((hf i).trans
    (mul_le_mul_of_nonneg_left (row_action_le A x i) hε))
    ((row_action_le E y i).trans (mul_le_mul_of_nonneg_right hrow (norm_nonneg y)))).trans ?_)
  exact le_of_eq (by ring)

private theorem skeel_bound (ha : IsUnit A) (hx : A *ᵥ x = b) (hy : (A + E) *ᵥ y = b + f)
    (hε : 0 ≤ ε) (he : ∀ i j, |E i j| ≤ ε * |A i j|) (hf : ∀ i, |f i| ≤ ε * |b i|) :
    ‖y - x‖ ≤ ‖(A⁻¹).map abs * A.map abs‖ * (ε * (‖x‖ + ‖y‖)) := by
  have hid : y - x = A⁻¹ *ᵥ (f - E *ᵥ y) := by
    rw [add_mulVec] at hy
    have hr : A *ᵥ (y - x) = f - E *ᵥ y := by
      rw [mulVec_sub, hx, eq_sub_of_add_eq hy]
      abel
    rw [← hr, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ha), one_mulVec]
  let M := (A⁻¹).map abs * A.map abs
  rw [hid]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((linfty_opNorm_le_iff (norm_nonneg M)).mp le_rfl i) (by positivity))
  have hM (j : ι) : |M i j| = ∑ k, |A⁻¹ i k| * |A k j| := by
    change abs (∑ k, |A⁻¹ i k| * |A k j|) = _
    exact abs_of_nonneg (sum_nonneg fun _ _ => by positivity)
  simp only [hM]
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul, ← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (residual_bound hx hε he hf y k) (abs_nonneg _)

/-- Theorem 2.6.3. The smallness test uses the ordinary condition number,
while the forward error scales with the potentially smaller Skeel number. -/
theorem solvePerturbation_skeel (ha : IsUnit A) (hx : A *ᵥ x = b) (hb : b ≠ 0)
    (he : ∀ i j, |E i j| ≤ ε * |A i j|) (hf : ∀ i, |f i| ≤ ε * |b i|)
    (hr : ε * (‖A‖ * ‖A⁻¹‖) < 1) :
    let r := ε * (‖A‖ * ‖A⁻¹‖)
    IsUnit (A + E) ∧ ∀ y, (A + E) *ᵥ y = b + f →
      ‖y - x‖ / ‖x‖ ≤ 2 * ε / (1 - r) * ‖(A⁻¹).map abs * A.map abs‖ := by
  intro r
  have hε : 0 ≤ ε := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf i)) (abs_pos.mpr hi)
  have hE : ‖E‖ ≤ ε * ‖A‖ := by
    refine (linfty_opNorm_le_iff (by positivity)).mpr fun i => ?_
    refine (sum_le_sum fun j _ => he i j).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((linfty_opNorm_le_iff (norm_nonneg A)).mp le_rfl i) hε
  have hF : ‖f‖ ≤ ε * ‖b‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    refine (hf i).trans (mul_le_mul_of_nonneg_left ?_ hε)
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm b i
  refine ⟨isUnit_add_of_relative_error (normAddGroupNorm _) (normAddGroupNorm _)
    linfty_opNorm_mulVec ha hE hr, ?_⟩
  intro y hy
  obtain ⟨_, hratio, _⟩ := solvePerturbation_infty ha hx hy hE hF hr
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr fun hz => hb (by simp [← hx, hz])
  have hd : 0 < 1 - r := sub_pos.mpr hr
  refine (div_le_iff₀ hxp).mpr ((skeel_bound ha hx hy hε he hf).trans ?_)
  change ‖y‖ ≤ (1 + r) / (1 - r) * ‖x‖ at hratio
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hratio) hε) (norm_nonneg _)).trans (le_of_eq ?_)
  field_simp
  ring

-- Zero perturbation with a nonzero right side is permitted.
private example (hb : b ≠ 0) (hy : (1 + (0 : Matrix ι ι ℝ)) *ᵥ y = b + 0) :
    ‖y - b‖ / ‖b‖ ≤ 0 := by
  have h := solvePerturbation_skeel (A := 1) (x := b) (ε := 0) (E := 0) (f := 0)
    isUnit_one (by simp) hb (by simp) (by simp) (by simp)
  simpa using h.2 y hy

end Cslib.ForMathlib.Matrix
