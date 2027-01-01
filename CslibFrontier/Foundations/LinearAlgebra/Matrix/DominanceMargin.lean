/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Mathlib/LinearAlgebra/Matrix/Gershgorin.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Inverse bounds from strict diagonal dominance

[GolubVanLoan2013], §4.1.1, Theorem 4.1.2 and (4.1.3), p. 156, P4.1.2, p. 158.
The operator infinity norm is the maximum absolute row sum. Taking it on the
transpose gives the maximum absolute column sum, the textbook matrix one-norm.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {δ : ℝ}

/-- A row margin controls the expansion of every vector in the infinity norm. -/
theorem mul_le_norm_mulVec_of_row_margin
    (h : ∀ i, δ ≤ ‖A i i‖ - ∑ j ∈ univ.erase i, ‖A i j‖) (x : ι → ℝ) :
    δ * ‖x‖ ≤ ‖A *ᵥ x‖ := by
  cases isEmpty_or_nonempty ι with
  | inl he => simp [Subsingleton.elim x 0]
  | inr he =>
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => ‖x j‖) univ_nonempty
    have hx : ‖x i‖ = ‖x‖ := le_antisymm (norm_le_pi_norm x i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (mem_univ j))
    have hoff : ‖∑ j ∈ univ.erase i, A i j * x j‖ ≤
        (∑ j ∈ univ.erase i, ‖A i j‖) * ‖x‖ := by
      rw [sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right (h i) (norm_nonneg x)).trans ?_
    rw [sub_mul, sub_le_iff_le_add, ← hx, ← norm_mul, hx]
    have heq : A i i * x i = (A *ᵥ x) i - ∑ j ∈ univ.erase i, A i j * x j := by
      rw [sum_erase_eq_sub (mem_univ i)]
      exact (sub_sub_cancel _ _).symm
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ i) hoff)

/-- P4.1.2. A uniform positive row margin bounds the inverse maximum row sum. -/
theorem norm_inv_le_of_row_margin (hd : 0 < δ)
    (h : ∀ i, δ ≤ ‖A i i‖ - ∑ j ∈ univ.erase i, ‖A i j‖) :
    A.det ≠ 0 ∧ ‖A⁻¹‖ ≤ δ⁻¹ := by
  have ha : A.det ≠ 0 := det_ne_zero_of_sum_row_lt_diag fun i => sub_pos.mp (hd.trans_le (h i))
  refine ⟨ha, ?_⟩
  rw [linfty_opNorm_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hd.le) fun x => ?_
  change ‖A⁻¹ *ᵥ x‖ ≤ _
  rw [le_inv_mul_iff₀ hd]
  simpa only [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),
    one_mulVec] using mul_le_norm_mulVec_of_row_margin h (A⁻¹ *ᵥ x)

/-- Theorem 4.1.2 with any uniform positive column margin, also valid at order zero. -/
theorem norm_transpose_inv_le_of_col_margin (hd : 0 < δ)
    (h : ∀ j, δ ≤ ‖A j j‖ - ∑ i ∈ univ.erase j, ‖A i j‖) :
    A.det ≠ 0 ∧ ‖A⁻¹ᵀ‖ ≤ δ⁻¹ := by
  rw [transpose_nonsing_inv, ← det_transpose]
  exact norm_inv_le_of_row_margin hd h

/-- Equation (4.1.3) uses the minimum of the individual column margins. -/
theorem norm_transpose_inv_le_of_min_col_margin [Nonempty ι] (A : Matrix ι ι ℝ) :
    let d := univ.inf' univ_nonempty fun j => ‖A j j‖ - ∑ i ∈ univ.erase j, ‖A i j‖
    0 < d → A.det ≠ 0 ∧ ‖A⁻¹ᵀ‖ ≤ d⁻¹ :=
  fun hd => norm_transpose_inv_le_of_col_margin hd fun j => inf'_le _ (mem_univ j)

/-- The same minimum specialization for the row margin of P4.1.2. -/
theorem norm_inv_le_of_min_row_margin [Nonempty ι] (A : Matrix ι ι ℝ) :
    let d := univ.inf' univ_nonempty fun i => ‖A i i‖ - ∑ j ∈ univ.erase i, ‖A i j‖
    0 < d → A.det ≠ 0 ∧ ‖A⁻¹‖ ≤ d⁻¹ :=
  fun hd => norm_inv_le_of_row_margin hd fun i => inf'_le _ (mem_univ i)

-- The identity has column margin one and attains the inverse bound.
private example [Nonempty ι] :
    let I := (1 : Matrix ι ι ℝ)
    (∀ j, (1 : ℝ) ≤ ‖I j j‖ - ∑ i ∈ univ.erase j, ‖I i j‖) ∧
      ‖I⁻¹ᵀ‖ = (1 : ℝ)⁻¹ := by
  intro I
  constructor
  · intro j
    have hz : ∑ i ∈ univ.erase j, ‖I i j‖ = 0 := by
      refine sum_eq_zero fun i hi => ?_
      simp [I, (mem_erase.mp hi).1]
    rw [hz]
    simp [I]
  · simp [I]

-- At order zero the uniform estimate needs no minimum over an empty set.
private example (A : Matrix (Fin 0) (Fin 0) ℝ) (hd : 0 < δ) :
    A.det ≠ 0 ∧ ‖A⁻¹‖ ≤ δ⁻¹ :=
  norm_inv_le_of_row_margin hd fun i => i.elim0

end Cslib.ForMathlib.Matrix
