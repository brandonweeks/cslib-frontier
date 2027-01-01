/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.StrictUpperTriangular
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CoinStep
import Mathlib.Tactic.Ring

/-!
# Inverse growth for unit lower triangular matrices

[GolubVanLoan2013], P3.1.2, p. 110. For the all-ones strict lower triangle
the geometric series has exponentially growing subdiagonals.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset
open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

/-- The finite series terminates at the matrix order, including order zero. -/
theorem inv_one_sub_strictLower {R : Type*} [CommRing R] (N : Matrix (Fin n) (Fin n) R)
    (h : Nᵀ.IsStrictUpperTriangular) :
    (1 - N)⁻¹ = ∑ k ∈ range n, N ^ k := by
  have hz : N ^ n = 0 := by
    apply transpose_injective
    rw [transpose_pow, strictUpper_pow_eq_zero h, transpose_zero]
  exact inv_one_sub_eq_sum_pow hz

private def entry (i j : ℕ) : ℝ :=
  if i = j then 1 else if j < i then 2 ^ (i - j - 1) else 0

private theorem colSum (i j : ℕ) :
    ∑ k ∈ range i, entry k j = if j < i then 2 ^ (i - j - 1) else 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, ih]
    rcases lt_trichotomy i j with h | h | h
    · simp [entry, h.ne, not_lt.mpr h.le, not_le.mpr h]
    · subst j
      simp [entry]
    · simp only [entry, h.ne', h, Nat.lt_succ_of_lt h, ite_false, ite_true]
      rw [show i + 1 - j - 1 = i - j - 1 + 1 by omega, pow_succ]
      ring

/-- The entries below the diagonal are constant along each subdiagonal. -/
theorem inv_one_sub_lowerOnes_apply (N : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, N i j = if j < i then 1 else 0) (i j : Fin n) :
    (1 - N)⁻¹ i j = if i = j then 1 else if j < i then 2 ^ (i.val - j.val - 1) else 0 := by
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r s => entry r.val s.val
  have hx : (1 - N) * X = 1 := by
    rw [sub_mul, one_mul]
    ext r s
    have hs : (N * X) r s = ∑ k ∈ range r.val, entry k s.val := by
      rw [Matrix.mul_apply]
      simp only [h, ite_mul, one_mul, zero_mul, X, Matrix.of_apply, Fin.lt_def]
      rw [Fin.sum_univ_eq_sum_range (fun k => if k < r.val then entry k s.val else 0),
        ← sum_filter]
      congr 1
      ext a
      simp only [mem_filter, mem_range]
      omega
    rw [Matrix.sub_apply, hs, colSum, Matrix.one_apply]
    simp only [X, Matrix.of_apply, entry, Fin.ext_iff]
    split
    · rename_i he
      simp [he]
    · exact sub_self _
  rw [inv_eq_right_inv hx]
  simp only [X, Matrix.of_apply, entry, Fin.ext_iff, Fin.lt_def]

/-- Column sums used in the infinity condition number of the transposed example
[GolubVanLoan2013], (2.6.9), p. 89. -/
theorem inv_one_sub_lowerOnes_colSum (N : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, N i j = if j < i then 1 else 0) (j : Fin n) :
    ∑ i, |(1 - N)⁻¹ i j| = 2 ^ (n - j.val - 1) := by
  have he (i : Fin n) : |(1 - N)⁻¹ i j| = entry i.val j.val := by
    rw [inv_one_sub_lowerOnes_apply N h]
    simp only [entry, Fin.ext_iff, Fin.lt_def]
    split_ifs <;> simp
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => entry i j.val), colSum, ite_eq_left j.isLt]

private theorem lastRow (n : ℕ) :
    3 * (∑ j : Fin n, entry n j.val ^ 2) = 4 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, mul_add]
    have he (j : Fin n) : entry (n + 1) j.succ.val = entry n j.val := by
      simp [entry, j.isLt, ne_of_gt j.isLt]
    simp_rw [he]
    rw [ih]
    simp only [Fin.val_zero, entry, Nat.succ_ne_zero, ite_false, Nat.zero_lt_succ, ite_true,
      Nat.sub_zero, Nat.add_sub_cancel, pow_succ (4 : ℝ)]
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    ring

private theorem totalSquares (n : ℕ) :
    9 * (∑ i : Fin n, ∑ j : Fin n, entry i.val j.val ^ 2) = 4 ^ n + 6 * n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he (i : Fin n) : (∑ j : Fin (n + 1), entry i.castSucc.val j.val ^ 2) =
        ∑ j : Fin n, entry i.val j.val ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      simp [entry, i.isLt.ne, not_lt.mpr i.isLt.le]
    rw [Fin.sum_univ_castSucc, mul_add]
    simp_rw [he]
    rw [ih, Fin.val_last, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, show entry n n = 1 by simp [entry]]
    rw [mul_add, show (9 : ℝ) = 3 * 3 by norm_num, mul_assoc, lastRow]
    push_cast
    ring

/-- The inverse has exponential Frobenius norm despite unit diagonal and bounded entries
in the original triangular matrix. -/
theorem inv_one_sub_lowerOnes_frobenius (N : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, N i j = if j < i then 1 else 0) :
    ‖(1 - N)⁻¹‖ = Real.sqrt ((4 ^ n + 6 * (n : ℝ) - 1) / 9) := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  apply congrArg Real.sqrt
  have he (i j : Fin n) : (1 - N)⁻¹ i j = entry i.val j.val := by
    simp only [inv_one_sub_lowerOnes_apply N h, entry, Fin.ext_iff, Fin.lt_def]
  simp only [he, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact (eq_div_iff (by norm_num : (9 : ℝ) ≠ 0)).mpr ((mul_comm _ _).trans (totalSquares n))

end Cslib.ForMathlib.Matrix
