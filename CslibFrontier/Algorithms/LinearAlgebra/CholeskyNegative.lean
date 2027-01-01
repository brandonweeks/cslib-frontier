/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.CholeskySuccess
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Algorithms.LinearAlgebra.FieldElimination
import CslibFrontier.Foundations.Algebra.BigOperators.InitialSegment
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FinCases

/-!
# Negative curvature from a stopped Cholesky run

[GolubVanLoan2013], P4.2.7, p. 174. Complete the processed lower columns
with identity columns and solve the transposed system against the pivot
basis vector. The resulting quadratic value equals the rejected radicand.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Finset NormedSpace

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

private noncomputable def completion (B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :=
  Matrix.of fun i k => if k < j then if k ≤ i then B i k else 0 else if i = k then 1 else 0

private theorem solve_quad (ha : A.IsSymm) (j : Fin n)
    (hr : gaxpyCholesky A j.val j.isLt.le = some B) :
    let x := backSubstitute (completion B j)ᵀ (Pi.single j 1)
    x j = 1 ∧ x ⬝ᵥ A *ᵥ x = choleskyResidual B j j := by
  intro x
  let L := completion B j
  obtain ⟨hu, hp⟩ := gaxpyCholesky_prefix_entries hr
  have ht : L.IsLowerTriangular := by
    intro i k h
    have hik : i < k := h
    simp [L, completion, not_le.mpr hik, hik.ne]
  have hd (i) : Lᵀ i i ≠ 0 := by
    by_cases hi : i < j
    · simpa [L, completion, hi] using (hp i hi).1.ne'
    · simp [L, completion, hi]
  have hx : Lᵀ *ᵥ x = Pi.single j 1 :=
    mulVec_backSubstitute _ _ (fun i k h => ht (i := k) (j := i) h) hd
  have hs (i) (hi : j ≤ i) : x i = (Pi.single j 1 : Fin n → ℝ) i := by
    have h := congrFun hx i
    simpa [mulVec, dotProduct, L, completion, not_lt.mpr hi] using h
  have hj : x j = 1 := by simpa using hs j le_rfl
  have select (y : Fin n → ℝ) (hy : ∀ i, i < j → y i = 0) : x ⬝ᵥ y = y j := by
    rw [dotProduct, sum_eq_single j, hj, one_mul]
    · intro i _ hi
      rcases hi.lt_or_gt with h | h
      · rw [hy i h, mul_zero]
      · simp [hs i h.le, hi]
    · simp
  let R := A - L * Lᵀ
  have hz (i k : Fin n) (hk : k < j) (hi : k ≤ i) : R i k = 0 := by
    rw [show R = A - L * Lᵀ from rfl, Matrix.sub_apply, sub_eq_zero, Matrix.mul_apply,
      Cslib.ForMathlib.Finset.sum_eq_add_sum_Iio k _
        (fun l hl => by rw [transpose_apply, ht (i := k) (j := l) hl, mul_zero]),
      (hp k hk).2 i hi]
    congr 1
    · simp [L, completion, hk, hi]
    · refine sum_congr rfl fun l hl => ?_
      have hlk := mem_Iio.mp hl
      simp [L, completion, hlk.trans hk, hlk.le, hlk.le.trans hi]
  have hsym (i k) : R i k = R k i := by
    simp only [R, Matrix.sub_apply, Matrix.mul_apply, transpose_apply, ha.apply k i]
    simp [mul_comm]
  have hq : x ⬝ᵥ R *ᵥ x = R j j := by
    rw [select]
    · change R j ⬝ᵥ x = _
      rw [dotProduct_comm, select _ (fun i hi => hz j i hi hi.le)]
    · intro i hi
      change ∑ k, R i k * x k = 0
      refine sum_eq_zero fun k _ => ?_
      rcases le_total i k with h | h
      · rw [hsym, hz k i hi h, zero_mul]
      · rw [hz i k (h.trans_lt hi) h, zero_mul]
  have hdiag : R j j = choleskyResidual B j j - 1 := by
    unfold R
    rw [Matrix.sub_apply, Matrix.mul_apply, Cslib.ForMathlib.Finset.sum_eq_add_sum_Iio j _
      (fun l hl => by rw [transpose_apply, ht (i := j) (j := l) hl, mul_zero])]
    have he : (∑ l ∈ Iio j, L j l * Lᵀ l j) = ∑ l ∈ Iio j, B j l * B j l := by
      refine sum_congr rfl fun l hl => ?_
      have h := mem_Iio.mp hl
      simp [L, completion, h, h.le]
    rw [he, choleskyResidual, hu j le_rfl]
    simp [L, completion]
    ring
  refine ⟨hj, ?_⟩
  rw [hdiag] at hq
  unfold R at hq
  rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, hx, dotProduct_mulVec x L,
    ← mulVec_transpose, hx] at hq
  simpa using hq

/-- Return the packed factor on success, a unit witness on a negative pivot,
and no witness on a zero pivot. The first rejected buffer is reused directly. -/
noncomputable def choleskyWithWitness (A : Matrix (Fin n) (Fin n) ℝ) :
    Except (Option (EuclideanSpace ℝ (Fin n))) (Matrix (Fin n) (Fin n) ℝ) :=
  match gaxpyCholeskyRun A n le_rfl with
  | .ok G => .ok G
  | .error ⟨j, P⟩ =>
    if choleskyResidual P j j < 0 then
      let x := backSubstitute (completion P j)ᵀ (Pi.single j 1)
      .error (some (normalize (WithLp.toLp 2 x)))
    else .error none

/-- Erasing failure details recovers the original checked algorithm. -/
theorem choleskyWithWitness_toOption (A : Matrix (Fin n) (Fin n) ℝ) :
    (choleskyWithWitness A).toOption = gaxpyCholesky A n le_rfl := by
  unfold choleskyWithWitness gaxpyCholesky
  cases gaxpyCholeskyRun A n le_rfl with
  | ok => rfl
  | error e =>
    cases e
    simp only
    split <;> rfl

/-- P4.2.7. At every encountered negative radicand the run stops with
a Euclidean unit vector of strictly negative quadratic value. -/
theorem choleskyWithWitness_negative (ha : A.IsSymm) (j : Fin n)
    (hr : gaxpyCholesky A j.val j.isLt.le = some B) (hn : choleskyResidual B j j < 0) :
    ∃ y : EuclideanSpace ℝ (Fin n), choleskyWithWitness A = .error (some y) ∧
      ‖y‖ = 1 ∧ y.ofLp ⬝ᵥ A *ᵥ y.ofLp < 0 := by
  let x := backSubstitute (completion B j)ᵀ (Pi.single j 1)
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  obtain ⟨hj, hq⟩ := solve_quad ha j hr
  have hv : v ≠ 0 := by
    intro h
    have hz : x j = 0 := congrArg (fun u : EuclideanSpace ℝ (Fin n) => u j) h
    exact one_ne_zero (hj.symm.trans hz)
  refine ⟨normalize v, ?_, norm_normalize hv, ?_⟩
  · rw [choleskyWithWitness, gaxpyCholeskyRun_stop A j hr hn.le]
    simp [hn, v, x]
  · let c := ‖v‖⁻¹
    have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hv)
    change (c • x) ⬝ᵥ A *ᵥ (c • x) < 0
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hc (hq.trans_lt hn))

/-- A zero pivot also stops the algorithm but does not imply negative curvature. -/
theorem choleskyWithWitness_zero (j : Fin n)
    (hr : gaxpyCholesky A j.val j.isLt.le = some B) (hz : choleskyResidual B j j = 0) :
    choleskyWithWitness A = .error none := by
  rw [choleskyWithWitness, gaxpyCholeskyRun_stop A j hr hz.le]
  simp [hz]

-- Both input diagonals are positive. Elimination makes the second pivot negative.
private example :
    let M := !![(1 : ℝ), 2; 2, 1]
    ∃ y : EuclideanSpace ℝ (Fin 2), choleskyWithWitness M = .error (some y) ∧
      ‖y‖ = 1 ∧ y.ofLp ⬝ᵥ M *ᵥ y.ofLp < 0 := by
  intro M
  have hs : M.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h0 : Iio (0 : Fin 2) = ∅ := by decide
  have h1 : Iio (1 : Fin 2) = {0} := by decide
  have hr : gaxpyCholesky M (1 : Fin 2).val (by decide) = some M := by
    change gaxpyCholesky M (0 + 1) _ = _
    rw [gaxpyCholesky_succ, gaxpyCholesky_zero]
    norm_num [M, choleskyResidual, h0]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  exact choleskyWithWitness_negative hs 1 hr (by norm_num [choleskyResidual, h1, M])

private example : choleskyWithWitness (0 : Matrix (Fin 1) (Fin 1) ℝ) = .error none := by
  apply choleskyWithWitness_zero (B := 0) 0
  · exact gaxpyCholesky_zero _ _
  · simp [choleskyResidual]

end Cslib.LinearAlgebra
