/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.Algebra.BigOperators.InitialSegment
public import CslibFrontier.Algorithms.LinearAlgebra.Cholesky
import Mathlib.Algebra.Order.Star.Real

/-!
# Gaxpy Cholesky factorization

[GolubVanLoan2013], §4.2.5, p. 164, (4.2.9) and Algorithm 4.2.1.
In exact real arithmetic each column update has a strictly positive radicand
for symmetric positive definite input. Only the lower triangle is overwritten.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Finset

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

/-- Residual entry of column j after subtracting contributions of earlier columns. -/
@[expose] noncomputable def choleskyResidual (j i : Fin n) : ℝ :=
  A i j - ∑ k ∈ Iio j, A i k * A j k

/-- First rejected column and the packed buffer before that column. -/
structure CholeskyStop (n : ℕ) where
  /-- Column whose residual diagonal is nonpositive. -/
  column : Fin n
  /-- Completed columns and untouched trailing input. -/
  buffer : Matrix (Fin n) (Fin n) ℝ

/-- Retain the stopped state for constructing a certificate of negative curvature. -/
noncomputable def gaxpyCholeskyRun :
    (k : ℕ) → k ≤ n → Except (CholeskyStop n) (Matrix (Fin n) (Fin n) ℝ)
  | 0, _ => .ok A
  | k + 1, hk =>
    match gaxpyCholeskyRun k (Nat.le_of_succ_le hk) with
    | .error e => .error e
    | .ok B =>
      let j : Fin n := ⟨k, hk⟩
      let v := choleskyResidual B j
      if 0 < v j then
        let d := Real.sqrt (v j)
        .ok (Matrix.of fun i l => if l = j ∧ j ≤ i then v i / d else B i l)
      else .error ⟨j, B⟩

/-- The first k columns of Algorithm 4.2.1. Reject a nonpositive radicand
before taking the square root and dividing the column. -/
@[expose] noncomputable def gaxpyCholesky (k : ℕ) (hk : k ≤ n) :=
  (gaxpyCholeskyRun A k hk).toOption

/-- A rejected pivot and the associated buffer persist through the end of the run. -/
theorem gaxpyCholeskyRun_stop (j : Fin n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hr : gaxpyCholesky A j.val j.isLt.le = some B) (hp : choleskyResidual B j j ≤ 0) :
    gaxpyCholeskyRun A n le_rfl = .error ⟨j, B⟩ := by
  suffices ∀ k (hk : k ≤ n), j.val < k → gaxpyCholeskyRun A k hk = .error ⟨j, B⟩ from
    this n le_rfl j.isLt
  intro k hk hj
  induction k with
  | zero => omega
  | succ k ih =>
    rw [gaxpyCholeskyRun]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h
    · unfold gaxpyCholesky at hr
      cases he : gaxpyCholeskyRun A j.val j.isLt.le with
      | error => simp [he, Except.toOption] at hr
      | ok P =>
        have hP : P = B := by simpa [he, Except.toOption] using hr
        simp [hP, not_lt.mpr hp]
    · rw [ih (by omega) h]

theorem gaxpyCholesky_zero (hk : 0 ≤ n) : gaxpyCholesky A 0 hk = some A := by
  rw [gaxpyCholesky, gaxpyCholeskyRun]; rfl

/-- Unfold a checked step without exposing the recursive implementation. -/
theorem gaxpyCholesky_succ (k : ℕ) (hk : k + 1 ≤ n) :
    gaxpyCholesky A (k + 1) hk = (do
    let B ← gaxpyCholesky A k (Nat.le_of_succ_le hk)
    let j : Fin n := ⟨k, hk⟩
    let v := choleskyResidual B j
    if 0 < v j then
      let d := Real.sqrt (v j)
      return Matrix.of fun i l => if l = j ∧ j ≤ i then v i / d else B i l
    else none) := by
  unfold gaxpyCholesky
  rw [gaxpyCholeskyRun]
  cases gaxpyCholeskyRun A k (Nat.le_of_succ_le hk) with
  | error => rfl
  | ok B =>
    by_cases h : 0 < choleskyResidual B ⟨k, hk⟩ ⟨k, hk⟩ <;>
      simp [Except.toOption, h]

variable {A} {G : Matrix (Fin n) (Fin n) ℝ}

/-- Equation (4.2.9) for every row of column j, including rows above the diagonal. -/
theorem cholesky_column (ht : G.IsLowerTriangular) (he : A = G * Gᵀ) (j i : Fin n) :
    A i j - ∑ k ∈ Iio j, G i k * G j k = G i j * G j j := by
  rw [he, Matrix.mul_apply, Cslib.ForMathlib.Finset.sum_eq_add_sum_Iio j]
  · simp only [transpose_apply, add_sub_cancel_right]
  · intro k hk
    rw [transpose_apply, ht (i := j) (j := k) hk, mul_zero]

private def packedPrefix (A G : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :=
  Matrix.of fun i j => if j.val < k ∧ j ≤ i then G i j else A i j

private theorem residual_prefix (ht : G.IsLowerTriangular) (he : A = G * Gᵀ)
    (j i : Fin n) (hij : j ≤ i) :
    choleskyResidual (packedPrefix A G j.val) j i = G i j * G j j := by
  have hs : (∑ k ∈ Iio j, packedPrefix A G j.val i k * packedPrefix A G j.val j k) =
      ∑ k ∈ Iio j, G i k * G j k := by
    refine sum_congr rfl fun k hk => ?_
    have h := mem_Iio.mp hk
    simp [packedPrefix, h, h.le, h.le.trans hij]
  rw [choleskyResidual, hs, show packedPrefix A G j.val i j = A i j by simp [packedPrefix],
    cholesky_column ht he]

private theorem run_prefix (ht : G.IsLowerTriangular) (hd : ∀ i, 0 < G i i)
    (he : A = G * Gᵀ) (k : ℕ) (hk : k ≤ n) :
    gaxpyCholesky A k hk = some (packedPrefix A G k) := by
  induction k with
  | zero =>
    rw [gaxpyCholesky_zero]
    congr 1
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    have hr := residual_prefix ht he j j le_rfl
    have hp : 0 < choleskyResidual (packedPrefix A G k) j j :=
      hr.symm ▸ mul_pos (hd j) (hd j)
    rw [gaxpyCholesky_succ, ih]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ite_eq_left hp]
    apply congrArg some
    ext i l
    change (if l = j ∧ j ≤ i then choleskyResidual (packedPrefix A G k) j i /
      Real.sqrt (choleskyResidual (packedPrefix A G k) j j) else packedPrefix A G k i l) = _
    split
    · rename_i h
      obtain ⟨rfl, h⟩ := h
      rw [residual_prefix ht he _ _ h, hr, Real.sqrt_mul_self (hd _).le,
        mul_div_cancel_right₀ _ (hd _).ne']
      simp [packedPrefix, h, show j.val = k from rfl]
    · rename_i h
      simp only [packedPrefix, of_apply]
      have hj : j.val = k := rfl
      split_ifs <;> first | rfl | omega

/-- The unique factor determines every intermediate packed matrix. At the
start of column j the checked entry equals the square of the positive pivot. -/
theorem gaxpyCholesky_spec (ha : A.PosDef) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ,
      G.IsLowerTriangular ∧ (∀ i, 0 < G i i) ∧ A = G * Gᵀ ∧
      (∀ k hk, ∃ B, gaxpyCholesky A k hk = some B ∧
        ∀ i j, B i j = if j.val < k ∧ j ≤ i then G i j else A i j) ∧
      (∀ j : Fin n, ∃ B, gaxpyCholesky A j.val j.isLt.le = some B ∧
        0 < choleskyResidual B j j ∧
        ∀ i, j ≤ i → choleskyResidual B j i = G i j * G j j) := by
  obtain ⟨G, ⟨ht, hd, he⟩, _⟩ := existsUnique_cholesky ha
  refine ⟨G, ht, hd, he, fun k hk => ⟨_, run_prefix ht hd he k hk, fun _ _ => rfl⟩,
    fun j => ⟨_, run_prefix ht hd he _ _, ?_, residual_prefix ht he j⟩⟩
  rw [residual_prefix ht he _ _ le_rfl]
  exact mul_pos (hd j) (hd j)

/-- The final lower triangle stores the unique Cholesky factor. All strictly
upper entries retain their original values. -/
theorem gaxpyCholesky_full (ha : A.PosDef) :
    ∃ B, gaxpyCholesky A n le_rfl = some B ∧
      (∀ i j, i < j → B i j = A i j) ∧
      ∃! G : Matrix (Fin n) (Fin n) ℝ,
        G.IsLowerTriangular ∧ (∀ i, 0 < G i i) ∧ A = G * Gᵀ ∧
        ∀ i j, j ≤ i → B i j = G i j := by
  obtain ⟨G, ht, hd, he, hs, _⟩ := gaxpyCholesky_spec ha
  obtain ⟨B, hb, hB⟩ := hs n le_rfl
  refine ⟨B, hb, fun i j h => ?_, G, ⟨ht, hd, he, fun i j h => ?_⟩, ?_⟩
  · simp [hB, not_le.mpr h]
  · simp [hB, h]
  · rintro H ⟨ht', hd', he', _⟩
    exact cholesky_unique ht' hd' ht hd (he'.symm.trans he)

private example (A : Matrix (Fin 0) (Fin 0) ℝ) : gaxpyCholesky A 0 le_rfl = some A := by
  rw [gaxpyCholesky_zero]

private example : gaxpyCholesky (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 le_rfl = none := by
  simp [gaxpyCholesky_succ, gaxpyCholesky_zero, choleskyResidual]

private example : (gaxpyCholesky (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 le_rfl).isSome := by
  obtain ⟨B, hb, _⟩ := gaxpyCholesky_full (A := (1 : Matrix (Fin 2) (Fin 2) ℝ)) PosDef.one
  simp [hb]

end Cslib.LinearAlgebra
