/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Arith.TriangularProduct
public import CslibFrontier.Algorithms.LinearAlgebra.PackedLU
public import CslibFrontier.Algorithms.LinearAlgebra.KernelRoundoff
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinity norm of the absolute factor product

[GolubVanLoan2013], P3.3.2, p. 125. Sum upper rows, then apply the unit lower
factor. Absolute values and the maximum are outside the arithmetic query count.
-/

public section

namespace Cslib.Query

open Matrix Finset ArithQuery Cslib.LinearAlgebra

variable {S : Type} {n : ℕ}

private def rowSum (x : Fin n → S) : List (Fin n) → S → FreeM (ArithQuery S) S
  | [], c => pure c
  | i :: is, c => do rowSum x is (← doAdd c (x i))

private theorem rowSum_eval [Ring S] (x : Fin n → S) (is : List (Fin n)) (c : S) :
    (rowSum x is c).eval honest = c + (is.map x).sum := by
  induction is generalizing c with
  | nil => simp [rowSum]
  | cons i is ih =>
    simp only [rowSum, FreeM.eval_bind, doAdd, FreeM.eval_lift, honest, ih, List.map_cons,
      List.sum_cons, add_assoc]

private theorem rowSum_cost (o : {ι : Type} → ArithQuery S ι → ι) (a b : ℕ)
    (x : Fin n → S) (is : List (Fin n)) (c : S) :
    (rowSum x is c).cost o (weight a b) = is.length * a := by
  induction is generalizing c with
  | nil => simp [rowSum]
  | cons i is ih =>
    simp only [rowSum, FreeM.cost_bind, doAdd, FreeM.cost_lift, weight, ih, List.length_cons]
    ring

/-- Compute row sums of the factor product from packed entries. Pass the entrywise
absolute value of the packed array to compute the absolute factor product. -/
def packedRowSums (P : Matrix (Fin n) (Fin n) S) := do
  let y ← FreeM.tabulate n fun i => rowSum (P i) ((Ioi i).sort (· ≤ ·)) (P i i)
  FreeM.tabulate n fun i => indexedDotUpdate (P i) y ((Iio i).sort (· ≤ ·)) (y i)

theorem eval_packedRowSums [Ring S] (P : Matrix (Fin n) (Fin n) S) (i : Fin n) :
    (packedRowSums P).eval honest i = ∑ j, (packedLower P * packedUpper P) i j := by
  have upper (k : Fin n) :
      (rowSum (P k) ((Ioi k).sort (· ≤ ·)) (P k k)).eval honest = ∑ j, packedUpper P k j := by
    rw [rowSum_eval, ← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset,
      ← sum_subset (subset_univ (Ici k)) (f := packedUpper P k)
        (fun j _ hj => by simp [packedUpper, lt_of_not_ge (mt mem_Ici.mpr hj)]),
      ← insert_Ioi, sum_insert (by simp)]
    simp only [packedUpper, of_apply, lt_self_iff_false, ite_false]
    congr 1
    exact sum_congr rfl fun j hj => (ite_eq_right (not_lt_of_ge (mem_Ioi.mp hj).le)).symm
  rw [packedRowSums, FreeM.eval_bind, FreeM.eval_tabulate, FreeM.eval_tabulate]
  dsimp only
  rw [eval_indexedDotUpdate, ← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset]
  simp_rw [upper, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [← sum_subset (subset_univ (Iic i))
    (f := fun k => packedLower P i k * ∑ j, packedUpper P k j)
    (fun k _ hk => by
      have ht : i < k := lt_of_not_ge (mt mem_Iic.mpr hk)
      simp [packedLower, ht.not_gt, ht.ne]), ← insert_Iio, sum_insert (by simp)]
  simp only [packedLower, of_apply, lt_self_iff_false, ite_false, ite_true, one_mul]
  congr 1
  exact sum_congr rfl fun k hk => by rw [ite_eq_left (mem_Iio.mp hk)]

theorem cost_packedRowSums (o : {ι : Type} → ArithQuery S ι → ι) (a b : ℕ)
    (P : Matrix (Fin n) (Fin n) S) :
    (packedRowSums P).cost o (weight a b) = n * (n - 1) / 2 * (2 * a + b) := by
  have hv : (∑ i : Fin n, i.val) = n * (n - 1) / 2 := by
    simpa using (Fin.sum_univ_eq_sum_range (fun i => i) n).trans (Finset.sum_range_id n)
  have hr : (∑ i : Fin n, (n - 1 - i.val)) = n * (n - 1) / 2 := by
    rw [← hv]
    simpa [Fin.val_rev, Nat.sub_sub, Nat.add_comm] using
      (Equiv.sum_comp Fin.revPerm (fun i : Fin n => i.val))
  simp only [packedRowSums, FreeM.cost_bind, FreeM.cost_tabulate, rowSum_cost,
    cost_indexedDotUpdate, length_sort, Fin.card_Ioi, Fin.card_Iio, ← Finset.sum_mul, hr, hv]
  ring

attribute [local instance] Matrix.linftyOpNormedAddCommGroup

/-- The maximum absolute output is exactly the induced infinity norm. -/
theorem norm_eval_packedRowSums (P : Matrix (Fin n) (Fin n) ℝ) :
    ‖(packedRowSums (P.map abs)).eval honest‖ =
      ‖(packedLower P).map abs * (packedUpper P).map abs‖ := by
  have hl : packedLower (P.map abs) = (packedLower P).map abs := by
    ext i j
    simp [packedLower, apply_ite abs]
  have hu : packedUpper (P.map abs) = (packedUpper P).map abs := by
    ext i j
    simp [packedUpper, apply_ite abs]
  rw [Pi.norm_def, Matrix.linfty_opNorm_def]
  congr 1
  apply Finset.sup_congr rfl
  intro i _
  rw [eval_packedRowSums, hl, hu]
  apply NNReal.eq
  simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
  have hp (j : Fin n) : 0 ≤ ((packedLower P).map abs * (packedUpper P).map abs) i j := by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [abs_of_nonneg (sum_nonneg fun j _ => hp j)]
  exact sum_congr rfl fun j _ => (abs_of_nonneg (hp j)).symm

/-- P3.3.2(b). The dot-product order even gives leading coefficient n instead
of 2n. This bound concerns forming the product, not the row-sum algorithm. -/
theorem rounded_absolute_product_le (L U : Matrix (Fin n) (Fin n) ℝ)
    (δ ε : Fin n → Fin n → Fin n → ℝ) {u : ℝ} (hn : n * u ≤ 0.01)
    (hd : ∀ i j k, |δ i j k| ≤ u) (he : ∀ i j k, k.val ≠ 0 → |ε i j k| ≤ u) (i j : Fin n) :
    roundedMul (L.map abs) (U.map abs) δ ε i j ≤
      (1 + n * u + (n * u) ^ 2) * (L.map abs * U.map abs) i j := by
  have h := (abs_le.mp (roundedMul_error_le (L.map abs) (U.map abs) δ ε hn hd he i j)).2
  have ha (M : Matrix (Fin n) (Fin n) ℝ) : (M.map abs).map abs = M.map abs := by
    ext
    simp
  rw [ha, ha] at h
  linarith

end Cslib.Query
