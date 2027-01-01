/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.PartialPivot
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact row growth with partial pivoting

An exact-arithmetic prerequisite for [GolubVanLoan2013], §3.4.5, pp. 130–131.
Each trailing update at most doubles a uniform bound on absolute row sums.
The growth factor (3.4.8) concerns computed intermediate matrices and requires
a separate rounding analysis.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Equiv Query FlopQuery

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

private theorem trailing_row_le (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    {M : F} (h : ∀ i, ∑ j, |A i j| ≤ M) (p r : Fin (n + 1))
    (hp : |A r 0| ≤ |A p 0|) :
    ∑ j : Fin n, |if A p 0 = 0 then A r j.succ
      else A r j.succ - (if A p 0 = 0 then 0 else A r 0 / A p 0) * A p j.succ| ≤
      2 * M := by
  have ht (i : Fin (n + 1)) : ∑ j : Fin n, |A i j.succ| ≤ M := by
    have hs := h i
    rw [Fin.sum_univ_succ] at hs
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hs
  rw [two_mul]
  apply le_trans _ (add_le_add (ht r) (ht p))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases hz : A p 0 = 0
  · simp [hz]
  simp only [hz, ite_false]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_div]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (abs_pos.mpr hz)).mpr hp)

/-- Row i of the returned upper factor has absolute sum at most 2^i times
the input row bound. The proof also covers ties and skipped zero columns. -/
theorem partialPivotLU_row_le (A : Matrix (Fin n) (Fin n) F) {M : F}
    (h : ∀ i, ∑ j, |A i j| ≤ M) (i : Fin n) :
    ∑ j, |packedUpper ((partialPivotLU A).eval honest).packed i j| ≤ 2 ^ i.val * M := by
  induction n generalizing M with
  | zero => exact i.elim0
  | succ n ih =>
    let s := tracedArgmax (fun i => |A i 0|) (0 :: (List.finRange n).map Fin.succ)
    let p := s.1.getD 0
    have hp (i : Fin (n + 1)) : |A i 0| ≤ |A p 0| := by
      apply tracedArgmax_max (fun i => |A i 0|) 0 ((List.finRange n).map Fin.succ)
      cases i using Fin.cases <;> simp
    let B := Matrix.of fun i j : Fin n =>
      let r := swap 0 p i.succ
      if A p 0 = 0 then A r j.succ
      else A r j.succ - (if A p 0 = 0 then 0 else A r 0 / A p 0) * A p j.succ
    have hb (i : Fin n) : ∑ j, |B i j| ≤ 2 * M :=
      trailing_row_le A h p (swap 0 p i.succ) (hp _)
    rw [(partialPivotLU_succ A).1]
    cases i using Fin.cases with
    | zero => simpa [packedUpper] using h p
    | succ i =>
      rw [Fin.sum_univ_succ]
      simpa only [packedUpper, of_apply, Fin.cons_succ, Fin.succ_lt_succ_iff, Fin.succ_pos,
        ite_true, abs_zero, zero_add, Fin.val_succ, pow_succ, mul_assoc] using ih B hb i

attribute [local instance] Matrix.linftyOpNormedAddCommGroup

/-- The induced infinity norm of the exact upper factor grows by at most
2^(n−1), without dividing by the norm of a possibly zero input. -/
theorem partialPivotLU_norm_le (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖packedUpper ((partialPivotLU A).eval honest).packed‖ ≤ 2 ^ (n - 1) * ‖A‖ := by
  have h (i : Fin n) : ∑ j, |A i j| ≤ ‖A‖ := by
    have hs : ∑ j, ‖A i j‖₊ ≤ ‖A‖₊ := by
      rw [linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun k => ∑ j, ‖A k j‖₊) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr hs)
  let C : NNReal := ⟨2 ^ (n - 1) * ‖A‖, by positivity⟩
  change ‖packedUpper ((partialPivotLU A).eval honest).packed‖₊ ≤ C
  rw [linfty_opNNNorm_def]
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
  exact (partialPivotLU_row_le A h i).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (norm_nonneg A))

-- All active columns are tied at zero. No positive input norm is needed.
private example (k : ℕ) :
    let A : Matrix (Fin k) (Fin k) ℝ := 0
    packedUpper ((partialPivotLU A).eval honest).packed = 0 := by
  apply norm_le_zero_iff.mp
  simpa using partialPivotLU_norm_le (0 : Matrix (Fin k) (Fin k) ℝ)

end Cslib.LinearAlgebra
