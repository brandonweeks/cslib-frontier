/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Off-diagonal row sums after one pivot

The triangle inequality used in [GolubVanLoan2013], §4.1.1, p. 155, applied
to rows. Only the pivot row needs to be diagonally dominant.
-/

public section

namespace Cslib.ForMathlib.Matrix

open Finset

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m : ℕ}

/-- The new off-diagonal sum plus the size of the diagonal correction is
bounded by the old off-diagonal sum. -/
theorem schur_row_sum_le (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (hp : A 0 0 ≠ 0) (h : ∑ j ∈ univ.erase 0, |A 0 j| ≤ |A 0 0|) (i : Fin m) :
    (∑ j ∈ univ.erase i, |A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ|) +
      |A i.succ 0 * (A 0 0)⁻¹ * A 0 i.succ| ≤ ∑ j ∈ univ.erase i.succ, |A i.succ j| := by
  have h0 : ∑ j : Fin m, |A 0 j.succ| ≤ |A 0 0| := by
    linarith [Fin.sum_univ_succ (fun k : Fin (m + 1) => |A 0 k|),
      add_sum_erase univ (fun k : Fin (m + 1) => |A 0 k|) (mem_univ 0)]
  have hb : ∑ j : Fin m, |A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ| ≤ |A i.succ 0| := by
    simp only [abs_mul, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left h0 (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans ?_
    rw [abs_inv, mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hp), mul_one]
  refine (add_le_add_left (sum_le_sum (fun j _ => abs_sub (A i.succ j.succ)
    (A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ))) _).trans ?_
  rw [sum_add_distrib, add_assoc, sum_erase_add _ _ (mem_univ i)]
  linarith [Fin.sum_univ_succ (fun k : Fin (m + 1) => |A i.succ k|),
    add_sum_erase univ (fun k : Fin (m + 1) => |A i.succ k|) (mem_univ i.succ),
    add_sum_erase univ (fun j : Fin m => |A i.succ j.succ|) (mem_univ i)]

end Cslib.ForMathlib.Matrix
