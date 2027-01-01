/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.GaxpyCholesky
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Exact size bounds on the Cholesky triangle

[GolubVanLoan2013], §4.2.6, printed p. 165. The strict upper triangle still
contains input entries, so only the extracted lower triangle enters the norm.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-- A successful exact run on positive definite input bounds each stored
factor entry by the square root of the corresponding input diagonal. -/
theorem gaxpyCholesky_bounds {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (ha : A.PosDef) (hb : gaxpyCholesky A n le_rfl = some B) :
    (∀ i j, j ≤ i → B i j ^ 2 ≤ ∑ k ∈ Iic i, B i k ^ 2) ∧
    (∀ i, ∑ k ∈ Iic i, B i k ^ 2 = A i i) ∧
    ‖Matrix.of (fun i j => if j ≤ i then B i j else 0)‖ ^ 2 = ‖A‖ := by
  obtain ⟨C, hc, _, G, ⟨ht, _, he, hg⟩, _⟩ := gaxpyCholesky_full ha
  obtain rfl := Option.some.inj (hc.symm.trans hb)
  refine ⟨fun i j h => single_le_sum (f := fun k => C i k ^ 2)
    (fun k _ => sq_nonneg _) (mem_Iic.mpr h), ?_, ?_⟩
  · intro i
    rw [he, Matrix.mul_apply]
    refine (sum_congr rfl (fun k hk => ?_)).trans
      (sum_subset (subset_univ _) (fun k _ hk => ?_))
    · rw [hg i k (mem_Iic.mp hk), sq, transpose_apply]
    · rw [ht (show OrderDual.toDual k < OrderDual.toDual i from
        lt_of_not_ge (fun h => hk (mem_Iic.mpr h))), zero_mul]
  · have h : Matrix.of (fun i j => if j ≤ i then C i j else 0) = G := by
      ext i j
      rw [of_apply]
      split
      · exact hg i j ‹_›
      · exact (ht (show OrderDual.toDual j < OrderDual.toDual i from lt_of_not_ge ‹_›)).symm
    rw [h, he, ← conjTranspose_eq_transpose_of_trivial, sq]
    simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] using
      (l2_opNorm_conjTranspose_mul_self Gᴴ).symm

end Cslib.LinearAlgebra
