/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Algorithms.LinearAlgebra.LUUniqueness
import Mathlib.Algebra.Order.Star.Real

/-!
# Cholesky factorization

[GolubVanLoan2013], §4.2.3, Theorem 4.2.7, printed p. 163.
Rescale the columns of the unit lower LDL factor. For uniqueness reverse
the scaling and compare the resulting upper factors by LU uniqueness.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {n : ℕ} {G H : Matrix (Fin n) (Fin n) ℝ}

private theorem normalize (hG : G.IsLowerTriangular) (hg : ∀ i, 0 < G i i) :
    let L := G * diagonal fun i => (G i i)⁻¹
    let U := diagonal G.diag * Gᵀ
    L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular ∧ L * U = G * Gᵀ := by
  refine ⟨fun i j h => ?_, fun i => ?_, fun i j h => ?_, ?_⟩
  · rw [mul_diagonal, hG h, zero_mul]
  · rw [mul_diagonal, mul_inv_cancel₀ (hg i).ne']
  · rw [diagonal_mul, transpose_apply, hG (show OrderDual.toDual i < OrderDual.toDual j from h),
      mul_zero]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc G, diagonal_mul_diagonal]
    simp [diag_apply, (hg _).ne']

theorem cholesky_unique (hG : G.IsLowerTriangular) (hg : ∀ i, 0 < G i i)
    (hH : H.IsLowerTriangular) (hh : ∀ i, 0 < H i i) (he : G * Gᵀ = H * Hᵀ) : G = H := by
  obtain ⟨hl, hd, hu, hp⟩ := normalize hG hg
  obtain ⟨hl', hd', hu', hp'⟩ := normalize hH hh
  have h := (lu_unique hl hd hu hl' hd' hu' (hp.trans (he.trans hp'.symm)) (fun i _ => by
    rw [diagonal_mul, diag_apply, transpose_apply]
    exact (mul_pos (hg i) (hg i)).ne')).2
  have heq (i j) := congrArg (fun U : Matrix (Fin n) (Fin n) ℝ => U i j) h
  simp only [diagonal_mul, diag_apply, transpose_apply] at heq
  ext i j
  have hj : G j j = H j j := by
    simpa [Real.sqrt_mul_self (hg j).le, Real.sqrt_mul_self (hh j).le] using
      congrArg Real.sqrt (heq j j)
  exact mul_left_cancel₀ (hg j).ne' ((heq j i).trans (by rw [hj]))

/-- Theorem 4.2.7. Every real positive definite matrix has a unique Cholesky factor. -/
theorem existsUnique_cholesky {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosDef) :
    ∃! G : Matrix (Fin n) (Fin n) ℝ, G.IsLowerTriangular ∧ (∀ i, 0 < G i i) ∧ A = G * Gᵀ := by
  obtain ⟨L, d, hl, hd, hp, h⟩ := exists_LDL_of_posDef ha
  let G := L * diagonal fun i => Real.sqrt (d i)
  have ht : G.IsLowerTriangular := by
    intro i j hij
    unfold G
    rw [mul_diagonal, hl hij, zero_mul]
  have hg (i) : 0 < G i i := by
    simp [G, mul_diagonal, hd, Real.sqrt_pos.mpr (hp i)]
  have he : A = G * Gᵀ := by
    unfold G
    rw [transpose_mul, diagonal_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc L,
      diagonal_mul_diagonal]
    simpa only [Real.mul_self_sqrt (hp _).le] using h
  exact ⟨G, ⟨ht, hg, he⟩, fun _ h' => cholesky_unique h'.1 h'.2.1 ht hg (h'.2.2.symm.trans he)⟩

end Cslib.LinearAlgebra
