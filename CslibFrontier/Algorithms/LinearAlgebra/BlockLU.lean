/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Block LU assembly

[GolubVanLoan2013], §3.2.11, pp. 118–119. Equation (3.2.9) and the
assembly step of Algorithm 3.2.3. The panel and trailing factorizations
and the triangular solve are inputs to this step.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {F : Type*} [Field F] {r s : ℕ}
    {A L U : Matrix (Fin r) (Fin r) F} {B Y : Matrix (Fin r) (Fin s) F}
    {C X : Matrix (Fin s) (Fin r) F} {D M V : Matrix (Fin s) (Fin s) F}

/-- Equation (3.2.9). The rectangular panel and triangular solve let us
compute the Schur update without forming an inverse. -/
theorem schur_update_of_panel (D : Matrix (Fin s) (Fin s) F)
    (ha : A.det ≠ 0) (hlu : L * U = A) (hx : X * U = C) (hy : L * Y = B) :
    D - X * Y = D - C * A⁻¹ * B := by
  have hu : IsUnit U := by
    rw [← hlu, det_mul] at ha
    exact U.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul ha))
  have hi : U * A⁻¹ * L = 1 := by
    apply hu.mul_right_cancel
    rw [Matrix.mul_assoc, hlu, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),
      Matrix.mul_one, Matrix.one_mul]
  rw [← hx, ← hy, Matrix.mul_assoc X, Matrix.mul_assoc X, ← Matrix.mul_assoc _ L, hi,
    Matrix.one_mul]

private theorem lower_append (X : Matrix (Fin s) (Fin r) F)
    (hl : L.IsLowerTriangular) (hm : M.IsLowerTriangular) :
    ((fromBlocks L 0 X M).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm).IsLowerTriangular := by
  intro i j hij
  have ht : i < j := hij
  obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective j
  cases i <;> cases j <;> simp only [Fin.lt_def, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, Nat.add_lt_add_iff_left] at ht <;>
    simp only [submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂,
      fromBlocks_apply₁₂]
  · exact hl ht
  · rfl
  · omega
  · exact hm ht

/-- Assembly for Algorithm 3.2.3 from a solved panel and a factorization
of the Schur complement. The trailing block may be singular. -/
theorem blockLU_of_panel (ha : A.det ≠ 0) (hlu : L * U = A)
    (hx : X * U = C) (hy : L * Y = B) (ht : M * V = D - C * A⁻¹ * B)
    (hl : L.IsLowerTriangular) (hd : ∀ i, L i i = 1) (hu : U.IsUpperTriangular)
    (hm : M.IsLowerTriangular) (he : ∀ i, M i i = 1) (hv : V.IsUpperTriangular) :
    let lower := (fromBlocks L 0 X M).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let upper := (fromBlocks U Y 0 V).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    lower.IsLowerTriangular ∧ (∀ i, lower i i = 1) ∧ upper.IsUpperTriangular ∧
      lower * upper = (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  refine ⟨lower_append X hl hm, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective i
    cases i <;> simp [hd, he]
  · intro i j hij
    have h : j < i := hij
    obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective j
    cases i <;> cases j <;> simp only [Fin.lt_def, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, Nat.add_lt_add_iff_left] at h <;>
      simp only [submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂,
        fromBlocks_apply₂₁]
    · exact hu h
    · omega
    · rfl
    · exact hv h
  · rw [← schur_update_of_panel D ha hlu hx hy] at ht
    rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp [hlu, hx, hy, ht, Matrix.zero_mul, Matrix.mul_zero]

/-- A nonzero panel update can leave a singular trailing block. -/
example : (!![(6 : ℚ)] - !![2] * !![3] : Matrix (Fin 1) (Fin 1) ℚ) =
    !![6] - !![4] * (!![2] : Matrix (Fin 1) (Fin 1) ℚ)⁻¹ * !![3] := by
  apply schur_update_of_panel (L := !![1]) (U := !![2])
  · norm_num [det_fin_one]
  all_goals ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]

example (D : Matrix (Fin s) (Fin s) F) (X : Matrix (Fin s) (Fin 0) F)
    (Y : Matrix (Fin 0) (Fin s) F) : D - X * Y = D := by
  ext i j
  simp

end Cslib.LinearAlgebra
