/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Uniqueness of triangular factors

[GolubVanLoan2013], §3.2.5, Theorem 3.2.1, p. 114. Once a unit lower and upper
factorization exists, the diagonal of the upper factor gives the determinant
even for singular inputs. Uniqueness below uses nonsingularity of the product.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {n : ℕ} {F : Type*} [Field F] {L U L' U' : Matrix (Fin n) (Fin n) F}

/-- The determinant is the product of the pivots, including a possibly zero final pivot. -/
theorem det_mul_of_unitLower_upper (hL : L.IsLowerTriangular) (hd : ∀ i, L i i = 1)
    (hU : U.IsUpperTriangular) : (L * U).det = ∏ i, U i i := by
  simp [det_mul, det_of_isLowerTriangular L hL, det_of_isUpperTriangular hU, hd]

/-- A nonsingular matrix has at most one factorization into a unit lower triangular
matrix and an upper triangular matrix. No leading-minor hypotheses are needed here. -/
theorem lu_unique (hL : L.IsLowerTriangular) (hd : ∀ i, L i i = 1) (hU : U.IsUpperTriangular)
    (hL' : L'.IsLowerTriangular) (hd' : ∀ i, L' i i = 1) (hU' : U'.IsUpperTriangular)
    (h : L * U = L' * U') (hne : (L * U).det ≠ 0) : L = L' ∧ U = U' := by
  have hu : U.det ≠ 0 := by
    rw [det_of_isUpperTriangular hU, ← det_mul_of_unitLower_upper hL hd hU]
    exact hne
  have hl : L'.det ≠ 0 := hL'.det_ne_zero_iff.mpr fun i => by
    rw [diag_apply, hd']
    exact one_ne_zero
  let := U.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hu)
  let := L'.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hl)
  have he : L'⁻¹ * L = U' * U⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul_of_invertible, ← Matrix.mul_assoc, ← h,
      mul_inv_cancel_right_of_invertible]
  have hi : (L'⁻¹).IsLowerTriangular := blockTriangular_inv_of_blockTriangular hL'
  have hlo : (L'⁻¹ * L).IsLowerTriangular := hi.mul hL
  have hup : (L'⁻¹ * L).IsUpperTriangular := he.symm ▸ hU'.mul
    (blockTriangular_inv_of_blockTriangular hU)
  have hone : L'⁻¹ * L = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hlo hij, one_apply_ne hij.ne]
    · have hdiag : L.diag = L'.diag := funext fun j => (hd j).trans (hd' j).symm
      exact congrFun (by rw [hi.diag_mul hL, hdiag, ← hi.diag_mul hL',
        inv_mul_of_invertible] : (L'⁻¹ * L).diag = (1 : Matrix (Fin n) (Fin n) F).diag) i
    · rw [hup hij, one_apply_ne hij.ne']
  rw [hone, eq_comm, mul_inv_eq_iff_eq_mul_of_invertible, Matrix.one_mul] at he
  rw [inv_mul_eq_iff_eq_mul_of_invertible, Matrix.mul_one] at hone
  exact ⟨hone, he.symm⟩

-- A singular matrix can have two different unit lower factors.
private example :
    let L : Matrix (Fin 2) (Fin 2) ℚ := transvection 1 0 1
    L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ L ≠ 1 ∧
      L * 0 = 1 * (0 : Matrix (Fin 2) (Fin 2) ℚ) := by
  dsimp only
  refine ⟨blockTriangular_transvection (by decide) _, ?_, ?_, by simp⟩
  · intro i
    rw [transvection, Matrix.add_apply, Matrix.one_apply_eq, single_apply_of_ne, add_zero]
    rintro ⟨rfl, h⟩
    exact zero_ne_one h
  · intro h
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 0) h
    simp [transvection] at this

end Cslib.LinearAlgebra
