/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Mathlib/LinearAlgebra/Matrix/SchurComplement.lean)

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinants under rank-one and single-entry updates

[GolubVanLoan2013], P2.6.4, p. 92. Adding an arbitrary scalar at position
`(i,j)` ranges over all possible replacements of that entry. The coefficient
controlling singularity is the inverse entry in the transposed position.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Matrix determinant lemma** for a rank-one update written with `vecMulVec`:
`det (B + c • u vᵀ) = det B · (1 + c · vᵀ B⁻¹ u)` for invertible `B`. -/
theorem det_add_smul_vecMulVec {R : Type*} [CommRing R] {B : Matrix n n R} (hB : IsUnit B.det)
    (c : R) (u v : n → R) :
    (B + c • vecMulVec u v).det = B.det * (1 + c * (v ⬝ᵥ (B⁻¹ *ᵥ u))) := by
  rw [show c • vecMulVec u v = replicateCol (Fin 1) (c • u) * replicateRow (Fin 1) v from
      ext fun _ _ => by simp [vecMulVec_apply, Matrix.mul_apply, mul_assoc]]
  refine (det_add_replicateCol_mul_replicateRow hB (c • u) v).trans ?_
  simp [Matrix.mul_assoc, Matrix.mul_apply, dotProduct, mulVec, mul_sum]

/-- Changing one entry gives an affine determinant with slope determined by the inverse. -/
theorem det_add_single {R : Type*} [CommRing R] {A : Matrix n n R} (ha : IsUnit A.det)
    (i j : n) (t : R) :
    (A + single i j t).det = A.det * (1 + t * A⁻¹ j i) := by
  have he : single i j t = t • single i j (1 : R) := by rw [smul_single, smul_eq_mul, mul_one]
  rw [he, single_eq_single_vecMulVec_single, det_add_smul_vecMulVec ha, single_dotProduct,
    one_mul, mulVec_single_one, col_apply]

variable {K : Type*} [Field K] {A : Matrix n n K}

/-- When the transposed inverse entry is nonzero, subtracting its reciprocal
from the selected entry makes the matrix singular. -/
theorem det_add_single_neg_inv_eq_zero {i j : n} (h : A⁻¹ j i ≠ 0) :
    (A + single i j (-(A⁻¹ j i)⁻¹)).det = 0 := by
  have ha : IsUnit A.det := by
    by_contra hn
    exact h (by rw [nonsing_inv_apply_not_isUnit A hn]; rfl)
  rw [det_add_single ha, neg_mul, inv_mul_cancel₀ h, add_neg_cancel, mul_zero]

/-- P2.6.4. An entry may vary freely without destroying invertibility precisely
when the transposed inverse entry vanishes. -/
theorem forall_det_add_single_ne_zero_iff (ha : A.det ≠ 0) (i j : n) :
    (∀ t : K, (A + single i j t).det ≠ 0) ↔ A⁻¹ j i = 0 := by
  constructor
  · intro h
    exact by_contra fun hn => h _ (det_add_single_neg_inv_eq_zero hn)
  · intro h t
    simpa [det_add_single ha.isUnit, h] using ha

-- In an upper triangular example only one of the two off-diagonal entries is free.
private example :
    let M := !![(1 : ℚ), 1; 0, 1]
    M⁻¹ 1 0 = 0 ∧ M⁻¹ 0 1 ≠ 0 := by
  intro M
  have hd : M.det ≠ 0 := by norm_num [M, det_fin_two]
  constructor
  · apply (forall_det_add_single_ne_zero_iff hd 0 1).mp
    intro t
    norm_num [M, det_fin_two, Matrix.add_apply, Matrix.single_apply]
  · intro h
    have hf := (forall_det_add_single_ne_zero_iff hd 1 0).mpr h 1
    norm_num [M, det_fin_two, Matrix.add_apply, Matrix.single_apply] at hf

end Cslib.ForMathlib.Matrix
