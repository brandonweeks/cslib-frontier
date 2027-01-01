/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ConditionNumber
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitLowerInverse
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PowPerturbation
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinant size versus conditioning

[GolubVanLoan2013], §2.6.3, (2.6.9) and the following example, p. 89.
A unit determinant is compatible with exponential conditioning, while
uniform scaling can shrink the determinant without affecting conditioning.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset
open scoped Matrix.Norms.Operator

variable {n : ℕ}

/-- The upper triangular matrix in (2.6.9). Both maximum absolute
row sums occur in the first row. -/
theorem det_condition_upperOnes (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, B i j = if i = j then 1 else if i < j then -1 else 0) :
    B.det = 1 ∧ ‖B‖ * ‖B⁻¹‖ = n * (2 : ℝ) ^ (n - 1) := by
  have ht : B.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [h, ne_of_gt hij, not_lt.mpr (le_of_lt hij)]
  refine ⟨by rw [det_of_isUpperTriangular ht]; simp [h], ?_⟩
  let z : Fin n := ⟨0, hn⟩
  have hb : ‖B‖ = n := by
    apply le_antisymm
    · refine (linfty_opNorm_le_iff (by positivity)).mpr fun i => ?_
      calc
        _ ≤ ∑ _j : Fin n, (1 : ℝ) := by
          refine sum_le_sum fun j _ => ?_
          rw [h]
          split_ifs <;> simp
        _ = _ := by simp
    · have he (j : Fin n) : |B z j| = 1 := by
        rw [h]
        rcases (show z ≤ j from Nat.zero_le _).eq_or_lt with hj | hj
        · simp [hj]
        · simp [hj, hj.ne]
      simpa only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
        (linfty_opNorm_le_iff (norm_nonneg B)).mp le_rfl z
  let N := 1 - Bᵀ
  have hN (i j : Fin n) : N i j = if j < i then 1 else 0 := by
    change ((1 : Matrix (Fin n) (Fin n) ℝ) i j - B j i) = _
    rw [Matrix.one_apply, h]
    rcases lt_trichotomy i j with hj | hj | hj
    · simp [hj.ne, hj.ne', hj.not_gt]
    · simp [hj]
    · simp [hj, hj.ne, hj.ne']
  have hr (i : Fin n) : ∑ j, |B⁻¹ i j| = 2 ^ (n - i.val - 1) := by
    simpa only [N, sub_sub_cancel, ← transpose_nonsing_inv, transpose_apply] using
      inv_one_sub_lowerOnes_colSum N hN i
  rw [hb]
  congr 1
  apply le_antisymm
  · refine (linfty_opNorm_le_iff (by positivity)).mpr fun i => ?_
    rw [hr]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · have hz := (linfty_opNorm_le_iff (norm_nonneg B⁻¹)).mp le_rfl z
    rw [hr] at hz
    exact hz

/-- The scaled identity has condition one in every normalized algebra norm,
as in particular for induced norms in positive dimension. -/
theorem det_condition_tenth_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : AlgebraNorm ℝ (Matrix ι ι ℝ)) (hp : p 1 = 1) :
    let D := (10 : ℝ)⁻¹ • (1 : Matrix ι ι ℝ)
    D.det = ((10 : ℝ) ^ Fintype.card ι)⁻¹ ∧ p D * p D⁻¹ = 1 := by
  dsimp only
  constructor
  · simp [inv_pow]
  · rw [norm_smul_mul_norm_inv p isUnit_one (by norm_num : (10 : ℝ)⁻¹ ≠ 0)]
    simp [hp]

-- At order one the first family also has condition number one.
private example :
    let B := (1 : Matrix (Fin 1) (Fin 1) ℝ)
    B.det = 1 ∧ ‖B‖ * ‖B⁻¹‖ = 1 := by
  have h := det_condition_upperOnes (by decide : 0 < 1) 1 (fun i j => by
    simp [Matrix.one_apply, Subsingleton.elim i j])
  simpa only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul] using h

end Cslib.ForMathlib.Matrix
