/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Mathlib/LinearAlgebra/Matrix/PosDef.lean)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Field.Rat

/-!
# Positive quadratic forms of nonsymmetric matrices

[GolubVanLoan2013], §4.2.1, p. 160. Positivity here means positivity of xᵀAx
on nonzero vectors. Symmetry is unnecessary.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {F n k : Type*} [Field F] [PartialOrder F] [Fintype n] [Fintype k]
  [DecidableEq n] [DecidableEq k] {A : Matrix n n F}

private theorem congruence_pos (h : A.toQuadraticForm'.PosDef) (X : Matrix n k F)
    (hx : ∀ z, X *ᵥ z = 0 → z = 0) :
    (Xᵀ * A * X).toQuadraticForm'.PosDef := by
  intro z hz
  have hp := h (X *ᵥ z) (fun he => hz (hx z he))
  simpa only [toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    toLinearMap₂'_apply', ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose] using hp

/-- Theorem 4.2.1. Full column rank preserves positivity under congruence. -/
theorem toQuadraticForm'_posDef_congr (h : A.toQuadraticForm'.PosDef)
    (X : Matrix n k F) (hx : X.rank = Fintype.card k) :
    (Xᵀ * A * X).toQuadraticForm'.PosDef := by
  apply congruence_pos h
  intro z hz
  funext i
  obtain ⟨y, hy⟩ := vecMul_surjective_iff_rank_eq_card.mpr hx (Pi.single i 1)
  have he := congrArg (fun w => y ⬝ᵥ w) hz
  simpa [dotProduct_mulVec, hy] using he

/-- Corollary 4.2.2. Any principal restriction preserves positivity. -/
theorem toQuadraticForm'_posDef_submatrix (h : A.toQuadraticForm'.PosDef)
    {f : k → n} (hf : Function.Injective f) : (A.submatrix f f).toQuadraticForm'.PosDef := by
  let X := (1 : Matrix n n F).submatrix id f
  have he (B : Matrix n n F) : Xᵀ * B * X = B.submatrix f f := by
    have ht : Xᵀ = (1 : Matrix n n F).submatrix f id := by
      unfold X
      rw [transpose_submatrix, transpose_one]
    rw [ht]
    have hl : (1 : Matrix n n F).submatrix f id * B = B.submatrix f id := by
      simpa using submatrix_mul_equiv (1 : Matrix n n F) B f (Equiv.refl n) id
    rw [hl]
    simpa [X] using submatrix_mul_equiv B (1 : Matrix n n F) f (Equiv.refl n) f
  rw [← he A]
  apply congruence_pos h
  intro z hz
  have hi := he 1
  rw [_root_.Matrix.mul_one, submatrix_one f hf] at hi
  have hv := congrArg (fun w => Xᵀ *ᵥ w) hz
  simpa [mulVec_mulVec, hi] using hv

/-- Corollary 4.2.2, diagonal case. -/
theorem diag_pos_of_toQuadraticForm'_posDef (h : A.toQuadraticForm'.PosDef) (i : n) :
    0 < A i i := by
  have hp := h (Pi.single i 1) (by
    intro he
    simpa using congrFun he i)
  simpa [toQuadraticForm', toLinearMap₂'_apply'] using hp

/-- A nonzero kernel vector would contradict positivity of the quadratic form. -/
theorem det_ne_zero_of_toQuadraticForm'_posDef (h : A.toQuadraticForm'.PosDef) : A.det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply A.isUnit_iff_isUnit_det.mp
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  by_contra hne
  have hp := h (x - y) (sub_ne_zero.mpr hne)
  simp [toQuadraticForm', toLinearMap₂'_apply', mulVec_sub, he] at hp

-- The skew component need not vanish.
private example :
    let A := !![(1 : ℚ), 1; -1, 1]
    A.toQuadraticForm'.PosDef ∧ ¬ A.IsSymm := by
  constructor
  · intro x hx
    have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! he
      apply hx
      ext i
      fin_cases i <;> simp [he]
    simp only [toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      toLinearMap₂'_apply', mulVec, dotProduct, Fin.sum_univ_two]
    change 0 < x 0 * (1 * x 0 + 1 * x 1) + x 1 * (-1 * x 0 + 1 * x 1)
    rcases h with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0)]
  · intro h
    exact (by decide : (-1 : ℚ) ≠ 1) (h.apply 0 1)

end Cslib.ForMathlib.Matrix
