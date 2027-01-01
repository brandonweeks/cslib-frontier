/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa, Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Matrix/PosDef.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Positivity for nonsymmetric real matrices

[GolubVanLoan2013], §4.2.1, Theorem 4.2.3, p. 160, and §4.2.2, p. 161.
The textbook uses positivity of the quadratic form without requiring symmetry of the input.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {ι : Type*}

/-- Passing to the symmetric part preserves every quadratic evaluation. -/
theorem dotProduct_mulVec_symmPart [Fintype ι] (E : Matrix ι ι ℝ) (w : ι → ℝ) :
    w ⬝ᵥ ((1 / 2 : ℝ) • (E + Eᵀ)) *ᵥ w = w ⬝ᵥ E *ᵥ w := by
  simp only [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
    mulVec_transpose, smul_eq_mul]
  rw [dotProduct_comm w (w ᵥ* E), ← dotProduct_mulVec]
  ring

/-- The average with the transpose is Hermitian over the reals. -/
theorem isHermitian_symmPart (A : Matrix ι ι ℝ) :
    ((1 / 2 : ℝ) • (A + Aᵀ)).IsHermitian := by
  rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_add, transpose_transpose,
    add_comm Aᵀ]

variable [Fintype ι] [DecidableEq ι]

/-- Theorem 4.2.3. The quadratic form of a real matrix is positive definite exactly
when all eigenvalues of its symmetric part are positive. -/
theorem toQuadraticForm'_posDef_iff_symmPart_eigenvalues_pos (A : Matrix ι ι ℝ) :
    A.toQuadraticForm'.PosDef ↔ ∀ i, 0 < (isHermitian_symmPart A).eigenvalues i := by
  have he : ((1 / 2 : ℝ) • (A + Aᵀ)).toQuadraticForm' = A.toQuadraticForm' := by
    ext x
    simpa only [toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      toLinearMap₂'_apply'] using
      dotProduct_mulVec_symmPart A x
  rw [← (isHermitian_symmPart A).posDef_iff_eigenvalues_pos, ← he]
  exact ⟨PosDef.of_toQuadraticForm' (isHermitian_iff_isSymm.mp (isHermitian_symmPart A)),
    PosDef.toQuadraticForm'⟩

-- The input need not itself be Hermitian.
private example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1]
    ¬ A.IsSymm ∧ A.toQuadraticForm'.PosDef := by
  intro A
  constructor
  · intro h
    have he : A 1 0 = A 0 1 := congrArg (fun B => B 0 1) h.eq
    norm_num [A] at he
  · rw [toQuadraticForm'_posDef_iff_symmPart_eigenvalues_pos,
      ← (isHermitian_symmPart A).posDef_iff_eigenvalues_pos]
    have he : (1 / 2 : ℝ) • (A + Aᵀ) = 1 := by
      ext i j
      change (1 / 2 : ℝ) * (A i j + A j i) = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
      fin_cases i <;> fin_cases j <;> norm_num [A, one_apply]
    rw [he]
    exact PosDef.one

end Cslib.ForMathlib.Matrix
