/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/Matrix/Normed.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Condition number inequalities

Golub and Van Loan, Matrix Computations, fourth edition (2013), §2.6,
P2.6.1–2, p. 92. The products below represent condition numbers on units.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [NormedField 𝕜]
  (p : AlgebraNorm 𝕜 (Matrix ι ι 𝕜)) {A : Matrix ι ι 𝕜}

/-- P2.6.1. The norm of the identity is a lower bound for conditioning. -/
theorem one_le_norm_mul_norm_inv (h : 1 ≤ p 1) (ha : IsUnit A) :
    1 ≤ p A * p A⁻¹ := by
  refine h.trans ?_
  simpa only [mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp ha)] using
    map_mul_le_mul p A A⁻¹

/-- P2.6.2. Submultiplicativity also holds with the totalized matrix inverse. -/
theorem norm_mul_mul_norm_inv_le (A B : Matrix ι ι 𝕜) :
    p (A * B) * p (A * B)⁻¹ ≤ p A * p A⁻¹ * (p B * p B⁻¹) := by
  rw [Matrix.mul_inv_rev]
  refine (mul_le_mul (map_mul_le_mul p A B) (map_mul_le_mul p B⁻¹ A⁻¹)
    (apply_nonneg p _) (mul_nonneg (apply_nonneg p _) (apply_nonneg p _))).trans_eq ?_
  ring

/-- P2.6.2. Nonzero uniform scaling preserves the condition number. -/
theorem norm_smul_mul_norm_inv (ha : IsUnit A) {c : 𝕜} (hc : c ≠ 0) :
    p (c • A) * p (c • A)⁻¹ = p A * p A⁻¹ := by
  let := invertibleOfNonzero hc
  rw [Matrix.inv_smul A c ((isUnit_iff_isUnit_det A).mp ha), invOf_eq_inv,
    map_smul_eq_mul, map_smul_eq_mul, norm_inv, mul_mul_mul_comm,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

end Cslib.ForMathlib.Matrix
