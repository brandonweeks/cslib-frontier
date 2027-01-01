/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.PackedLU
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PositiveQuadraticForm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitUpperTriangular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Positive pivots without symmetry

[GolubVanLoan2013], §4.2.1, Corollary 4.2.4, p. 161. Positivity of the
quadratic form suffices for exact elimination. It gives no uniform control
of the multipliers or of the effect of rounding.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix GershgorinAndMMatrix Cslib.ForMathlib.Matrix

variable {F : Type*} [Field F] [PartialOrder F] {n : ℕ}
  {A : Matrix (Fin n) (Fin n) F}

/-- Congruence by the inverse transpose of the unit lower factor gives an
upper triangular matrix with the same diagonal as U. -/
theorem lu_diag_pos (h : A.toQuadraticForm'.PosDef)
    {L U : Matrix (Fin n) (Fin n) F} (hl : L.IsLowerTriangular)
    (hd : ∀ i, L i i = 1) (hu : U.IsUpperTriangular) (he : L * U = A)
    (i : Fin n) : 0 < U i i := by
  have hL : IsUnitUpperTriangular (V := (Fin n)ᵒᵈ) L :=
    isUnitUpperTriangular_iff.mpr ⟨hl, hd⟩
  let := L.invertibleOfIsUnitDet (hL.det.symm ▸ isUnit_one)
  have hi : (L⁻¹).IsLowerTriangular := (isUnitUpperTriangular_iff.mp hL.inv).1
  have ht : (L⁻¹)ᵀ.IsUpperTriangular := fun _ _ hij => hi hij
  have hr : (L⁻¹)ᵀ.rank = Fintype.card (Fin n) := by
    apply rank_of_det_ne_zero
    rw [det_transpose, show (L⁻¹).det = 1 from hL.inv.det]
    exact one_ne_zero
  have hp := diag_pos_of_toQuadraticForm'_posDef
    (toQuadraticForm'_posDef_congr h (L⁻¹)ᵀ hr) i
  rw [transpose_transpose, ← he, inv_mul_cancel_left_of_invertible] at hp
  have heq := congrFun (hu.diag_mul ht) i
  change (U * (L⁻¹)ᵀ) i i = U i i * L⁻¹ i i at heq
  rwa [heq, show L⁻¹ i i = 1 from hL.inv.apply_diag i, mul_one] at hp

/-- Unpivoted packed elimination succeeds and all pivots are strictly positive,
including the final diagonal entry, which is never used as a divisor. -/
theorem packedLU_of_posDef [DecidableEq F] (h : A.toQuadraticForm'.PosDef) :
    ∃ P, packedLU A = some P ∧ packedLower P * packedUpper P = A ∧
      ∀ i, 0 < packedUpper P i i := by
  have hm (k : Fin n) : sylvesterLeadingMinor A k ≠ 0 := by
    let f := Fin.castLE (Nat.succ_le_of_lt k.isLt)
    have hf : Function.Injective f := fun _ _ he =>
      Fin.ext (congrArg (Fin.val : Fin n → ℕ) he)
    exact det_ne_zero_of_toQuadraticForm'_posDef (toQuadraticForm'_posDef_submatrix h hf)
  obtain ⟨P, hp, hl, hd, hu, he, _⟩ := packedLU_factorization A (fun k _ => hm k)
  exact ⟨P, hp, he, lu_diag_pos h hl hd hu he⟩

private example (A : Matrix (Fin 0) (Fin 0) ℚ) :
    ∃ P, packedLU A = some P ∧ packedLower P * packedUpper P = A ∧
      ∀ i, 0 < packedUpper P i i :=
  packedLU_of_posDef (fun x hx => (hx (Subsingleton.elim x 0)).elim)

end Cslib.LinearAlgebra
