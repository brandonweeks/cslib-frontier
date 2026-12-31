/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.PackedLU
public import CslibFrontier.Algorithms.LinearAlgebra.ForwardSubstitution
public import CslibFrontier.Algorithms.LinearAlgebra.FieldElimination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Solve a system by unpivoted LU

[GolubVanLoan2013], §3.2, equation (3.2.1), p. 111. The packed factorization
can succeed with a zero final pivot. The solve must check the upper diagonal
before back substitution. This exact field procedure uses the library's
noncomputable upper solver and makes no machine runtime claim.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix GershgorinAndMMatrix

variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
  (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F)

/-- Factor once, solve the unit lower system, then the upper system.
The guards use pivots only, without computing any determinants. -/
noncomputable def solvePackedLU : Option (Fin n → F) := do
  let P ← packedLU A
  if ∀ i, packedUpper P i i ≠ 0 then
    let y ← forwardSubstitute (packedLower P) b
    return backSubstitute (packedUpper P) y
  else none

/-- The solve succeeds exactly under the proper leading-minor conditions and
nonsingularity of the whole matrix. On success its output uniquely solves the
original system. A failed early pivot need not imply singularity. -/
theorem solvePackedLU_spec :
    let ok := (∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0) ∧ A.det ≠ 0
    match solvePackedLU A b with
    | none => ¬ok
    | some x => ok ∧ ∀ z, A *ᵥ z = b ↔ z = x := by
  have hc := packedLU_isSome_iff A
  unfold solvePackedLU
  cases hp : packedLU A with
  | none =>
    rw [hp] at hc
    exact fun h => Bool.false_ne_true (hc.mpr h.1)
  | some P =>
    rw [hp] at hc
    obtain ⟨hl, hd, hu, he⟩ := packedLU_spec A P hp
    have hl' := hl.det_ne_zero_iff.mpr (fun i => by rw [diag_apply, hd]; exact one_ne_zero)
    have hiff : A.det ≠ 0 ↔ ∀ i, packedUpper P i i ≠ 0 := by
      rw [← he, det_mul, mul_ne_zero_iff, and_iff_right hl']
      exact hu.det_ne_zero_iff
    simp only [Option.bind_eq_bind, Option.bind_some]
    split_ifs with hdiag
    ·
      have hs := forwardSubstitute_spec (packedLower P) b hl
      cases hy : forwardSubstitute (packedLower P) b with
      | none => rw [hy] at hs; exact (hl' hs).elim
      | some y =>
        rw [hy] at hs
        have hdet := hiff.mpr hdiag
        have hx : A *ᵥ backSubstitute (packedUpper P) y = b := by
          rw [← he, ← mulVec_mulVec, mulVec_backSubstitute _ _ hu hdiag]
          exact (hs.2 y).mpr rfl
        have hunit := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
        exact ⟨⟨hc.mp rfl, hdet⟩, fun z =>
          ⟨fun hz => mulVec_injective_of_isUnit hunit (hz.trans hx.symm),
            fun hz => hz.symm ▸ hx⟩⟩
    ·
      exact fun h => hdiag (hiff.mp h.2)

private example (b : Fin 2 → ℚ) : solvePackedLU !![1, 2; 3, 6] b = none := by
  have h := solvePackedLU_spec !![(1 : ℚ), 2; 3, 6] b
  cases hx : solvePackedLU !![(1 : ℚ), 2; 3, 6] b with
  | none => rfl
  | some x =>
    rw [hx] at h
    exact (h.1.2 (by norm_num [det_fin_two])).elim

private example (b : Fin 2 → ℚ) : solvePackedLU !![0, 1; 1, 0] b = none := by
  have h := solvePackedLU_spec !![(0 : ℚ), 1; 1, 0] b
  cases hx : solvePackedLU !![(0 : ℚ), 1; 1, 0] b with
  | none => rfl
  | some x =>
    rw [hx] at h
    have hz := h.1.1 0 (by decide)
    exact (hz (by
      change (!![(0 : ℚ)] : Matrix (Fin 1) (Fin 1) ℚ).det = 0
      rw [det_fin_one]
      rfl)).elim

private example (b : Fin 2 → ℚ) : solvePackedLU 1 b = some b := by
  have h := solvePackedLU_spec 1 b
  cases hx : solvePackedLU 1 b with
  | none =>
    rw [hx] at h
    exact (h ⟨fun k hk => by
      have hk0 : k = 0 := by omega
      subst k
      change (1 : Matrix (Fin 1) (Fin 1) ℚ).det ≠ 0
      simp, by simp⟩).elim
  | some x =>
    rw [hx] at h
    exact congrArg some ((h.2 b).mp (one_mulVec _)).symm

end Cslib.LinearAlgebra
