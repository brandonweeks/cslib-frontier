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
public import CslibFrontier.Algorithms.LinearAlgebra.UpperSolve
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Triangular pairs, Cholesky solves and unpivoted LU

[GolubVanLoan2013], §3.2, equation (3.2.1), p. 111. The packed factorization
can succeed with a zero final pivot. Checked back substitution rejects such a pivot.
The exact field procedure makes no machine runtime claim.
-/

public section

namespace Cslib.LinearAlgebra

open Query FlopQuery Matrix GershgorinAndMMatrix

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F)

/-- Solve with lower and upper triangular factors, reusable for several right-hand sides. -/
def solveTriangularPair (L U : Matrix (Fin n) (Fin n) F) (rhs : Fin n → F) :
    Option (Fin n → F) := do
  let y ← forwardSubstitute L rhs
  (checkedBackSubstitute U y).eval honest

/-- A given triangular decomposition solves the system exactly when it is nonsingular. -/
theorem solveTriangularPair_spec (L U : Matrix (Fin n) (Fin n) F)
    (hl : L.IsLowerTriangular) (hu : U.IsUpperTriangular) (he : L * U = A) :
    match solveTriangularPair L U b with
    | none => A.det = 0
    | some x => A.det ≠ 0 ∧ ∀ z, A *ᵥ z = b ↔ z = x := by
  have hs := forwardSubstitute_spec L b hl
  unfold solveTriangularPair
  simp only [Option.bind_eq_bind]
  cases hy : forwardSubstitute L b with
  | none =>
    rw [hy] at hs
    change A.det = 0
    rw [← he, det_mul, hs, zero_mul]
  | some y =>
    rw [hy] at hs
    have ht := checkedBackSubstitute_spec U y hu
    rw [Option.bind_some]
    cases hz : (checkedBackSubstitute U y).eval honest with
    | none =>
      rw [hz] at ht
      rw [← he, det_mul, ht, mul_zero]
    | some s =>
      rw [hz] at ht
      have hdet : A.det ≠ 0 := by rw [← he, det_mul]; exact mul_ne_zero hs.1 ht.1
      have hx : A *ᵥ s = b := by
        rw [← he, ← mulVec_mulVec, ht.2.1,
          mulVec_backSubstitute _ _ hu (hu.det_ne_zero_iff.mp ht.1)]
        exact (hs.2 y).mpr rfl
      have hunit := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
      exact ⟨hdet, fun z =>
        ⟨fun hz => mulVec_injective_of_isUnit hunit (hz.trans hx.symm),
          fun hz => hz.symm ▸ hx⟩⟩

/-- The two triangular solves following Theorem 4.2.7, p. 163.
They also work for nonzero diagonal entries of either sign. -/
def solveCholesky (G : Matrix (Fin n) (Fin n) F) (rhs : Fin n → F) :=
  solveTriangularPair G Gᵀ rhs

/-- A zero diagonal entry is the only obstruction to solving with a lower factor. -/
theorem solveCholesky_spec (G : Matrix (Fin n) (Fin n) F) (hl : G.IsLowerTriangular)
    (he : G * Gᵀ = A) :
    match solveCholesky G b with
    | none => ∃ i, G i i = 0
    | some x => (∀ i, G i i ≠ 0) ∧ ∀ z, A *ᵥ z = b ↔ z = x := by
  have hu : Gᵀ.IsUpperTriangular := fun _ _ h => hl h
  have hd : A.det ≠ 0 ↔ ∀ i, G i i ≠ 0 := by
    rw [← he, det_mul, det_transpose, mul_ne_zero_iff, and_self]
    exact hl.det_ne_zero_iff
  have h := solveTriangularPair_spec A b G Gᵀ hl hu he
  unfold solveCholesky
  cases hx : solveTriangularPair G Gᵀ b with
  | none =>
    rw [hx] at h
    by_contra! hn
    exact hd.mpr hn h
  | some x =>
    rw [hx] at h
    exact ⟨hd.mp h.1, h.2⟩

/-- Solve with already packed factors, reusable for several right-hand sides. -/
def solveLUFactors (P : Matrix (Fin n) (Fin n) F) (rhs : Fin n → F) :
    Option (Fin n → F) :=
  solveTriangularPair (packedLower P) (packedUpper P) rhs

/-- A given packed decomposition solves the system exactly when it is nonsingular. -/
theorem solveLUFactors_spec (P : Matrix (Fin n) (Fin n) F)
    (he : packedLower P * packedUpper P = A) :
    match solveLUFactors P b with
    | none => A.det = 0
    | some x => A.det ≠ 0 ∧ ∀ z, A *ᵥ z = b ↔ z = x := by
  exact solveTriangularPair_spec A b _ _ (packedLower_isLowerTriangular P)
    (packedUpper_isUpperTriangular P) he

/-- Factor once, solve the unit lower system, then the upper system.
The guards use pivots only, without computing any determinants. -/
def solvePackedLU : Option (Fin n → F) := do
  let P ← packedLU A
  solveLUFactors P b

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
    have hs := solveLUFactors_spec A b P (packedLU_spec A P hp).2.2.2
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases hx : solveLUFactors P b with
    | none =>
      rw [hx] at hs
      exact fun h => h.2 hs
    | some x =>
      rw [hx] at hs
      exact ⟨⟨hc.mp rfl, hs.1⟩, hs.2⟩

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
