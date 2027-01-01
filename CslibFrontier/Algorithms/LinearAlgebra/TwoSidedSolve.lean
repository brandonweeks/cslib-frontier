/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.ForwardSubstitution
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ReverseTriangular

/-!
# Two-sided triangular systems

[GolubVanLoan2013], §3.1, P3.1.7, p. 110. Solve LXK = B by solving LY = B
and then XK = Y. Reflection across the anti-diagonal turns the latter into
another lower triangular system. Singular factors prevent unique recovery,
even when the right-hand side is consistent.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {n : ℕ} {F : Type*} [Field F] (L K B : Matrix (Fin n) (Fin n) F)

private def reflect (A : Matrix (Fin n) (Fin n) F) :=
  Aᵀ.submatrix Fin.revPerm Fin.revPerm

omit [Field F] in
private theorem reflect_involutive :
    Function.Involutive (reflect (n := n) (F := F)) := by
  intro A
  ext i j
  change A i.rev.rev j.rev.rev = _
  rw [Fin.rev_rev, Fin.rev_rev]

variable [DecidableEq F]

/-- Two calls to the column solver. The second solves for the reflected unknown. -/
def solveTwoSided : Option (Matrix (Fin n) (Fin n) F) := do
  let Y ← forwardSubstituteMany L B
  let Z ← forwardSubstituteMany (reflect K) (reflect Y)
  return reflect Z

private theorem square_spec (hl : L.IsLowerTriangular) :
    match forwardSubstituteMany L B with
    | none => L.det = 0
    | some X => L.det ≠ 0 ∧ ∀ Y, L * Y = B ↔ Y = X := by
  have h := forwardSubstituteMany_spec L B hl
  cases he : forwardSubstituteMany L B with
  | none => rw [he] at h; exact h.2
  | some X =>
    rw [he] at h
    refine ⟨?_, h.2⟩
    by_cases hn : n = 0
    · subst n
      simp
    exact h.1 hn

/-- Either a factor is singular or the solver returns the unique solution. -/
theorem solveTwoSided_spec (hl : L.IsLowerTriangular) (hk : K.IsLowerTriangular) :
    match solveTwoSided L K B with
    | none => L.det = 0 ∨ K.det = 0
    | some X => L.det ≠ 0 ∧ K.det ≠ 0 ∧ ∀ Z, L * Z * K = B ↔ Z = X := by
  have hy := square_spec L B hl
  unfold solveTwoSided
  cases ey : forwardSubstituteMany L B with
  | none => rw [ey] at hy; exact Or.inl hy
  | some Y =>
    rw [ey] at hy
    have hr : (reflect K).IsLowerTriangular :=
      (Cslib.ForMathlib.Matrix.submatrix_rev_lower_iff Kᵀ).mpr (fun _ _ h => hk h)
    have hz := square_spec (reflect K) (reflect Y) hr
    have hd : (reflect K).det = K.det :=
      (det_submatrix_equiv_self Fin.revPerm Kᵀ).trans (det_transpose K)
    simp only [bind, Option.bind]
    cases ez : forwardSubstituteMany (reflect K) (reflect Y) with
    | none =>
      rw [ez] at hz
      exact Or.inr (hd.symm.trans hz)
    | some X =>
      rw [ez] at hz
      refine ⟨hy.1, fun h => hz.1 (hd.trans h), fun Z => ?_⟩
      have inv := reflect_involutive (n := n) (F := F)
      have he : reflect (Z * K) = reflect K * reflect Z := by
        rw [reflect, transpose_mul, reflect, reflect, submatrix_mul_equiv]
      rw [Matrix.mul_assoc, hy.2, ← inv.injective.eq_iff (a := Z * K), he, hz.2]
      exact inv.eq_iff

/-- A rejected system need not be inconsistent. Rejection detects singularity. -/
theorem solveTwoSided_eq_none_iff (hl : L.IsLowerTriangular) (hk : K.IsLowerTriangular) :
    solveTwoSided L K B = none ↔ L.det = 0 ∨ K.det = 0 := by
  have h := solveTwoSided_spec L K B hl hk
  cases he : solveTwoSided L K B with
  | none => rw [he] at h; exact iff_of_true rfl h
  | some X =>
    rw [he] at h
    simp [h.1, h.2.1]

end Cslib.LinearAlgebra
