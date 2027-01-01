/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.LUSolve
public import CslibFrontier.Algorithms.LinearAlgebra.PartialPivot
public import CslibFrontier.Algorithms.LinearAlgebra.PivotVector
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases

/-!
# Solving a system after partial pivoting

[GolubVanLoan2013], §3.4.3, p. 129. Replay the pivot swaps in increasing order
on the right-hand side, then solve the two triangular systems.
-/

public section

namespace Cslib.LinearAlgebra

open Query FlopQuery Matrix

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}
  (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F)

/-- Apply Algorithm 3.4.1 and solve with the permuted right-hand side. -/
def solvePartialPivot : Option (Fin n → F) :=
  let t := (partialPivotLU A).eval honest
  let rhs := replayPivots (pivotVector t.rows) (Vector.ofFn b)
  solveLUFactors t.packed rhs.get

/-- Pivoting removes the proper leading-minor restrictions. A singular system
is rejected even when it has multiple solutions. -/
theorem solvePartialPivot_spec :
    match solvePartialPivot A b with
    | none => A.det = 0
    | some x => A.det ≠ 0 ∧ ∀ z, A *ᵥ z = b ↔ z = x := by
  let t := (partialPivotLU A).eval honest
  have hd : (A.submatrix t.rows id).det ≠ 0 ↔ A.det ≠ 0 := by
    have hs : ((Equiv.Perm.sign t.rows : ℤ) : F) ≠ 0 := by
      exact_mod_cast (Equiv.Perm.sign t.rows).ne_zero
    rw [det_permute, mul_ne_zero_iff, and_iff_right hs]
  have hv (z : Fin n → F) : A.submatrix t.rows id *ᵥ z = b ∘ t.rows ↔ A *ᵥ z = b := by
    change (A *ᵥ z) ∘ t.rows = b ∘ t.rows ↔ _
    constructor
    · intro he
      funext i
      obtain ⟨j, rfl⟩ := t.rows.surjective i
      exact congrFun he j
    · exact fun he => congrArg (fun x => x ∘ t.rows) he
  have h := solveLUFactors_spec (A.submatrix t.rows id) (b ∘ t.rows) t.packed
    (partialPivotLU_spec A).1
  have he : (replayPivots (pivotVector t.rows) (Vector.ofFn b)).get = b ∘ t.rows := by
    funext i
    simp only [Vector.get, replayPivots_pivotVector, Vector.toArray_ofFn, Array.getElem_ofFn,
      Fin.val_cast, Fin.eta, Function.comp_apply]
    rfl
  change match solveLUFactors t.packed (replayPivots (pivotVector t.rows) (Vector.ofFn b)).get with
    | none => A.det = 0
    | some x => A.det ≠ 0 ∧ ∀ z, A *ᵥ z = b ↔ z = x
  rw [he]
  cases hx : solveLUFactors t.packed (b ∘ t.rows) with
  | none =>
    rw [hx] at h
    exact Classical.byContradiction fun hn => hd.mpr hn h
  | some x =>
    rw [hx] at h
    exact ⟨hd.mp h.1, fun z => (hv z).symm.trans (h.2 z)⟩

/-- Success requires precisely nonsingularity, with no restriction on the first pivot. -/
theorem solvePartialPivot_isSome_iff : (solvePartialPivot A b).isSome ↔ A.det ≠ 0 := by
  have h := solvePartialPivot_spec A b
  cases hx : solvePartialPivot A b <;> rw [hx] at h
  · simp [h]
  · simp [h.1]

private example (b : Fin 2 → ℚ) : solvePartialPivot !![0, 1; 1, 0] b = some ![b 1, b 0] := by
  have h := solvePartialPivot_spec !![(0 : ℚ), 1; 1, 0] b
  cases hx : solvePartialPivot !![(0 : ℚ), 1; 1, 0] b <;> rw [hx] at h
  · norm_num [det_fin_two] at h
  · exact congrArg some ((h.2 _).mp (by ext i; fin_cases i <;> simp [mulVec, dotProduct])).symm

private example (b : Fin 1 → ℚ) : solvePartialPivot 0 b = none := by
  simpa using (solvePartialPivot_isSome_iff (0 : Matrix (Fin 1) (Fin 1) ℚ) b).not

private example (A : Matrix (Fin 0) (Fin 0) ℚ) (b : Fin 0 → ℚ) :
    (solvePartialPivot A b).isSome := (solvePartialPivot_isSome_iff A b).mpr (by simp)

end Cslib.LinearAlgebra
