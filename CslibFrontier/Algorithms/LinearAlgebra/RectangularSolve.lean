/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.ForwardSubstitution
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Rectangular lower triangular systems

[GolubVanLoan2013], §3.1.6, pp. 109–110. The leading square block must be
nonsingular. A tall system adds consistency constraints and a wide system
adds free coordinates. Sum indices keep the two blocks explicit.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
  (L : Matrix (Fin n) (Fin n) F) (b : Fin n → F)

private theorem solveLeading (hL : L.IsLowerTriangular) (hd : L.det ≠ 0) :
    ∃ x, forwardSubstitute L b = some x ∧ ∀ y, L *ᵥ y = b ↔ y = x := by
  have h := forwardSubstitute_spec L b hL
  cases hx : forwardSubstitute L b with
  | none => rw [hx] at h; exact (hd h).elim
  | some x => rw [hx] at h; exact ⟨x, rfl, h.2⟩

/-- Solve the leading system and reject a candidate violating any remaining row. -/
def solveTall (A : Matrix (Fin m) (Fin n) F) (c : Fin m → F) : Option (Fin n → F) := do
  let x ← forwardSubstitute L b
  if A *ᵥ x = c then some x else none

/-- The test on the extra rows is complete. In particular, rejection means
the full system has no solution, even when the leading block has size zero. -/
theorem solveTall_eq_some_iff (hL : L.IsLowerTriangular) (hd : L.det ≠ 0)
    (A : Matrix (Fin m) (Fin n) F) (c : Fin m → F) (y : Fin n → F) :
    solveTall L b A c = some y ↔ fromRows L A *ᵥ y = Sum.elim b c := by
  obtain ⟨x, hx, he⟩ := solveLeading L b hL hd
  rw [fromRows_mulVec, Sum.elim_eq_iff, he]
  by_cases hy : y = x
  · subst y
    simp [solveTall, hx]
  · simp [solveTall, hx, hy, Ne.symm hy]

/-- Append prescribed coordinates after the leading solve. -/
def solveWide (tail : Fin m → F) : Option (Fin n ⊕ Fin m → F) :=
  (forwardSubstitute L b).map fun x => Sum.elim x tail

/-- Each tail selects exactly one solution, and any solution is recovered by
supplying its own tail. -/
theorem solveWide_eq_some_iff (hL : L.IsLowerTriangular) (hd : L.det ≠ 0)
    (tail : Fin m → F) (y : Fin n ⊕ Fin m → F) :
    solveWide L b tail = some y ↔
      fromCols L (0 : Matrix (Fin n) (Fin m) F) *ᵥ y = b ∧ y ∘ Sum.inr = tail := by
  obtain ⟨x, hx, he⟩ := solveLeading L b hL hd
  rw [solveWide, hx, Option.map_some, Option.some.injEq, fromCols_mulVec, zero_mulVec,
    add_zero, he]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    cases i <;> rfl

/-- The free tail never causes failure when the leading block is invertible. -/
theorem solveWide_isSome (hL : L.IsLowerTriangular) (hd : L.det ≠ 0)
    (tail : Fin m → F) : (solveWide L b tail).isSome := by
  obtain ⟨x, hx, _⟩ := solveLeading L b hL hd
  simp [solveWide, hx]

private example : solveTall !![(2 : ℚ)] ![6] !![3] ![9] = some ![3] := by
  rw [solveTall_eq_some_iff _ _ (by
      intro i j h
      exact (h.ne (Subsingleton.elim _ _)).elim) (by simp)]
  rw [fromRows_mulVec, Sum.elim_eq_iff]
  constructor <;> funext i <;> fin_cases i <;> norm_num [mulVec, dotProduct]

private example : solveTall !![(2 : ℚ)] ![6] !![3] ![8] = none := by
  cases hx : solveTall !![(2 : ℚ)] ![6] !![3] ![8] with
  | none => rfl
  | some y =>
    rw [solveTall_eq_some_iff _ _ (by
      intro i j h
      exact (h.ne (Subsingleton.elim _ _)).elim) (by simp), fromRows_mulVec,
      Sum.elim_eq_iff] at hx
    have h := congrFun hx.1 0
    have g := congrFun hx.2 0
    norm_num [mulVec, dotProduct] at h g
    linarith

private example : solveWide (0 : Matrix (Fin 0) (Fin 0) ℚ) 0 ![7] =
    some (Sum.elim (0 : Fin 0 → ℚ) ![7]) := by
  rw [solveWide_eq_some_iff _ _ (by intro i; exact Fin.elim0 i) (by simp)]
  exact ⟨Subsingleton.elim _ _, rfl⟩

end Cslib.LinearAlgebra
