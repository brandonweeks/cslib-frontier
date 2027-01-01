/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.UpperSolve
public import CslibFrontier.Algorithms.LinearAlgebra.ForwardSubstitution
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Triangular systems with rectangular coefficient matrices

[GolubVanLoan2013], §3.1.6, pp. 109–110. The leading square block must be
nonsingular. A tall system adds consistency constraints and a wide system
adds free coordinates. Sum indices keep the two blocks explicit.
-/

public section

namespace Cslib.LinearAlgebra

open Query FlopQuery Matrix

section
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

/-! ## Upper triangular systems -/

end

variable {F : Type} [Field F] [DecidableEq F] {n m : ℕ}
variable (U : Matrix (Fin n) (Fin n) F) (rhs : Fin n → F)

private theorem solveUpperLeading (hU : U.IsUpperTriangular) (hd : U.det ≠ 0) :
    ∃ s, (checkedBackSubstitute U rhs).eval honest = some s ∧ ∀ y, U *ᵥ y = rhs ↔ y = s := by
  have h := checkedBackSubstitute_spec U rhs hU
  cases hs : (checkedBackSubstitute U rhs).eval honest with
  | none => rw [hs] at h; exact (hd h).elim
  | some s =>
    rw [hs] at h
    have he : U *ᵥ s = rhs := by
      rw [h.2.1, mulVec_backSubstitute U rhs hU (hU.det_ne_zero_iff.mp hd)]
    have hu := U.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
    exact ⟨s, rfl, fun _ => ⟨fun hy => mulVec_injective_of_isUnit hu (hy.trans he.symm),
      fun hy => hy.symm ▸ he⟩⟩

/-- The extra rows are zero, so their right-hand sides must vanish. -/
def solveTallUpper (c : Fin m → F) : Option (Fin n → F) :=
  if c = 0 then (checkedBackSubstitute U rhs).eval honest else none

/-- With invertible leading block the tall solver returns exactly the solutions. -/
theorem solveTallUpper_eq_some_iff (hU : U.IsUpperTriangular) (hd : U.det ≠ 0)
    (c : Fin m → F) (y : Fin n → F) :
    solveTallUpper U rhs c = some y ↔
      fromRows U (0 : Matrix (Fin m) (Fin n) F) *ᵥ y = Sum.elim rhs c := by
  obtain ⟨s, hs, he⟩ := solveUpperLeading U rhs hU hd
  rw [fromRows_mulVec, Sum.elim_eq_iff, zero_mulVec, he]
  by_cases hc : c = 0 <;> simp [solveTallUpper, hs, hc, eq_comm]

/-- Subtract the effect of the prescribed free coordinates before solving. -/
def solveWideUpper (A : Matrix (Fin n) (Fin m) F) (tail : Fin m → F) :
    Option (Fin n ⊕ Fin m → F) :=
  (checkedBackSubstitute U (rhs - A *ᵥ tail)).eval honest |>.map fun s => Sum.elim s tail

/-- Every solution is obtained by giving the solver its own tail. -/
theorem solveWideUpper_eq_some_iff (hU : U.IsUpperTriangular) (hd : U.det ≠ 0)
    (A : Matrix (Fin n) (Fin m) F) (tail : Fin m → F) (y : Fin n ⊕ Fin m → F) :
    solveWideUpper U rhs A tail = some y ↔
      fromCols U A *ᵥ y = rhs ∧ y ∘ Sum.inr = tail := by
  obtain ⟨s, hs, he⟩ := solveUpperLeading U (rhs - A *ᵥ tail) hU hd
  rw [solveWideUpper, hs, Option.map_some, Option.some.injEq, fromCols_mulVec]
  constructor
  · rintro rfl
    exact ⟨(eq_sub_iff_add_eq.mp ((he _).mpr rfl)), rfl⟩
  · rintro ⟨hy, ht⟩
    rw [ht, ← eq_sub_iff_add_eq, he] at hy
    rw [← hy, ← ht]
    funext i
    cases i <;> rfl

/-- Every prescribed tail is admissible, including when the leading block is empty. -/
theorem solveWideUpper_isSome (hU : U.IsUpperTriangular) (hd : U.det ≠ 0)
    (A : Matrix (Fin n) (Fin m) F) (tail : Fin m → F) :
    (solveWideUpper U rhs A tail).isSome := by
  obtain ⟨s, hs, _⟩ := solveUpperLeading U (rhs - A *ᵥ tail) hU hd
  simp [solveWideUpper, hs]

end Cslib.LinearAlgebra
