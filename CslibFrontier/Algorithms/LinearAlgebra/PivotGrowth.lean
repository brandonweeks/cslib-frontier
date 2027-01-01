/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.PartialPivot
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases

/-!
# Exponential growth with partial pivoting

[GolubVanLoan2013], §3.4.5, p. 131. The first maximum is always the diagonal
entry. Each trailing update doubles the last column. This gives an exact
pivot value, independent of any floating-point error model.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Equiv Query FlopQuery

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Order n+1 growth example with a variable final column for the induction.
The textbook input has c = 1. -/
def pivotGrowthMatrix (n : ℕ) (c : F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if j = Fin.last n then c else
    if i = j then 1 else if j < i then -1 else 0

private theorem first_pivot (n : ℕ) (c : F) :
    (tracedArgmax (fun i => |pivotGrowthMatrix (n + 1) c i 0|)
      (0 :: (List.finRange (n + 1)).map Fin.succ)).1.getD 0 = 0 := by
  rw [tracedArgmax_eq]
  suffices List.argmax (fun i => |pivotGrowthMatrix (n + 1) c i 0|)
      (0 :: (List.finRange (n + 1)).map Fin.succ) = some 0 by rw [this]; rfl
  apply List.argmax_eq_some_iff.mpr
  refine ⟨List.mem_cons_self, fun i _ => ?_, fun i _ _ => by simp⟩
  have hn : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
  cases i using Fin.cases <;> simp [pivotGrowthMatrix, hn]

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem trailing_growth (n : ℕ) (c : F) :
    let A := pivotGrowthMatrix (n + 1) c
    Matrix.of (fun i j : Fin (n + 1) => A i.succ j.succ - (-1) * A 0 j.succ) =
      pivotGrowthMatrix n (2 * c) := by
  ext i j
  simp only [pivotGrowthMatrix, of_apply, show Fin.last (n + 1) = (Fin.last n).succ from rfl,
    Fin.succ_inj,
    Fin.succ_lt_succ_iff, (Fin.succ_pos j).ne,
    not_lt.mpr (Fin.zero_le j.succ), ite_false]
  split <;> simp [two_mul]

private theorem growth_aux (n : ℕ) (c : F) :
    let t := (partialPivotLU (pivotGrowthMatrix n c)).eval honest
    t.rows = 1 ∧ t.packed (Fin.last n) (Fin.last n) = 2 ^ n * c := by
  induction n generalizing c with
  | zero =>
    rw [(partialPivotLU_succ _).1]
    constructor
    · apply Equiv.ext
      intro i
      apply Fin.ext
      omega
    · simp [pivotGrowthMatrix]
  | succ n ih =>
    have hn : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
    have h0 : pivotGrowthMatrix (n + 1) c 0 0 = 1 := by simp [pivotGrowthMatrix, hn]
    have hi (i : Fin (n + 1)) : pivotGrowthMatrix (n + 1) c i.succ 0 = -1 := by
      simp [pivotGrowthMatrix, hn]
    obtain ⟨hr, hp⟩ := ih (2 * c)
    rw [(partialPivotLU_succ _).1]
    simp only [first_pivot, h0, one_ne_zero, ite_false, swap_self, refl_apply, hi,
      div_one, trailing_growth, hr, Perm.decomposeFin_symm_of_one, of_apply,
      show Fin.last (n + 1) = (Fin.last n).succ from rfl, Fin.cons_succ, hp, pow_succ, mul_assoc]
    exact ⟨rfl, trivial⟩

/-- With first-maximum tie breaking, the order n+1 example undergoes no row
interchanges and its final upper triangular pivot is exactly 2^n. -/
theorem partialPivotLU_growth (n : ℕ) :
    let t := (partialPivotLU (pivotGrowthMatrix n (1 : F))).eval honest
    t.rows = 1 ∧ packedUpper t.packed (Fin.last n) (Fin.last n) = 2 ^ n := by
  simpa [packedUpper] using growth_aux n (1 : F)

private example :
    let t := (partialPivotLU (pivotGrowthMatrix 0 (1 : ℚ))).eval honest
    t.rows = 1 ∧ t.packed 0 0 = 1 := by
  simpa using growth_aux 0 (1 : ℚ)

-- The printed order-four example.
private example :
    let A : Matrix (Fin 4) (Fin 4) ℚ :=
      !![1, 0, 0, 1; -1, 1, 0, 1; -1, -1, 1, 1; -1, -1, -1, 1]
    let t := (partialPivotLU A).eval honest
    t.rows = 1 ∧ t.packed 3 3 = 8 := by
  have he : pivotGrowthMatrix 3 (1 : ℚ) =
      !![1, 0, 0, 1; -1, 1, 0, 1; -1, -1, 1, 1; -1, -1, -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  simpa [he, show (Fin.last 3) = 3 from rfl, show (2 : ℚ) ^ 3 = 8 by decide] using
    growth_aux 3 (1 : ℚ)

end Cslib.LinearAlgebra
