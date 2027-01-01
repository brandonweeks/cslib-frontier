/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.PackedLU
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large factors for a positive quadratic form

[GolubVanLoan2013], §4.2.1, printed p. 161 after Corollary 4.2.4.
Eliminating the first column adds m²/ε to ε, correcting the printed 1 + m²/ε.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

theorem packedLU_skew_pair (ε m : ℝ) (he : 0 < ε) :
    (!![ε, m; -m, ε]).toQuadraticForm'.PosDef ∧
      packedLU !![ε, m; -m, ε] = some !![ε, m; -m / ε, ε + m^2 / ε] := by
  constructor
  · intro x hx
    rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply']
    have hs : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_cases h : x 0 = 0
      · have hn : x 1 ≠ 0 := fun hz => hx (by funext i; fin_cases i <;> assumption)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    convert mul_pos he hs using 1
    simp only [dotProduct, Fin.sum_univ_two, mulVec]
    change x 0 * (ε * x 0 + m * x 1) + x 1 * (-m * x 0 + ε * x 1) = _
    ring
  · rw [packedLU_succ, ite_eq_right (fun h => he.ne' h.2), packedLU_succ,
      ite_eq_right (fun h => h.1 rfl), packedLU_zero]
    simp only [Option.map_some, Option.some.injEq]
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | (change ε - -m / ε * m = ε + m^2 / ε; ring)

/-- Even with all input entries bounded by one, both the multiplier magnitude
and the final pivot can exceed any prescribed nonnegative threshold. -/
theorem packedLU_unbounded_of_quadratic_pos (M : ℝ) (hM : 0 ≤ M) :
    ∃ A P : Matrix (Fin 2) (Fin 2) ℝ, A.toQuadraticForm'.PosDef ∧
      (∀ i j, |A i j| ≤ 1) ∧ packedLU A = some P ∧ M < |P 1 0| ∧ M < P 1 1 := by
  let ε := (M + 1)⁻¹
  have ht : 0 < M + 1 := by linarith
  have he : 0 < ε := inv_pos.mpr ht
  have hb : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨hp, h⟩ := packedLU_skew_pair ε 1 he
  refine ⟨_, _, hp, ?_, h, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [abs_of_pos he, hb]
  · change M < |(-1 : ℝ) / ε|
    rw [neg_div, abs_neg, one_div, abs_of_pos (inv_pos.mpr he), show ε⁻¹ = M + 1 from inv_inv _]
    linarith
  · change M < ε + (1 : ℝ)^2 / ε
    rw [one_pow, one_div, show ε⁻¹ = M + 1 from inv_inv _]
    linarith

-- The printed factors have bottom-right product entry one instead of ε.
private example :
    !![(1 : ℚ), 0; -1 / 2, 1] * !![(2 : ℚ), 1; 0, 1 + 1^2 / 2] ≠
      !![(2 : ℚ), 1; -1, 2] := by
  intro h
  have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => A 1 1) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at this

end Cslib.LinearAlgebra
