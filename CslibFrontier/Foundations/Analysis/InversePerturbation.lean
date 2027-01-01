/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/Normed/Ring/Units.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Ring

/-!
# Finite inverse perturbation bounds

[GolubVanLoan2013], §2.3.4, pp. 74–75. We keep the product order of the
statement of Theorem 2.3.4 by factoring the unperturbed element on the left.
The Neumann series variable is the negative of the relative perturbation.
-/

public section

namespace Cslib.ForMathlib

open Ring

variable {R : Type*} [NormedRing R] [CompleteSpace R] [NormOneClass R]

/-- Lemma 2.3.3. The geometric series represents the inverse and bounds its norm. -/
theorem inverse_one_sub_neumann {P : R} (hp : ‖P‖ < 1) :
    IsUnit (1 - P) ∧ HasSum (fun k : ℕ => P ^ k) (inverse (1 - P)) ∧
      ‖inverse (1 - P)‖ ≤ 1 / (1 - ‖P‖) := by
  refine ⟨isUnit_one_sub_of_norm_lt_one hp, hasSum_geom_series_inverse P hp, ?_⟩
  rw [← geom_series_eq_inverse P hp]
  simpa only [norm_one, sub_self, zero_add, one_div] using tsum_geometric_le_of_norm_lt_one P hp

/-- The deviation from the identity is controlled by the series after its constant term. -/
theorem norm_inverse_one_sub_sub_one_le {P : R} (hp : ‖P‖ < 1) :
    ‖inverse (1 - P) - 1‖ ≤ ‖P‖ / (1 - ‖P‖) := by
  obtain ⟨hu, _, hb⟩ := inverse_one_sub_neumann hp
  have he := mul_inverse_cancel _ hu
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at he
  rw [he, add_sub_cancel_left]
  refine (norm_mul_le _ _).trans ?_
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hb (norm_nonneg P)

/-- Theorem 2.3.4. A small left-relative perturbation preserves invertibility
and gives an explicit bound on the absolute change of the inverse. -/
theorem inverse_add_perturbation {A E : R} (ha : IsUnit A) (hr : ‖inverse A * E‖ < 1) :
    IsUnit (A + E) ∧ ‖inverse (A + E) - inverse A‖ ≤
      ‖E‖ * ‖inverse A‖ ^ 2 / (1 - ‖inverse A * E‖) := by
  have hp : ‖-(inverse A * E)‖ < 1 := by rwa [norm_neg]
  have hf : A + E = A * (1 - -(inverse A * E)) := by
    rw [sub_neg_eq_add, mul_add, mul_one, mul_inverse_cancel_left _ _ ha]
  rw [hf]
  refine ⟨ha.mul (inverse_one_sub_neumann hp).1, ?_⟩
  rw [Ring.inverse_mul (Or.inl ha), ← sub_one_mul]
  have hb := norm_inverse_one_sub_sub_one_le hp
  rw [norm_neg] at hb
  refine (norm_mul_le _ _).trans ?_
  calc
    _ ≤ (‖inverse A‖ * ‖E‖ / (1 - ‖inverse A * E‖)) * ‖inverse A‖ :=
      mul_le_mul_of_nonneg_right (hb.trans (div_le_div_of_nonneg_right
        (norm_mul_le _ _) (sub_nonneg.mpr hr.le))) (norm_nonneg _)
    _ = _ := by ring

-- A negative perturbation of the real unit attains the upper bound.
private example :
    let A : ℝ := 1
    let E : ℝ := -(1 / 2)
    IsUnit A ∧ ‖inverse A * E‖ < 1 ∧
      ‖inverse (A + E) - inverse A‖ = ‖E‖ * ‖inverse A‖ ^ 2 / (1 - ‖inverse A * E‖) := by
  norm_num [Ring.inverse_eq_inv, Real.norm_eq_abs]

-- Equality at the threshold permits cancellation.
private example : ‖inverse (1 : ℝ) * (-1)‖ = 1 ∧ ¬ IsUnit ((1 : ℝ) + (-1)) := by
  simp

end Cslib.ForMathlib
