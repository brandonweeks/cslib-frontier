/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.DotProductError
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative error in the Euclidean norm

[GolubVanLoan2013], §2.7, P2.7.1 and P2.7.4, p. 102. The local relative-error
model covers a left-to-right sum of squares followed by one rounded square root.
The finite remainders are original. The model assumes that the local bounds
hold, so a concrete format still needs range checks on intermediate results.
-/

public section

namespace Cslib.LinearAlgebra

open Finset

variable {n : ℕ} {u : ℝ}

/-- P2.7.1. The nonnegative summands prevent cancellation, so the self dot
product admits a relative bound even when the vector is zero. -/
theorem roundedDot_self_relative (x : EuclideanSpace ℝ (Fin n)) (δ ε : Fin n → ℝ)
    (hu : 0 ≤ u) (hδ : ∀ i, |δ i| ≤ u) (hε : ∀ i, |ε i| ≤ u) (hn : n * u ≤ 0.01) :
    ∃ α : ℝ, roundedDot x x δ ε = ‖x‖ ^ 2 * (1 + α) ∧ |α| ≤ n * u + (n * u) ^ 2 := by
  obtain ⟨w, hw, hb⟩ := roundedDot_backward x x δ ε hδ (fun i _ => hε i) hn
  have h : |roundedDot x x δ ε - ‖x‖ ^ 2| ≤ (n * u + (n * u) ^ 2) * ‖x‖ ^ 2 := by
    rw [hw, EuclideanSpace.real_norm_sq_eq, ← sum_sub_distrib, Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [show x i * w i * x i - x i ^ 2 = (w i - 1) * x i ^ 2 by ring, abs_mul,
      abs_of_nonneg (sq_nonneg (x i))]
    exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)
  by_cases hz : x = 0
  · subst x
    refine ⟨0, ?_, by rw [abs_zero]; positivity⟩
    simpa using h
  have hp : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) _
  refine ⟨(roundedDot x x δ ε - ‖x‖ ^ 2) / ‖x‖ ^ 2, ?_, ?_⟩
  · rw [mul_add, mul_one, mul_div_cancel₀ _ hp.ne', add_sub_cancel]
  · rwa [abs_div, abs_of_pos hp, div_le_iff₀ hp]

/-- Apply a rounded square root, with local relative error σ, to the rounded
sum of squares. -/
noncomputable def roundedEuclideanNorm (x : EuclideanSpace ℝ (Fin n))
    (δ ε : Fin n → ℝ) (σ : ℝ) : ℝ :=
  Real.sqrt (roundedDot x x δ ε) * (1 + σ)

private theorem sqrtRelative {α ρ σ : ℝ} (hα : |α| ≤ ρ) (hρ : ρ ≤ 1) (hσ : |σ| ≤ u) :
    |Real.sqrt (1 + α) * (1 + σ) - 1| ≤
      u + (1 + u) * (ρ / (1 + Real.sqrt (1 - ρ))) := by
  have hlo : 1 - ρ ≤ 1 + α := by linarith [(abs_le.mp hα).1]
  have hs : |Real.sqrt (1 + α) - 1| ≤ ρ / (1 + Real.sqrt (1 - ρ)) := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (add_le_add_right (Real.sqrt_le_sqrt hlo) _)
      (abs_nonneg _)).trans ?_
    rw [← abs_of_nonneg (show 0 ≤ 1 + Real.sqrt (1 + α) by positivity), ← abs_mul,
      show (Real.sqrt (1 + α) - 1) * (1 + Real.sqrt (1 + α)) = α by
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 + α by linarith)]]
    exact hα
  rw [show Real.sqrt (1 + α) * (1 + σ) - 1 =
    σ + (1 + σ) * (Real.sqrt (1 + α) - 1) by ring]
  refine (abs_add_le _ _).trans (add_le_add hσ ?_)
  rw [abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (add_le_add (le_of_eq abs_one) hσ))
    hs (abs_nonneg _) (by linarith [abs_nonneg σ])

/-- P2.7.4. Both the radicand and the result are nonnegative. With
`ρ = n u + (n u)²`, the bound rationalizes the square-root perturbation
and accounts separately for rounding the square root itself. -/
theorem roundedEuclideanNorm_relative (x : EuclideanSpace ℝ (Fin n)) (δ ε : Fin n → ℝ)
    (σ : ℝ) (hu : 0 ≤ u) (hδ : ∀ i, |δ i| ≤ u) (hε : ∀ i, |ε i| ≤ u)
    (hσ : |σ| ≤ u) (hn : n * u ≤ 0.01) :
    let ρ := n * u + (n * u) ^ 2
    0 ≤ roundedDot x x δ ε ∧ 0 ≤ roundedEuclideanNorm x δ ε σ ∧
      ∃ β : ℝ, roundedEuclideanNorm x δ ε σ = ‖x‖ * (1 + β) ∧
        |β| ≤ u + (1 + u) * (ρ / (1 + Real.sqrt (1 - ρ))) := by
  obtain ⟨α, h, ha⟩ := roundedDot_self_relative x δ ε hu hδ hε hn
  have hρ : n * u + (n * u) ^ 2 ≤ 1 := by
    nlinarith [show 0 ≤ n * u by positivity]
  refine ⟨?_, ?_, ?_⟩
  · rw [h]
    exact mul_nonneg (sq_nonneg _) (by linarith [(abs_le.mp ha).1])
  · rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp [roundedEuclideanNorm, roundedDot_empty]
    have hnu : u ≤ n * u := le_mul_of_one_le_left hu (by exact_mod_cast hn')
    exact mul_nonneg (Real.sqrt_nonneg _) (by linarith [(abs_le.mp hσ).1])
  · refine ⟨Real.sqrt (1 + α) * (1 + σ) - 1, ?_, sqrtRelative ha hρ hσ⟩
    rw [roundedEuclideanNorm, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      add_sub_cancel, mul_assoc]

-- The relative formulation imposes no nonzero-input side condition.
private example (δ ε : Fin n → ℝ) (σ : ℝ) (hu : 0 ≤ u)
    (hδ : ∀ i, |δ i| ≤ u) (hε : ∀ i, |ε i| ≤ u) (hσ : |σ| ≤ u) (hn : n * u ≤ 0.01) :
    roundedEuclideanNorm 0 δ ε σ = 0 := by
  obtain ⟨_, _, β, he, _⟩ := roundedEuclideanNorm_relative 0 δ ε σ hu hδ hε hσ hn
  simpa using he

-- With all errors zero the computation agrees with the Euclidean norm in every dimension.
private example (x : EuclideanSpace ℝ (Fin n)) :
    roundedEuclideanNorm x 0 0 0 = ‖x‖ := by
  obtain ⟨_, _, β, he, hb⟩ := roundedEuclideanNorm_relative x 0 0 0 (u := 0)
    le_rfl (by simp) (by simp) (by simp) (by norm_num)
  have hz : β = 0 := by simpa using hb
  simpa [hz] using he

end Cslib.LinearAlgebra
