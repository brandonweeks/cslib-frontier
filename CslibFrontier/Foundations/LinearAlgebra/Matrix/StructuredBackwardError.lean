/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Mathlib/LinearAlgebra/Matrix/StructuredBackwardError.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Normed

/-!
# Componentwise feasibility for perturbed systems

Golub and Van Loan, Matrix Computations, fourth edition (2013), §2.6.5, p. 92,
(2.6.13) and the following Oettli–Prager formula. The row argument also
applies to rectangular systems.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

variable {m n : Type*} [Fintype n] {A E : Matrix m n ℝ} {b f : m → ℝ} {x : n → ℝ}
  {ω : ℝ}

/-- Feasibility of a prescribed candidate with componentwise budgets scaled by `ω`. -/
def HasComponentwisePerturbation (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ)
    (E : Matrix m n ℝ) (f : m → ℝ) (ω : ℝ) : Prop :=
  0 ≤ ω ∧ ∃ D : Matrix m n ℝ, ∃ g : m → ℝ, (A + D) *ᵥ x = b + g ∧
    (∀ i j, |D i j| ≤ ω * |E i j|) ∧ ∀ i, |g i| ≤ ω * |f i|

/-- The absolute residual allowed in one row per unit of perturbation. -/
noncomputable def residualScale (E : Matrix m n ℝ) (f : m → ℝ) (x : n → ℝ) (i : m) : ℝ :=
  (∑ j, |E i j| * |x j|) + |f i|

theorem residualScale_nonneg (E : Matrix m n ℝ) (f : m → ℝ) (x : n → ℝ) (i : m) :
    0 ≤ residualScale E f x i := by
  unfold residualScale
  exact add_nonneg (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

private theorem scale_ratio {r s : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ ω) (hr : |r| ≤ ω * s) :
    |r / s| ≤ ω ∧ r / s * s = r := by
  rcases hs.eq_or_lt with h | h
  · subst s
    rw [mul_zero, abs_nonpos_iff] at hr
    simp [hr, hw]
  rw [abs_div, abs_of_pos h]
  exact ⟨(div_le_iff₀ h).mpr hr, div_mul_cancel₀ _ h.ne'⟩

/-- Feasibility reduces to independent residual tests, including rows with zero scale. -/
theorem hasComponentwisePerturbation_iff :
    HasComponentwisePerturbation A b x E f ω ↔
      0 ≤ ω ∧ ∀ i, |(A *ᵥ x) i - b i| ≤ ω * residualScale E f x i := by
  constructor
  · rintro ⟨hw, D, g, he, hd, hg⟩
    refine ⟨hw, fun i => ?_⟩
    rw [add_mulVec] at he
    have hi := congrFun he i
    simp only [Pi.add_apply] at hi
    rw [show (A *ᵥ x) i - b i = g i - (D *ᵥ x) i by linarith,
      residualScale, mul_add, add_comm (ω * ∑ j, _), mul_sum]
    refine (abs_sub _ _).trans (add_le_add (hg i) ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd i j) (abs_nonneg _)
  rintro ⟨hw, hr⟩
  let t i := ((A *ᵥ x) i - b i) / residualScale E f x i
  have ht (i : m) : |t i| ≤ ω ∧ t i * residualScale E f x i = (A *ᵥ x) i - b i :=
    scale_ratio (residualScale_nonneg E f x i) hw (hr i)
  let D : Matrix m n ℝ := of fun i j =>
    -(t i * |E i j|) * (if 0 ≤ x j then 1 else -1)
  refine ⟨hw, D, fun i => t i * |f i|, ?_, ?_, ?_⟩
  · rw [add_mulVec]
    funext i
    simp only [Pi.add_apply]
    have hD : (D *ᵥ x) i = -(t i * ∑ j, |E i j| * |x j|) := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      change D i j * x j = _
      simp only [D, of_apply, mul_assoc, neg_mul]
      split
      · simp [abs_of_nonneg ‹0 ≤ x j›]
      · simp [abs_of_neg (lt_of_not_ge ‹¬ 0 ≤ x j›)]
    rw [hD]
    have hi := (ht i).2
    rw [residualScale, mul_add] at hi
    linarith
  · intro i j
    have h := mul_le_mul_of_nonneg_right (ht i).1 (abs_nonneg (E i j))
    simp only [D, of_apply, abs_mul, abs_neg, abs_abs]
    split <;> simpa using h
  · intro i
    rw [abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right (ht i).1 (abs_nonneg _)

/-- A zero budget is feasible exactly for an exact solution. -/
theorem hasComponentwisePerturbation_zero_iff :
    HasComponentwisePerturbation A b x E f 0 ↔ A *ᵥ x = b := by
  simp [hasComponentwisePerturbation_iff, funext_iff, sub_eq_zero]

/-- Oettli–Prager minimum. The row condition makes division of a zero residual
by a zero scale harmless. A positive residual with zero scale is handled separately. -/
theorem isLeast_componentwisePerturbation [Fintype m] [Nonempty m]
    (hz : ∀ i, residualScale E f x i = 0 → (A *ᵥ x) i = b i) :
    IsLeast {w | HasComponentwisePerturbation A b x E f w}
      (univ.sup' univ_nonempty fun i => |(A *ᵥ x) i - b i| / residualScale E f x i) := by
  let q i := |(A *ᵥ x) i - b i| / residualScale E f x i
  have hq (i : m) : q i ≤ univ.sup' univ_nonempty q := le_sup' q (mem_univ i)
  constructor
  · obtain ⟨i⟩ := ‹Nonempty m›
    refine hasComponentwisePerturbation_iff.mpr ⟨(div_nonneg (abs_nonneg _)
      (residualScale_nonneg E f x i)).trans (hq i), fun j => ?_⟩
    rcases (residualScale_nonneg E f x j).eq_or_lt with h | h
    · simp [hz j h.symm, h.symm]
    exact (div_le_iff₀ h).mp (hq j)
  · intro w hw
    obtain ⟨hw, hr⟩ := hasComponentwisePerturbation_iff.mp hw
    refine sup'_le _ _ fun i _ => ?_
    rcases (residualScale_nonneg E f x i).eq_or_lt with h | h
    · simpa [h.symm] using hw
    exact (div_le_iff₀ h).mpr (hr i)

/-- The infinite-error case of (2.6.13) means that no finite budget works. -/
theorem no_componentwisePerturbation_iff [Finite m] :
    (¬ ∃ w, HasComponentwisePerturbation A b x E f w) ↔
      ∃ i, residualScale E f x i = 0 ∧ (A *ᵥ x) i ≠ b i := by
  let := Fintype.ofFinite m
  constructor
  · intro h
    by_contra! hz
    cases isEmpty_or_nonempty m with
    | inl he => exact h ⟨0, hasComponentwisePerturbation_zero_iff.mpr (Subsingleton.elim _ _)⟩
    | inr hn => exact h ⟨_, (isLeast_componentwisePerturbation hz).1⟩
  · rintro ⟨i, hi, hn⟩ ⟨w, hw⟩
    have hr := (hasComponentwisePerturbation_iff.mp hw).2 i
    simp [hi, sub_eq_zero, hn] at hr

end Cslib.ForMathlib.Matrix
