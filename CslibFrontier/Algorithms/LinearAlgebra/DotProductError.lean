/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.BinaryRoundoff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith

/-!
# Rounding in a left-to-right dot product

[GolubVanLoan2013], §2.7.6, pp. 98–99. The relative-error model supplies a
perturbation for each product and addition. No independence or sign condition
is needed. The model does not certify the range of any particular format.
-/

public section

namespace Cslib.LinearAlgebra

open Finset

variable {n : ℕ} {u : ℝ}

/-- A finite quadratic remainder for the product of relative factors. -/
theorem relativeError_prod_quadratic (δ : Fin n → ℝ)
    (hδ : ∀ i, |δ i| ≤ u) (hn : n * u ≤ 0.01) :
    |(∏ i, (1 + δ i)) - 1| ≤ n * u + (n * u)^2 := by
  have hp := univ.norm_prod_one_add_sub_one_le δ
  simp only [Real.norm_eq_abs] at hp
  have hs : ∑ i, |δ i| ≤ n * u := by
    simpa using sum_le_sum (s := univ) (fun i _ => hδ i)
  have hnu : 0 ≤ n * u := (sum_nonneg fun i _ => abs_nonneg (δ i)).trans hs
  have he := Real.abs_exp_sub_one_sub_id_le (x := n * u)
    (by rw [abs_of_nonneg hnu]; linarith)
  exact hp.trans (by linarith [Real.exp_le_exp.mpr hs,
    (abs_le.mp he).2])

/-- Lemma 2.7.1. Accumulating bounded relative errors costs at most 1.01 times
the sum of their uniform budgets when that sum is at most 0.01. -/
theorem relativeError_prod_le (δ : Fin n → ℝ)
    (hδ : ∀ i, |δ i| ≤ u) (hn : n * u ≤ 0.01) :
    |(∏ i, (1 + δ i)) - 1| ≤ 1.01 * (n * u) := by
  have hnu : 0 ≤ n * u := by
    cases n with
    | zero => simp
    | succ n =>
      have hu := (abs_nonneg _).trans (hδ 0)
      positivity
  exact (relativeError_prod_quadratic δ hδ hn).trans (by
    linarith [mul_le_mul_of_nonneg_right hn hnu])

/-- Recurrence (2.7.9). The first product is stored directly, so the
addition perturbation at index zero is ignored. -/
noncomputable def roundedDot : {m : ℕ} → (Fin m → ℝ) → (Fin m → ℝ) →
    (Fin m → ℝ) → (Fin m → ℝ) → ℝ
  | 0, _, _, _, _ => 0
  | m + 1, x, y, δ, ε =>
    let i := Fin.last m
    (roundedDot (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) (δ ∘ Fin.castSucc)
      (ε ∘ Fin.castSucc) + x i * y i * (1 + δ i)) * (1 + if m = 0 then 0 else ε i)

/-- Empty accumulation has no local operations. -/
theorem roundedDot_empty (x y δ ε : Fin 0 → ℝ) : roundedDot x y δ ε = 0 := by rw [roundedDot]

/-- Append a rounded product, skipping addition rounding on the first step. -/
theorem roundedDot_succ (x y δ ε : Fin (n + 1) → ℝ) :
    roundedDot x y δ ε =
      (roundedDot (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) (δ ∘ Fin.castSucc)
        (ε ∘ Fin.castSucc) + x (Fin.last n) * y (Fin.last n) * (1 + δ (Fin.last n))) *
        (1 + if n = 0 then 0 else ε (Fin.last n)) := by
  rw [roundedDot]

private def err (δ ε : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if j.val = 0 then δ i else if i ≤ j then ε j else 0

private theorem expandDot (x y δ ε : Fin n → ℝ) :
    roundedDot x y δ ε = ∑ i, x i * y i * ∏ j, (1 + err δ ε i j) := by
  induction n with
  | zero => simp [roundedDot]
  | succ n ih =>
    rw [roundedDot, ih, Fin.sum_univ_castSucc (n := n) (f := fun i =>
      x i * y i * ∏ j, (1 + err δ ε i j)), add_mul, sum_mul]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_castSucc (n := n) (f := fun j => 1 + err δ ε i.castSucc j)]
      simp only [err, Function.comp_apply, Fin.val_castSucc, Fin.castSucc_le_castSucc_iff,
        Fin.val_last, Fin.le_last, ite_true, ite_false, mul_assoc,
        Nat.ne_of_gt (Fin.pos i)]
    · cases n with
      | zero => simp [err]
      | succ n =>
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
        simp [err, Fin.le_def, mul_assoc, show ∀ i : Fin n, ¬n ≤ i.val from
          fun i => Nat.not_le.mpr i.isLt]

/-- The computed dot product equals an exact dot product with componentwise
relative perturbations on the first vector. The quadratic remainder is explicit. -/
theorem roundedDot_backward (x y δ ε : Fin n → ℝ)
    (hδ : ∀ i, |δ i| ≤ u) (hε : ∀ i, i.val ≠ 0 → |ε i| ≤ u) (hn : n * u ≤ 0.01) :
    ∃ w : Fin n → ℝ, roundedDot x y δ ε = ∑ i, (x i * w i) * y i ∧
      ∀ i, |w i - 1| ≤ n * u + (n * u)^2 := by
  refine ⟨fun i => ∏ j, (1 + err δ ε i j), ?_, ?_⟩
  · rw [expandDot]
    exact sum_congr rfl fun i _ => mul_right_comm _ _ _
  · intro i
    refine relativeError_prod_quadratic _ ?_ hn
    intro j
    unfold err
    split_ifs
    · exact hδ i
    · exact hε j (by assumption)
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hδ i)

/-- Finite quadratic coefficient before the relaxation in (2.7.11). -/
theorem roundedDot_error_quadratic (x y δ ε : Fin n → ℝ)
    (hδ : ∀ i, |δ i| ≤ u) (hε : ∀ i, i.val ≠ 0 → |ε i| ≤ u) (hn : n * u ≤ 0.01) :
    |roundedDot x y δ ε - ∑ i, x i * y i| ≤
      (n * u + (n * u)^2) * ∑ i, |x i| * |y i| := by
  obtain ⟨w, hw, hb⟩ := roundedDot_backward x y δ ε hδ hε hn
  rw [hw, ← sum_sub_distrib, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_right_comm (x i) (w i), ← mul_sub_one, abs_mul, abs_mul, mul_comm (|x i| * |y i|)]
  exact mul_le_mul_of_nonneg_right (hb i) (by positivity)

/-- Equation (2.7.11). The absolute error depends on the sum of magnitudes
even when cancellation makes the exact dot product zero. -/
theorem roundedDot_error_le (x y δ ε : Fin n → ℝ)
    (hδ : ∀ i, |δ i| ≤ u) (hε : ∀ i, i.val ≠ 0 → |ε i| ≤ u) (hn : n * u ≤ 0.01) :
    |roundedDot x y δ ε - ∑ i, x i * y i| ≤
      1.01 * (n * u) * ∑ i, |x i| * |y i| := by
  refine (roundedDot_error_quadratic x y δ ε hδ hε hn).trans ?_
  have hu : 0 ≤ n * u := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    exact mul_nonneg (by positivity) ((abs_nonneg _).trans (hδ ⟨0, hn⟩))
  exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hn hu])
    (sum_nonneg fun i _ => by positivity)

private example : roundedDot ![1, 1] ![1, -1] ![1/1000, 0] ![42, 0] = 1/1000 := by
  norm_num [roundedDot, Fin.last, Fin.castSucc, Matrix.cons_val]

namespace Binary

open Float.Model
noncomputable section

variable (f : Format)

/-- Round each product and each subsequent sum. A failed range check stops the computation. -/
def checkedDot : {m : ℕ} → (Fin m → ℝ) → (Fin m → ℝ) → Option ℝ
  | 0, _, _ => some 0
  | m + 1, x, y => do
    let s ← checkedDot (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
    let p ← checkedRound f (x (Fin.last m) * y (Fin.last m))
    if m = 0 then some p else checkedRound f (s + p)

private theorem checkedDot_spec (x y : Fin n → ℝ) {z : ℝ} (h : checkedDot f x y = some z) :
    ∃ δ ε : Fin n → ℝ, z = roundedDot x y δ ε ∧
      (∀ i, |δ i| ≤ ((2 : ℝ) ^ f.mantissaBits)⁻¹) ∧
      (∀ i, |ε i| ≤ ((2 : ℝ) ^ f.mantissaBits)⁻¹) := by
  induction n generalizing z with
  | zero =>
    rw [checkedDot] at h
    cases h
    exact ⟨0, 0, (roundedDot_empty ..).symm, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    simp only [checkedDot, bind, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, p, hp, hz⟩ := h
    obtain ⟨δ, ε, rfl, hd, he⟩ := ih _ _ hs
    obtain ⟨d, rfl, hd'⟩ := checkedRound_spec f hp
    have aux : ∃ e : ℝ, z = (roundedDot (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) δ ε +
        x (Fin.last m) * y (Fin.last m) * (1 + d)) * (1 + if m = 0 then 0 else e) ∧
        |e| ≤ ((2 : ℝ) ^ f.mantissaBits)⁻¹ := by
      split at hz
      · subst m
        cases hz
        exact ⟨0, by simp [roundedDot_empty], by simp⟩
      · simp only [ite_eq_right ‹m ≠ 0›]
        exact checkedRound_spec f hz
    obtain ⟨e, hz', he'⟩ := aux
    refine ⟨Fin.snoc δ d, Fin.snoc ε e, ?_, ?_, ?_⟩
    · simpa [roundedDot, Function.comp_def] using hz'
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using hd'
      | cast j => simpa using hd j
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using he'
      | cast j => simpa using he j

/-- Equation (2.7.11) for successful nearest binary rounding with range checks. -/
theorem checkedDot_error_le (x y : Fin n → ℝ) {z : ℝ} (h : checkedDot f x y = some z)
    (hn : n * ((2 : ℝ) ^ f.mantissaBits)⁻¹ ≤ 0.01) :
    |z - ∑ i, x i * y i| ≤
      1.01 * (n * ((2 : ℝ) ^ f.mantissaBits)⁻¹) * ∑ i, |x i| * |y i| := by
  obtain ⟨δ, ε, rfl, hd, he⟩ := checkedDot_spec f x y h
  exact roundedDot_error_le x y δ ε hd (fun i _ => he i) hn

example (y : Fin n → ℝ) : checkedDot f 0 y = some 0 := by
  induction n with
  | zero => rw [checkedDot]
  | succ m ih =>
    rw [checkedDot, show (0 : Fin (m + 1) → ℝ) ∘ Fin.castSucc = 0 from rfl, ih]
    simp [checkedRound_zero]

example : checkedDot Format.binary64 ![1, -1] ![1, 1] = some 0 := by
  simp [checkedDot, Fin.last, Fin.castSucc, checkedRound_zero,
    checkedRound_binary64_unit 1 (by simp), checkedRound_binary64_unit (-1) (by simp)]

example : checkedDot f (fun _ : Fin 1 => (2 : ℝ) ^ f.minExponent / 4)
    (fun _ => 1) = none := by
  obtain ⟨h, bad⟩ := underflow_counterexample f
  suffices checkedRound f (2 ^ f.minExponent / 4) = none by simp [checkedDot, this]
  cases hr : checkedRound f (2 ^ f.minExponent / 4) with
  | none => rfl
  | some y =>
    exact False.elim (bad (Nearest.relative f h ((checkedRound_success f _).mp ⟨y, hr⟩)))

end
end Binary
end Cslib.LinearAlgebra
