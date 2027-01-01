/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.DifferentialEntropy.Extended
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Realizing discrete laws of log density

A histogram with interval widths chosen to compensate for prescribed heights
realizes any discrete law of log density. This gives a probability density for
which the differential entropy integral has no value, even in the extended reals.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 27, footnote 1.
-/

public section

namespace Cslib.Probability

open MeasureTheory Real Set
open scoped ENNReal

/-- Any countable distribution of log density values is realizable on the real line.
Place mass `p n` at density `exp (h n)` on consecutive half-open intervals. -/
theorem exists_lintegral_log_rnDeriv_eq_tsum (p h : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hs : HasSum p 1) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P ≪ volume ∧
      ∀ g : ℝ → ℝ≥0∞, (∫⁻ x, g (log (P.rnDeriv volume x).toReal) ∂P) =
        ∑' n, ENNReal.ofReal (p n) * g (h n) := by
  let a (n : ℕ) := ∑ k ∈ Finset.range n, p k / exp (h k)
  let I (n : ℕ) := Ico (a n) (a (n + 1))
  have ha : Monotone a := monotone_nat_of_le_succ fun n => by
    simp only [a, Finset.sum_range_succ, le_add_iff_nonneg_right]
    exact div_nonneg (hp n) (exp_pos _).le
  let d (n : ℕ) := (I n).indicator fun _ => ENNReal.ofReal (exp (h n))
  have hd (n : ℕ) : Measurable (d n) := measurable_const.indicator measurableSet_Ico
  let D := ∑' n, d n
  have hm : Measurable D := by
    show Measurable (fun x => D x)
    simp only [D, ENNReal.tsum_apply]
    exact Measurable.tsum hd
  have hD (n : ℕ) (x : ℝ) (hx : x ∈ I n) : D x = ENNReal.ofReal (exp (h n)) := by
    rw [show D x = _ from ENNReal.tsum_apply, tsum_eq_single n]
    · exact indicator_of_mem hx _
    exact fun k hk => indicator_of_notMem
      (disjoint_left.mp (ha.pairwise_disjoint_on_Ico_succ hk.symm) hx) _
  let P := volume.withDensity D
  have hac : P ≪ volume := withDensity_absolutelyContinuous _ _
  have he (g : ℝ → ℝ≥0∞) : (∫⁻ x, g (log (P.rnDeriv volume x).toReal) ∂P) =
      ∑' n, ENNReal.ofReal (p n) * g (h n) := by
    have hr : P.rnDeriv volume =ᵐ[P] D := hac.ae_le (Measure.rnDeriv_withDensity volume hm)
    refine (lintegral_congr_ae (hr.fun_comp fun u => g (log u.toReal))).trans ?_
    simp only [Function.comp_apply]
    unfold P D
    rw [withDensity_tsum hd, lintegral_sum_measure]
    refine tsum_congr fun n => ?_
    rw [withDensity_indicator measurableSet_Ico, withDensity_const, lintegral_smul_measure]
    have hi : ∀ᵐ x ∂volume.restrict (I n), g (log (D x).toReal) = g (h n) := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      rw [hD n x hx, ENNReal.toReal_ofReal (exp_pos _).le, log_exp]
    change ENNReal.ofReal (exp (h n)) • (∫⁻ x in I n, g (log (D x).toReal)) = _
    rw [lintegral_congr_ae hi, lintegral_const, Measure.restrict_apply_univ, smul_eq_mul,
      mul_comm (g _), ← mul_assoc]
    simp only [I, volume_Ico, a, Finset.sum_range_succ, add_sub_cancel_left,
      ← ENNReal.ofReal_mul (exp_pos _).le, mul_div_cancel₀ _ (exp_pos _).ne']
  refine ⟨P, ⟨?_⟩, hac, he⟩
  simpa [← ENNReal.ofReal_tsum_of_nonneg hp hs.summable, hs.tsum_eq] using he (fun _ => 1)

private lemma infinite_part {c : ℝ} (hc : 0 < c) (v : ℕ → ℝ)
    (j : ℕ) (hj : j ≤ 1) (hv : ∀ n : ℕ, v (2 * n + j) = (2 * n + j : ℕ)) :
    ∑' n : ℕ, ENNReal.ofReal (c / (n : ℝ) ^ 2) * ENNReal.ofReal (v n) = ⊤ := by
  by_contra h
  have hs := (ENNReal.summable_toReal h).comp_injective
    (show Function.Injective (fun n : ℕ => 2 * n + j) by intro a b hab; dsimp at hab; omega)
  apply Real.not_summable_one_div_natCast
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hs.mul_left (3 / c))
  simp only [Function.comp_apply, hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
    0 ≤ c / ((2 * n + j : ℕ) : ℝ) ^ 2), ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, div_zero]
    positivity
  have hk : 0 < ((2 * n + j : ℕ) : ℝ) := by positivity
  have hb : ((2 * n + j : ℕ) : ℝ) ≤ 3 * n := by
    exact_mod_cast (show 2 * n + j ≤ 3 * n by omega)
  field_simp
  linarith

/-- A probability density with undefined differential entropy, as in footnote 1 on
p. 27 of [PolyanskiyWu2025]. The mass of interval `n ≥ 1` is proportional to `1/n²`,
while the log density there is `(-1)^n n`. Both entropy parts diverge. -/
theorem exists_extendedDiffEntropy_eq_none :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P ≪ volume ∧
      extendedDiffEntropy P volume = none := by
  let w (n : ℕ) := 1 / (n : ℝ) ^ 2
  have hw : Summable w := Real.summable_one_div_nat_pow.mpr (by decide)
  have ht : 0 < ∑' n, w n := hw.tsum_pos (fun n => by unfold w; positivity) 1 (by norm_num [w])
  let c := (∑' n, w n)⁻¹
  have hc : 0 < c := inv_pos.mpr ht
  have hs : HasSum (fun n : ℕ => c / (n : ℝ) ^ 2) 1 := by
    simpa only [w, mul_one_div, c, inv_mul_cancel₀ ht.ne'] using hw.hasSum.mul_left c
  let h (n : ℕ) := (-1 : ℝ) ^ n * n
  obtain ⟨P, hP, ha, he⟩ := exists_lintegral_log_rnDeriv_eq_tsum _ h
    (fun n => by positivity) hs
  refine ⟨P, hP, ha, ?_⟩
  have h₀ := infinite_part hc h 0 (by decide) fun n => by simp [h, pow_mul]
  have h₁ := infinite_part hc (fun n => -h n) 1 (by decide) fun n => by
    simp [h, pow_succ, pow_mul]
  rw [extendedDiffEntropy_eq_expectation ha, he (fun x => ENNReal.ofReal (-x)),
    he ENNReal.ofReal, h₀, h₁]
  simp

end Cslib.Probability
