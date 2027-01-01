/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Invariance
public import CslibFrontier.Probability.SubGaussian
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Variance proxies for Gaussian and sign laws

A centered Gaussian admits its variance as its least moment-generating function
proxy. The usual two-sided tail bound need not give the same proxy in reverse.
The distinction matters when transferring constants between the two definitions.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Definition 4.15 and
  subsequent observations, pp. 85–86.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Cslib.BitString
open scoped NNReal

/-- A centered Gaussian has optimal sub-Gaussian variance proxy equal to its variance. -/
theorem hasSubgaussianMGF_gaussianReal_iff {v c : ℝ≥0} :
    HasSubgaussianMGF id c (gaussianReal 0 v) ↔ v ≤ c := by
  constructor
  · intro h
    have hv := h.variance_le
    rw [variance_id_gaussianReal] at hv
    exact hv
  · intro h
    refine ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => ?_⟩
    simp only [mgf_id_gaussianReal, zero_mul, zero_add]
    gcongr

/-- A fair sign satisfies the two-sided tail estimate with proxy 3/4, yet the
MGF inequality fails with this proxy. Equivalence of sub-Gaussian criteria in the
discussion after Definition 4.15 must allow a change of constants. -/
theorem rademacher_tail_not_hasSubgaussianMGF :
    (∫ x, x ∂rademacher) = 0 ∧
    (∀ t : ℝ, 0 ≤ t → rademacher.real {x | t < |x|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (3 / 4 : ℝ)))) ∧
    ¬ HasSubgaussianMGF id (3 / 4) rademacher := by
  refine ⟨hasInvarianceMoments_rademacher.integral_id, fun t ht => ?_, fun h => ?_⟩
  · have hm : MeasurableSet {x : ℝ | t < |x|} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [← integral_indicator_one hm, integral_rademacher]
    by_cases h : t < 1
    · norm_num [h]
      have he : 0 ≤ Real.log 2 + -t ^ 2 / (3 / 2 : ℝ) := by
        nlinarith [Real.log_two_gt_d9, pow_le_one₀ ht h.le (n := 2)]
      simpa only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
        Real.one_le_exp he
    simp [h, (Real.exp_pos _).le]
  · have hv := h.variance_le
    rw [variance_eq_integral aemeasurable_id, integral_rademacher, integral_rademacher] at hv
    norm_num at hv

end Cslib.Probability
