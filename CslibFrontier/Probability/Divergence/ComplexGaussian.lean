/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.Divergence.Product

/-!
# Divergence of circular complex Gaussians

Each real component has half the complex variance. Adding the two real divergences
therefore gives coefficient one on the squared mean displacement divided by the
reference variance. This corrects the factor of one half in the scalar formula (2.9)
and agrees with the one-dimensional case of the vector formula on p. 24.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Example 2.3, pp. 23–24.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped NNReal ENNReal

/-- Complex Gaussian with mean `m` and variance `v`, with independent Gaussian real and
imaginary parts of variance `v / 2`. -/
noncomputable def gaussianComplex (m : ℂ) (v : ℝ≥0) : Measure ℂ :=
  ((gaussianReal m.re (v / 2)).prod (gaussianReal m.im (v / 2))).map
    Complex.measurableEquivRealProd.symm

instance (m : ℂ) (v : ℝ≥0) : IsProbabilityMeasure (gaussianComplex m v) :=
  (Measure.isProbabilityMeasure_map_iff
    Complex.measurableEquivRealProd.symm.measurable.aemeasurable).mpr inferInstance

/-- Divergence in nats between scalar complex Gaussians of positive variance.
The mean term corrects (2.9) of [PolyanskiyWu2025], Example 2.3. -/
theorem klDiv_gaussianComplex (m₁ m₀ : ℂ) {v₁ v₀ : ℝ≥0} (h₁ : v₁ ≠ 0) (h₀ : v₀ ≠ 0) :
    klDiv (gaussianComplex m₁ v₁) (gaussianComplex m₀ v₀) =
      ENNReal.ofReal (‖m₁ - m₀‖ ^ 2 / v₀ + log (v₀ / v₁) + v₁ / v₀ - 1) := by
  have h : ∀ x : ℝ, 0 ≤ (log ((v₀ : ℝ) / v₁) + (v₁ / 2 + x ^ 2) / (v₀ / 2) - 1) / 2 := by
    intro x
    have ht := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < v₀ / v₁ by positivity)
    rw [inv_div] at ht
    rw [add_div, div_div_div_cancel_right₀ two_ne_zero]
    linarith [show 0 ≤ x ^ 2 / (v₀ / 2 : ℝ) by positivity]
  rw [gaussianComplex, gaussianComplex, klDiv_map_measurableEquiv, klDiv_prod,
    klDiv_gaussianReal _ _ (by positivity) (by positivity),
    klDiv_gaussianReal _ _ (by positivity) (by positivity)]
  simp only [NNReal.coe_div, NNReal.coe_ofNat, div_div_div_cancel_right₀ (two_ne_zero (α := ℝ)),
    ← ENNReal.ofReal_add (h _) (h _), Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  congr 1
  ring

-- With unit variance and means one unit apart, (2.9) would give half a nat.
private example : klDiv (gaussianComplex 1 1) (gaussianComplex 0 1) = 1 := by
  rw [klDiv_gaussianComplex _ _ one_ne_zero one_ne_zero]
  norm_num

end Cslib.Probability
