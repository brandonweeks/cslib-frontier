/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Coding.GaussianNoise
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.Divergence.Information

/-!
# Information through a Gaussian channel

Average the divergence from each translated noise law to the output law.
For Gaussian input the quadratic contribution cancels the variance ratio.
The input need not be centered or have positive variance.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 48, Example 3.3.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

/-- Information in nats from a Gaussian input through independent additive
Gaussian noise, as half the logarithm of one plus the signal-to-noise ratio. -/
theorem measureMutualInfo_gaussianNoise (m : ℝ) (s : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0) :
    measureMutualInfo (gaussianReal m s ⊗ₘ gaussianNoise v) =
      ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2) := by
  let w := s + v
  have hw : s + v ≠ 0 := by positivity
  rw [measureMutualInfo, Measure.fst_compProd, Measure.snd_compProd,
    klDiv_compProd_prod_comp_eq_lintegral]
  simp only [gaussianNoise_apply, gaussianNoise_comp_gaussianReal, klDiv_gaussianReal _ _ hv hw]
  have hi : Integrable (fun x => (x - m) ^ 2) (gaussianReal m s) :=
    ((memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const m)).integrable_sq
  have hj : Integrable (fun x => (v + (x - m) ^ 2) / (w : ℝ)) (gaussianReal m s) :=
    ((integrable_const (v : ℝ)).add hi).div_const (w : ℝ)
  have hk : Integrable (fun x => log (w / v) + (v + (x - m) ^ 2) / w) (gaussianReal m s) :=
    (integrable_const (log (w / v))).add hj
  have ha : Integrable (fun x => (log (w / v) + (v + (x - m) ^ 2) / w - 1) / 2)
      (gaussianReal m s) := (hk.sub (integrable_const 1)).div_const 2
  rw [← ofReal_integral_eq_lintegral_ofReal ha
    (Filter.Eventually.of_forall fun x => gaussianKL_nonneg (x - m) hv hw)]
  rw [integral_div, integral_sub hk (integrable_const _), integral_add (integrable_const _) hj,
    integral_div, integral_add (integrable_const _) hi, integral_sub_mean_sq_gaussianReal]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, w, NNReal.coe_add]
  rw [add_comm (v : ℝ), div_self (by positivity), add_sub_cancel_right,
    add_div, div_self (by positivity), add_comm _ (1 : ℝ)]

end Cslib.Probability
