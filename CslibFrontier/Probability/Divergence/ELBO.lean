/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.DonskerVaradhan
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.Divergence.Product

/-!
# Monte Carlo estimation of the evidence lower bound

For one observation, let `f` be its log likelihood given the latent variable, `Q` the prior,
and `R` the recognition law. Subtracting the log density ratio of recognition law to prior
from `f` gives the log of the joint-to-recognition density ratio in
[PolyanskiyWu2025, Example 4.2, (4.17)–(4.18)]. The evidence lower bound is its expectation.

The expected sum over recognition samples falls short of the corresponding multiple of
the log evidence by the same multiple of the divergence to the posterior. Independence
is unnecessary for this identity. For a diagonal Gaussian encoder, affine transformation
of standard normal coordinates realizes the recognition law and the KL penalty against
the standard normal prior can be evaluated without sampling.
-/

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped NNReal ENNReal

namespace Cslib.Probability

/-- Expected Monte Carlo objective in [PolyanskiyWu2025, Example 4.2, (4.18)].
Index by observation and simulation replicate together. Each posterior is the prior
tilted by that observation's log likelihood. -/
public theorem integral_sum_logLikelihood_sub_llr {α Ω ι : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] [Fintype ι] {Q : Measure α} [IsProbabilityMeasure Q]
    {R : ι → Measure α} [∀ i, IsProbabilityMeasure (R i)] {P : Measure Ω} {X : ι → Ω → α}
    (hX : ∀ i, HasLaw (X i) (R i) P) (hk : ∀ i, klDiv (R i) Q ≠ ⊤) {f : ι → α → ℝ}
    (hf : ∀ i, Integrable (f i) (R i)) (he : ∀ i, Integrable (fun x => exp (f i x)) Q) :
    (∫ ω, ∑ i, (f i (X i ω) - llr (R i) Q (X i ω)) ∂P) =
      ∑ i, (log (∫ x, exp (f i x) ∂Q) - (klDiv (R i) (Q.tilted (f i))).toReal) := by
  have h (i : ι) := (hf i).sub (klDiv_ne_top_iff.mp (hk i)).2
  rw [integral_finsetSum (f := fun i ω => f i (X i ω) - llr (R i) Q (X i ω)) _
    (fun i _ => (hX i).integrable_comp (h i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp (hk i)
  change (∫ ω, ((f i - llr (R i) Q) ∘ X i) ω ∂P) = _
  rw [(hX i).integral_comp (h i).1, integral_sub' (hf i) hi,
    toReal_klDiv_tilted_right (hk i) (hf i) (he i), toReal_klDiv_of_measure_eq hac (by simp)]
  ring

/-- Reparameterization of the diagonal Gaussian recognition model by standard normal noise.
The scale on each coordinate is its standard deviation. -/
public theorem hasLaw_diagonalGaussian {n : ℕ} (m : Fin n → ℝ) (s : Fin n → ℝ≥0) :
    HasLaw (fun z i => m i + s i * z i)
      (Measure.pi fun i => gaussianReal (m i) (s i ^ 2))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  refine ⟨(Measurable.of_eval fun i => by fun_prop).aemeasurable, ?_⟩
  rw [Measure.pi_map_pi (f := fun i x => m i + s i * x) (fun _ => by fun_prop)]
  congr 1
  funext i
  rw [← Function.comp_def (g := fun x : ℝ => (s i : ℝ) * x) (f := fun x => m i + x),
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp only [mul_zero, zero_add, mul_one]
  congr 1

/-- With positive scales, the diagonal Gaussian ELBO is a standard-noise expectation
minus an explicit penalty. Only the log likelihood needs Monte Carlo estimation, as in
[PolyanskiyWu2025, Example 4.2, p. 77]. -/
public theorem integral_sub_llr_diagonalGaussian {n : ℕ} (m : Fin n → ℝ) (s : Fin n → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {f : (Fin n → ℝ) → ℝ}
    (hf : Integrable f (Measure.pi fun i => gaussianReal (m i) (s i ^ 2))) :
    let Q := Measure.pi fun _ : Fin n => gaussianReal 0 1
    let R := Measure.pi fun i => gaussianReal (m i) (s i ^ 2)
    (∫ x, f x - llr R Q x ∂R) =
      (∫ z, f (fun i => m i + s i * z i) ∂Q) -
        ∑ i, ((s i : ℝ) ^ 2 + m i ^ 2 - 1 - log ((s i : ℝ) ^ 2)) / 2 := by
  intro Q R
  have hk : klDiv R Q = ∑ i, ENNReal.ofReal
      (((s i : ℝ) ^ 2 + m i ^ 2 - 1 - log ((s i : ℝ) ^ 2)) / 2) := by
    rw [klDiv_pi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [klDiv_gaussianReal _ _ (pow_ne_zero _ (hs i)) one_ne_zero]
    simp only [NNReal.coe_one, NNReal.coe_pow, one_div, log_inv, div_one, sub_zero]
    congr 1
    ring
  have ht : klDiv R Q ≠ ⊤ := by
    rw [hk]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp ht
  rw [integral_sub hf hi, ← toReal_klDiv_of_measure_eq hac (by simp), hk,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  congr 1
  · exact ((hasLaw_diagonalGaussian m s).integral_comp hf.1).symm
  refine Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal ?_
  have hp : (0 : ℝ) < s i := by exact_mod_cast pos_iff_ne_zero.mpr (hs i)
  linarith [log_le_sub_one_of_pos (sq_pos_of_pos hp), sq_nonneg (m i)]

end Cslib.Probability
