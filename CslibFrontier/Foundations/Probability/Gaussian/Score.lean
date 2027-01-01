/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import Mathlib.Analysis.Calculus.Gradient.Basic
import CslibFrontier.Foundations.Probability.Gaussian.WeightMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Differentiating a Gaussian convolution

The width convention for `gaussianWeight` gives variance `s ^ 2 / (2 * π)`.
By absorbing the radial factor into a wider Gaussian, the derivative can
be integrated against any integrable scalar observable.

This is a step toward [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Lemma 3.15, p. 60.
-/

public section

namespace ProbabilityTheory

open MeasureTheory InnerProductSpace
open Cslib.ForMathlib.ProbabilityTheory (gaussianWeight_le_one)
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {s : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
private lemma weight_deriv (x y : E) (r : ℝ) :
    HasFDerivAt (fun z => gaussianWeight s (z - x) * r)
      (toDual ℝ E (((2 * Real.pi / s ^ 2) * (gaussianWeight s (y - x) * r)) • (x - y))) y := by
  have h := (((((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq.const_mul
    (-Real.pi)).mul_const (s ^ 2)⁻¹).exp).mul_const r
  unfold gaussianWeight
  simp only [div_eq_mul_inv]
  convert h using 1 <;> try rfl
  ext v
  simp
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_weight_sub (s : ℝ) (z : E) :
    Continuous (fun x => gaussianWeight s (z - x)) := by
  unfold gaussianWeight
  fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_weight_le (s : ℝ) (x : E) : ‖gaussianWeight s x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (gaussianWeight_pos _ _).le]
  exact gaussianWeight_le_one _ _

/-- The gradient of a Gaussian convolution with an integrable weight. -/
theorem hasGradientAt_gaussianWeight_integral (hs : 0 < s) {f : E → ℝ}
    (hf : Integrable f μ) (y : E) :
    HasGradientAt (fun z => ∫ x, gaussianWeight s (z - x) * f x ∂μ)
      (∫ x, ((2 * Real.pi / s ^ 2) * (gaussianWeight s (y - x) * f x)) • (x - y) ∂μ) y := by
  let c := 2 * Real.pi / s ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hi (z : E) : Integrable (fun x => gaussianWeight s (z - x) * f x) μ :=
    hf.bdd_mul (continuous_weight_sub s z).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => norm_weight_le _ _)
  erw [hasGradientAt_iff_hasFDerivAt, ← (toDual ℝ E).toLinearIsometry.integral_comp_comm]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z x => gaussianWeight s (z - x) * f x)
    (F' := fun z x => toDual ℝ E ((c * (gaussianWeight s (z - x) * f x)) • (x - z)))
    (s := Set.univ) (bound := fun x => (c * s) * ‖f x‖) (by simp)
    (Filter.Eventually.of_forall fun z => (hi z).aestronglyMeasurable) (hi y) ?_ ?_
    (hf.norm.const_mul _) (Filter.Eventually.of_forall fun x z _ => weight_deriv x z (f x))
  · exact (toDual ℝ E).continuous.comp_aestronglyMeasurable
      (((hi y).aestronglyMeasurable.const_mul c).smul
        (continuous_id.sub continuous_const).aestronglyMeasurable)
  filter_upwards with x z _
  rw [LinearIsometryEquiv.norm_map, norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg hc.le,
    Real.norm_of_nonneg (gaussianWeight_pos _ _).le, norm_sub_rev]
  have h := (norm_mul_gaussianWeight_le s hs (z - x)).trans
    (mul_le_of_le_one_right hs.le (gaussianWeight_le_one (2 * s) (z - x)))
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hc.le) (norm_nonneg (f x))
    using 1
  ring

variable [IsProbabilityMeasure μ]

/-- The Gaussian likelihood averaged under the prior, omitting the common
normalization constant. The variance is the squared width divided by 2π. -/
@[expose] noncomputable def gaussianEvidence (μ : Measure E) (s : ℝ) (y : E) : ℝ :=
  ∫ x, gaussianWeight s (y - x) ∂μ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The likelihood is integrable under every prior. -/
theorem integrable_gaussianWeight_sub (μ : Measure E) [IsProbabilityMeasure μ] (s : ℝ) (y : E) :
    Integrable (fun x => gaussianWeight s (y - x)) μ :=
  (integrable_const (1 : ℝ)).mono' (continuous_weight_sub s y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => norm_weight_le _ _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Every observation has strictly positive averaged likelihood. -/
theorem gaussianEvidence_pos (μ : Measure E) [IsProbabilityMeasure μ] (s : ℝ) (y : E) :
    0 < gaussianEvidence μ s y := by
  rw [gaussianEvidence, integral_pos_iff_support_of_nonneg
    (fun x => (gaussianWeight_pos _ _).le) (integrable_gaussianWeight_sub μ s y)]
  simp [Function.support, (gaussianWeight_pos s _).ne']

/-- Mean of the input under Gaussian likelihood weighting, with the same
width convention as `gaussianEvidence`. -/
@[expose] noncomputable def gaussianWeightedMean (μ : Measure E) (s : ℝ) (y : E) : E :=
  (gaussianEvidence μ s y)⁻¹ • ∫ x, gaussianWeight s (y - x) • x ∂μ

private lemma gaussianWeightedMean_sub (s : ℝ) (hi : Integrable (fun x => x) μ) (y : E) :
    gaussianWeightedMean μ s y - y =
      (gaussianEvidence μ s y)⁻¹ • ∫ x, gaussianWeight s (y - x) • (x - y) ∂μ := by
  have hx : Integrable (fun x => gaussianWeight s (y - x) • x) μ :=
    hi.bdd_smul 1 (continuous_weight_sub s y).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => norm_weight_le _ _)
  have hy := (integrable_gaussianWeight_sub μ s y).smul_const y
  simp only [smul_sub, integral_sub hx hy, integral_smul_const, gaussianWeightedMean]
  rw [← show gaussianEvidence μ s y = (∫ x, gaussianWeight s (y - x) ∂μ) from rfl,
    inv_smul_smul₀ (gaussianEvidence_pos μ s y).ne']

/-- The score of the Gaussian convolution equals the displacement toward
the likelihood-weighted input mean divided by the noise variance. -/
theorem hasGradientAt_log_gaussianEvidence (hs : 0 < s)
    (hi : Integrable (fun x => x) μ) (y : E) :
    HasGradientAt (fun z => Real.log (gaussianEvidence μ s z))
      ((2 * Real.pi / s ^ 2) • (gaussianWeightedMean μ s y - y)) y := by
  have h := hasGradientAt_gaussianWeight_integral hs (integrable_const (μ := μ) (1 : ℝ)) y
  simp only [mul_one] at h
  have hp := (gaussianEvidence_pos μ s y).ne'
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h.hasFDerivAt.log hp using 1 <;> try rfl
  simp only [← smul_smul, integral_smul]
  rw [← map_smul, gaussianWeightedMean_sub s hi,
    ← show gaussianEvidence μ s y = (∫ x, gaussianWeight s (y - x) ∂μ) from rfl,
    smul_comm (gaussianEvidence μ s y)⁻¹]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma radial_moment_le (s : ℝ) (y : E) (r : E → ℝ) (hr : Integrable r μ)
    (hn : ∀ x, 0 ≤ r x) (k : ℝ → ℝ) (hk : AntitoneOn k (Set.Ici 0))
    (he : ∀ x, gaussianWeight s (y - x) = k (r x)) :
    (∫ x, gaussianWeight s (y - x) * r x ∂μ) ≤ gaussianEvidence μ s y * ∫ x, r x ∂μ := by
  let a := ∫ x, r x ∂μ
  let w := fun x => gaussianWeight s (y - x)
  have hw : Integrable w μ := integrable_gaussianWeight_sub μ s y
  have hm := (continuous_weight_sub s y).aestronglyMeasurable (μ := μ)
  have hb : ∀ᵐ x ∂μ, ‖w x‖ ≤ 1 := Filter.Eventually.of_forall fun x => norm_weight_le _ _
  have ha : 0 ≤ a := integral_nonneg hn
  have h := integral_mono (hr.bdd_mul hm hb)
    ((hw.mul_const a).add ((hr.sub (integrable_const a)).const_mul (k a))) (fun x => by
      change w x * r x ≤ w x * a + k a * (r x - a)
      have heq : w x = k (r x) := he x
      rw [heq]
      rcases le_total (r x) a with h | h
      · nlinarith [hk (hn x) ha h]
      · nlinarith [hk ha (hn x) h])
  simp only [Pi.add_apply] at h
  erw [integral_add (hw.mul_const a) ((hr.sub (integrable_const a)).const_mul (k a)),
    integral_mul_const, integral_const_mul, integral_sub hr (integrable_const a),
    integral_const, probReal_univ, one_smul, show (∫ x, r x ∂μ) = a from rfl,
    sub_self, mul_zero, add_zero] at h
  exact h

/-- Likelihood weighting reduces the mean distance from the observation.
Compare every distance with the unweighted mean, using that the likelihood
is decreasing in the distance. -/
theorem norm_gaussianWeightedMean_sub_le (s : ℝ) (hi : Integrable (fun x => x) μ) (y : E) :
    ‖gaussianWeightedMean μ s y - y‖ ≤ ∫ x, ‖x - y‖ ∂μ := by
  let r := fun x : E => ‖x - y‖
  let w := fun x => gaussianWeight s (y - x)
  have hr : Integrable r μ := (hi.sub (integrable_const y)).norm
  have hp := gaussianEvidence_pos μ s y
  rw [gaussianWeightedMean_sub s hi, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le,
    inv_mul_le_iff₀ hp]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hnorm (x) : ‖w x • (x - y)‖ = w x * r x := by
    rw [norm_smul, Real.norm_of_nonneg (gaussianWeight_pos _ _).le]
  change (∫ x, ‖w x • (x - y)‖ ∂μ) ≤ _
  simp only [hnorm]
  let k := fun t : ℝ => Real.exp (-Real.pi * t ^ 2 / s ^ 2)
  have hk : AntitoneOn k (Set.Ici 0) := by
    intro u hu v _ huv
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hu huv 2) (neg_nonpos.mpr Real.pi_pos.le))
      (sq_nonneg _))
  exact radial_moment_le s y r hr (fun _ => norm_nonneg _) k hk
    (fun x => by simp only [r, k, gaussianWeight, norm_sub_rev y x])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Gaussian weighting decreases the second moment of distance from the
observation, even when the input distribution has unbounded support. -/
theorem integral_gaussianWeight_mul_norm_sub_sq_le (s : ℝ) (hi : MemLp id 2 μ) (y : E) :
    (∫ x, gaussianWeight s (y - x) * ‖y - x‖ ^ 2 ∂μ) ≤
      gaussianEvidence μ s y * ∫ x, ‖y - x‖ ^ 2 ∂μ := by
  refine radial_moment_le s y _ ((memLp_const y).sub hi).norm.integrable_sq
    (fun _ => sq_nonneg _) (fun t => Real.exp (-Real.pi * t / s ^ 2)) ?_ (fun _ => rfl)
  intro u _ v _ huv
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left huv (neg_nonpos.mpr Real.pi_pos.le)) (sq_nonneg _))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Tilting by a Gaussian decreases the fourth moment about its center. -/
theorem integral_gaussianWeight_mul_norm_sub_pow_four_le (s : ℝ) (hi : MemLp id 4 μ) (y : E) :
    (∫ x, gaussianWeight s (y - x) * ‖y - x‖ ^ 4 ∂μ) ≤
      gaussianEvidence μ s y * ∫ x, ‖y - x‖ ^ 4 ∂μ := by
  have h : MemLp (fun x => y - x) (↑(4 : ℕ)) μ := by
    norm_num
    exact (memLp_const y).sub hi
  refine radial_moment_le s y _ h.integrable_norm_pow' (fun _ => by positivity)
    (fun t => Real.exp (-Real.pi * Real.sqrt t / s ^ 2)) ?_ ?_
  · intro u _ v _ huv
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt huv) (neg_nonpos.mpr Real.pi_pos.le))
      (sq_nonneg _))
  intro x
  rw [show ‖y - x‖ ^ 4 = (‖y - x‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  rfl

/-- A linear growth bound for the score, strengthening the coefficients
in (3.28) of [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 60. -/
theorem norm_gradient_log_gaussianEvidence_le (hs : 0 < s)
    (hi : Integrable (fun x => x) μ) (y : E) :
    ‖gradient (fun z => Real.log (gaussianEvidence μ s z)) y‖ ≤
      (2 * Real.pi / s ^ 2) * ((∫ x, ‖x‖ ∂μ) + ‖y‖) := by
  rw [(hasGradientAt_log_gaussianEvidence hs hi y).gradient, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / s ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_gaussianWeightedMean_sub_le s hi y).trans ?_
  have h := integral_mono (hi.sub (integrable_const y)).norm (hi.norm.add (integrable_const ‖y‖))
    (fun x => norm_sub_le x y)
  simpa only [Pi.add_apply, Pi.sub_apply, integral_add hi.norm (integrable_const ‖y‖),
    integral_const, probReal_univ, one_smul] using h

end ProbabilityTheory
