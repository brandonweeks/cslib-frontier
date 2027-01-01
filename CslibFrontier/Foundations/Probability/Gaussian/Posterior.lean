/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Score
public import CslibFrontier.Foundations.Probability.Gaussian.Observation
public import Mathlib.Probability.Kernel.Posterior
public import Mathlib.Probability.Moments.CovarianceBilin
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The posterior of an additive Gaussian observation

Normalizing the Gaussian likelihood against the prior gives a conditional
law at every observation. Its mean is the one appearing in the score of
the Gaussian convolution. Width `s` corresponds to standard deviation
`s / √(2π)` in every direction.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Lemma 3.15, p. 60.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Module
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {s : ℝ}

private lemma measurable_weight (s : ℝ) :
    Measurable fun p : E × E => gaussianWeight s (p.1 - p.2) := by
  unfold gaussianWeight
  fun_prop

/-- Measurability of the normalizing factor for the Gaussian posterior. -/
@[fun_prop] theorem measurable_gaussianEvidence (s : ℝ) :
    Measurable (gaussianEvidence μ s) :=
  ((measurable_weight (E := E) s).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- An everywhere-defined version of the conditional law of the input
given the observation, obtained by weighting the prior by the likelihood. -/
@[expose] noncomputable def gaussianPosterior (s : ℝ) : Kernel E E :=
  (Kernel.const E μ).withDensity fun y x =>
    ENNReal.ofReal (gaussianWeight s (y - x) / gaussianEvidence μ s y)

private lemma measurable_posterior_weight (s : ℝ) :
    Measurable (Function.uncurry fun y x : E =>
      ENNReal.ofReal (gaussianWeight s (y - x) / gaussianEvidence μ s y)) :=
  ((measurable_weight s).div ((measurable_gaussianEvidence μ s).comp measurable_fst)).ennreal_ofReal

private lemma posterior_apply (s : ℝ) (y : E) :
    gaussianPosterior μ s y = μ.withDensity fun x =>
      ENNReal.ofReal (gaussianWeight s (y - x) / gaussianEvidence μ s y) := by
  rw [gaussianPosterior, Kernel.withDensity_apply _ (measurable_posterior_weight μ s),
    Kernel.const_apply]

instance (s : ℝ) : IsMarkovKernel (gaussianPosterior μ s) where
  isProbabilityMeasure y := by
    have hp := gaussianEvidence_pos μ s y
    have hi := integrable_gaussianWeight_sub μ s y
    rw [isProbabilityMeasure_iff, posterior_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
        (Filter.Eventually.of_forall fun x => div_nonneg (gaussianWeight_pos _ _).le hp.le),
      integral_div,
      ← show gaussianEvidence μ s y = (∫ x, gaussianWeight s (y - x) ∂μ) from rfl,
      div_self hp.ne', ENNReal.ofReal_one]

/-- Integration under the posterior reduces to one weighted prior integral. -/
theorem integral_gaussianPosterior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℝ) (y : E) (f : E → F) :
    ∫ x, f x ∂gaussianPosterior μ s y =
      (gaussianEvidence μ s y)⁻¹ • ∫ x, gaussianWeight s (y - x) • f x ∂μ := by
  rw [posterior_apply, integral_withDensity_eq_integral_toReal_smul
    (by unfold gaussianWeight; fun_prop) (by simp), ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (gaussianWeight_pos _ _).le
    (gaussianEvidence_pos μ s y).le), div_eq_inv_mul, mul_smul]

private lemma gaussianShift_density (hs : 0 < s) (x : E) :
    gaussianShift (s / Real.sqrt (2 * Real.pi)) x =
      volume.withDensity fun y => ENNReal.ofReal (gaussianWeight s (y - x) / s ^ finrank ℝ E) := by
  rw [← map_add_gaussianWeight_withDensity s x, gaussianWeight_withDensity_eq_map_stdGaussian s hs,
    Measure.map_map (by fun_prop) (by fun_prop), gaussianShift_apply]
  simp [Function.comp_def, add_comm]

/-- The posterior kernel disintegrates the actual joint law of the Gaussian
experiment. The observation density is the normalized evidence. -/
theorem compProd_gaussianPosterior (hs : 0 < s) :
    (volume.withDensity fun y => ENNReal.ofReal (gaussianEvidence μ s y / s ^ finrank ℝ E)) ⊗ₘ
        gaussianPosterior μ s =
      (μ ⊗ₘ gaussianShift (s / Real.sqrt (2 * Real.pi))).map Prod.swap := by
  have hm : Measurable fun y => ENNReal.ofReal (gaussianEvidence μ s y / s ^ finrank ℝ E) :=
    by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_compProd hf, lintegral_withDensity_eq_lintegral_mul _ hm
    hf.lintegral_kernel_prod_right', lintegral_map hf measurable_swap,
    Measure.lintegral_compProd (show Measurable (fun p => f p.swap) from hf.comp measurable_swap)]
  simp only [Pi.mul_apply]
  let F := fun x y : E => ENNReal.ofReal (gaussianWeight s (y - x) / s ^ finrank ℝ E) * f (y, x)
  have hF : Measurable (Function.uncurry F) := by
    unfold F Function.uncurry gaussianWeight
    fun_prop
  trans ∫⁻ y, ∫⁻ x, F x y ∂μ ∂volume
  · apply lintegral_congr
    intro y
    erw [posterior_apply, lintegral_withDensity_eq_lintegral_mul _
      (by unfold gaussianWeight; fun_prop)
      (hf.comp measurable_prodMk_left),
      ← lintegral_const_mul _ (by unfold gaussianWeight; fun_prop)]
    apply lintegral_congr
    intro x
    simp only [Pi.mul_apply, F]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (gaussianEvidence_pos μ s y).le
      (by positivity))]
    congr 2
    have := gaussianEvidence_pos μ s y
    field_simp
  rw [← lintegral_lintegral_swap hF.aemeasurable]
  apply lintegral_congr
  intro x
  erw [gaussianShift_density hs, lintegral_withDensity_eq_lintegral_mul _
    (by unfold gaussianWeight; fun_prop) ((hf.comp measurable_swap).comp measurable_prodMk_left)]
  rfl

/-- The convolution density of the channel output is the averaged likelihood
divided by the integral of the Gaussian weight. -/
theorem gaussianShift_comp (hs : 0 < s) :
    gaussianShift (s / Real.sqrt (2 * Real.pi)) ∘ₘ μ =
      volume.withDensity fun y => ENNReal.ofReal (gaussianEvidence μ s y / s ^ finrank ℝ E) := by
  have h := congrArg Measure.fst (compProd_gaussianPosterior μ hs)
  rw [Measure.fst_compProd, Measure.fst_map_swap, Measure.snd_compProd] at h
  exact h.symm

/-- The normalized likelihood is a version of Mathlib's posterior. -/
theorem gaussianPosterior_ae_eq (hs : 0 < s) :
    let K := gaussianShift (E := E) (s / Real.sqrt (2 * Real.pi))
    gaussianPosterior μ s =ᵐ[K ∘ₘ μ] K†μ := by
  apply ae_eq_posterior_of_compProd_eq
  rw [gaussianShift_comp μ hs]
  exact compProd_gaussianPosterior μ hs

/-- Tweedie's identity (3.27) for the everywhere-defined posterior version.
The constant normalizing the output density drops out of the log derivative. -/
theorem hasGradientAt_log_gaussianShift_density (hs : 0 < s)
    (hi : Integrable (fun x => x) μ) (y : E) :
    HasGradientAt (fun z => Real.log (gaussianEvidence μ s z / s ^ finrank ℝ E))
      ((2 * Real.pi / s ^ 2) • ((∫ x, x ∂gaussianPosterior μ s y) - y)) y := by
  rw [integral_gaussianPosterior]
  simp_rw [Real.log_div (gaussianEvidence_pos μ s _).ne' (pow_ne_zero _ hs.ne')]
  exact (hasGradientAt_log_gaussianEvidence hs hi y).hasFDerivAt.sub_const _

/-- Linear growth of the score of the normalized output density. The
triangle inequality gives (3.28) with both numerical constants reduced to one. -/
theorem norm_gaussianShift_score_le (hs : 0 < s) (hi : Integrable (fun x => x) μ) (y : E) :
    ‖gradient (fun z => Real.log (gaussianEvidence μ s z / s ^ finrank ℝ E)) y‖ ≤
      (2 * Real.pi / s ^ 2) * ((∫ x, ‖x‖ ∂μ) + ‖y‖) := by
  rw [(hasGradientAt_log_gaussianShift_density μ hs hi y).gradient, integral_gaussianPosterior]
  have h := norm_gradient_log_gaussianEvidence_le hs hi y
  rw [(hasGradientAt_log_gaussianEvidence hs hi y).gradient] at h
  exact h

/-- Weighting by the Gaussian likelihood preserves all finite prior moments. -/
theorem memLp_gaussianPosterior {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    {f : E → F} (hf : MemLp f p μ) (s : ℝ) (y : E) :
    MemLp f p (gaussianPosterior μ s y) := by
  refine hf.of_measure_le_smul (c := ENNReal.ofReal (1 / gaussianEvidence μ s y))
    ENNReal.ofReal_ne_top ?_
  rw [posterior_apply, ← withDensity_const]
  refine withDensity_mono (Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right
    (Cslib.ForMathlib.ProbabilityTheory.gaussianWeight_le_one s (y - x))
    (gaussianEvidence_pos μ s y).le

/-- The Gaussian likelihood gives a finite fourth moment even if the
prior has none. -/
theorem memLp_four_gaussianPosterior (hs : 0 < s) (y : E) :
    MemLp id 4 (gaussianPosterior μ s y) := by
  let c := Real.pi / s ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hp := gaussianEvidence_pos μ s y
  have h : MemLp (fun x => y - x) 4 (gaussianPosterior μ s y) := by
    rw [← integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num),
      posterior_apply, integrable_withDensity_iff_integrable_smul₀'
        (by unfold gaussianWeight; fun_prop) (by simp)]
    refine (integrable_const (2 / c ^ 2 / gaussianEvidence μ s y)).mono'
      (by unfold gaussianWeight; fun_prop) ?_
    filter_upwards with x
    have hw := gaussianWeight_pos s (y - x)
    rw [ENNReal.toReal_ofReal (div_nonneg hw.le hp.le), smul_eq_mul,
      show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hp.le
    rw [show gaussianWeight s (y - x) = (Real.exp (c * ‖y - x‖ ^ 2))⁻¹ by
      rw [← Real.exp_neg]; unfold gaussianWeight c; congr 1; ring,
      inv_mul_le_iff₀ (Real.exp_pos _), ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hb := Real.pow_div_factorial_le_exp (c * ‖y - x‖ ^ 2)
      (by positivity : 0 ≤ c * ‖y - x‖ ^ 2) 2
    norm_num [Nat.factorial] at hb
    linarith
  convert (memLp_const y).sub h using 1
  ext x
  simp

private lemma deriv_weight (hs : 0 < s) (hi : MemLp id 2 μ)
    {f : E → ℝ} (hf : MemLp f 2 μ) (y u : E) :
    HasDerivAt (fun t : ℝ => ∫ x, gaussianWeight s (y + t • u - x) * f x ∂μ)
      ((2 * Real.pi / s ^ 2) * gaussianEvidence μ s y *
        ∫ x, f x * ⟪u, x - y⟫ ∂gaussianPosterior μ s y) 0 := by
  have hu : HasDerivAt (fun t : ℝ => y + t • u) u 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add y)
  have h := (hasGradientAt_gaussianWeight_integral hs (hf.integrable (by norm_num)) y).hasFDerivAt
  have hi' : Integrable (fun x => f x • (x - y)) (gaussianPosterior μ s y) :=
    memLp_one_iff_integrable.mp ((memLp_gaussianPosterior μ hf s y).smul
      ((memLp_gaussianPosterior μ hi s y).sub (memLp_const y)))
  convert h.comp_hasDerivAt_of_eq 0 hu (by simp) using 1 <;> try rfl
  have he := integral_inner (𝕜 := ℝ) hi' u
  simp only [real_inner_smul_right] at he
  rw [he, integral_gaussianPosterior]
  simp only [InnerProductSpace.toDual_apply_apply, ← smul_smul, integral_smul]
  rw [real_inner_comm u]
  simp only [real_inner_smul_right]
  have := (gaussianEvidence_pos μ s y).ne'
  field_simp

/-- The response of a posterior expectation to motion of the observation
is the posterior covariance with the direction of motion divided by the
noise variance. -/
theorem hasDerivAt_integral_gaussianPosterior (hs : 0 < s) (hi : MemLp id 2 μ)
    {f : E → ℝ} (hf : MemLp f 2 μ) (y u : E) :
    HasDerivAt (fun t : ℝ => ∫ x, f x ∂gaussianPosterior μ s (y + t • u))
      ((2 * Real.pi / s ^ 2) * covariance f (fun x => ⟪u, x⟫) (gaussianPosterior μ s y)) 0 := by
  have hp := (gaussianEvidence_pos μ s y).ne'
  have hd : HasDerivAt (fun t : ℝ => gaussianEvidence μ s (y + t • u))
      ((2 * Real.pi / s ^ 2) * gaussianEvidence μ s y *
        ∫ x, ⟪u, x - y⟫ ∂gaussianPosterior μ s y) 0 := by
    simpa only [gaussianEvidence, mul_one, one_mul] using
      deriv_weight μ hs hi (memLp_const (1 : ℝ)) y u
  have h := (deriv_weight μ hs hi hf y u).div hd (by simpa using hp)
  have hu : MemLp (fun x => ⟪u, x⟫) 2 (gaussianPosterior μ s y) :=
    (memLp_gaussianPosterior μ hi s y).const_inner u
  erw [← covariance_sub_const_right (hu.integrable (by norm_num)) ⟪u, y⟫,
    covariance_eq_sub (memLp_gaussianPosterior μ hf s y) (hu.sub (memLp_const ⟪u, y⟫))]
  convert h using 1
  · ext t
    simp only [Pi.div_apply, integral_gaussianPosterior, smul_eq_mul, div_eq_inv_mul]
  simp only [Pi.mul_apply, Pi.sub_apply, inner_sub_right, zero_smul, add_zero]
  rw [integral_gaussianPosterior μ s y f]
  simp only [smul_eq_mul]
  field_simp

/-- The Hessian of the log output density, tested in arbitrary directions
`u` and `v`, is the posterior covariance divided by squared noise variance
minus the identity divided by noise variance (3.29). -/
theorem hasDerivAt_gaussianShift_score (hs : 0 < s) (hi : MemLp id 2 μ) (y u v : E) :
    let c := 2 * Real.pi / s ^ 2
    HasDerivAt (fun t : ℝ => ⟪v, gradient
      (fun z => Real.log (gaussianEvidence μ s z / s ^ finrank ℝ E)) (y + t • u)⟫)
      (c ^ 2 * covarianceBilin (gaussianPosterior μ s y) v u - c * ⟪v, u⟫) 0 := by
  intro c
  have hv : MemLp (fun x => ⟪v, x⟫) 2 μ := hi.const_inner v
  have hd := hasDerivAt_integral_gaussianPosterior μ hs hi hv y u
  have hl : HasDerivAt (fun t : ℝ => ⟪v, y + t • u⟫) ⟪v, u⟫ 0 := by
    simp only [inner_add_right, real_inner_smul_right]
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const ⟪v, u⟫).const_add ⟪v, y⟫)
  rw [covarianceBilin_apply_eq_cov (memLp_gaussianPosterior μ hi s y)]
  convert (hd.sub hl).const_mul c using 1
  · ext t
    erw [(hasGradientAt_log_gaussianShift_density μ hs (hi.integrable (by norm_num)) _).gradient,
      real_inner_smul_right, inner_sub_right, ← integral_inner (𝕜 := ℝ)
        ((memLp_gaussianPosterior μ hi s (y + t • u)).integrable (by norm_num))]
    rfl
  unfold c
  ring

end Cslib.Probability
