/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.GaussianError
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.Chebyshev

/-!
# Concavity of exponentiated Gaussian mutual information

The I-MMSE derivatives reduce concavity to a bound on the trace of the posterior
covariance by its Frobenius norm. Taking the perspective exchanges signal strength
and noise variance.
-/

open MeasureTheory ProbabilityTheory Real Filter Module
open scoped RealInnerProductSpace Topology

namespace Cslib.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

private theorem error_sq_le (hi : MemLp id 2 μ) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    (∫ x, ‖x - ∫ u, u ∂μ‖ ^ 2 ∂μ) ^ 2 ≤ (Fintype.card ι : ℝ) *
      ∑ i, ∑ j, covarianceBilin μ (b i) (b j) ^ 2 := by
  let m := ∫ u, u ∂μ
  let C := covarianceBilin μ
  have he : (∫ x, ‖x - m‖ ^ 2 ∂μ) = ∑ i, C (b i) (b i) := by
    have hp (i : ι) : MemLp (fun x => ⟪b i, x - m⟫) 2 μ :=
      (hi.sub (memLp_const m)).const_inner (b i)
    simp_rw [← b.sum_sq_inner_right, sq]
    rw [integral_finsetSum (f := fun i x => ⟪b i, x - m⟫ * ⟪b i, x - m⟫) _
      (fun i _ => (hp i).integrable_mul (hp i))]
    exact Finset.sum_congr rfl fun i _ => (covarianceBilin_apply hi _ _).symm
  rw [he]
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => C (b i) (b i))).trans ?_
  rw [Finset.card_univ]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun j => C (b i) (b j) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)) (by positivity)

private theorem sq_integral_le_integral_bound {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν]
    {f g : α → ℝ} (hg : Integrable g ν) (h : ∀ y, f y ^ 2 ≤ g y) :
    (∫ y, f y ∂ν) ^ 2 ≤ ∫ y, g y ∂ν := by
  by_cases hf : Integrable f ν
  · let m := ∫ y, f y ∂ν
    have he := integral_mono ((hf.const_mul (2 * m)).sub (integrable_const (m ^ 2))) hg
      (show (fun y => 2 * m * f y) - (fun _ => m ^ 2) ≤ g from fun y => by
        simp only [Pi.sub_apply]
        nlinarith [h y, sq_nonneg (f y - m)])
    rw [integral_sub' (hf.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul] at he
    unfold m at he
    linarith
  rw [integral_undef hf, zero_pow (by decide : 2 ≠ 0)]
  exact integral_nonneg fun y => (sq_nonneg _).trans (h y)

private theorem curvature (hi : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) :
    2 * deriv (gaussianChannelInfo μ) t ^ 2 +
      finrank ℝ E * deriv (deriv (gaussianChannelInfo μ)) t ≤ 0 := by
  let b := stdOrthonormalBasis ℝ E
  let W := √(2 * π)
  have hw : 0 < W := by unfold W; positivity
  have hs : 0 < W / √t := by positivity
  have hint := integrable_gaussianPosterior_covariance_sq (hi.integrable (by norm_num)) hs b
  rw [show W / √t / √(2 * π) = (√t)⁻¹ by change W / √t / W = _; field_simp] at hint
  have h := sq_integral_le_integral_bound (hint.const_mul (finrank ℝ E : ℝ))
    (fun y => by simpa using error_sq_le (memLp_gaussianPosterior μ hi (W / √t) y) b)
  rw [integral_const_mul] at h
  unfold gaussianChannelInfo
  rw [(hasDerivAt_measureMutualInfo_sqrt_smul_add hi ht).deriv,
    (hasDerivAt_deriv_measureMutualInfo_sqrt_smul_add hi ht b).deriv]
  unfold W at h
  linarith

private theorem exp_concave (hi : MemLp id 2 μ) [Nontrivial E] :
    ConcaveOn ℝ (Set.Ioi 0) (fun t => exp (2 / (finrank ℝ E : ℝ) * gaussianChannelInfo μ t)) := by
  let d : ℝ := finrank ℝ E
  have hd : 0 < d := Nat.cast_pos.mpr finrank_pos
  let F (t : ℝ) := exp (2 / d * gaussianChannelInfo μ t)
  have h₁ (t : ℝ) (ht : 0 < t) : HasDerivAt F (F t * (2 / d * deriv (gaussianChannelInfo μ) t)) t :=
    ((show DifferentiableAt ℝ (gaussianChannelInfo μ) t from
      (hasDerivAt_measureMutualInfo_sqrt_smul_add hi ht).differentiableAt).hasDerivAt.const_mul
        (2 / d)).exp
  have h₂ (t : ℝ) (ht : 0 < t) : HasDerivAt (deriv F)
      (F t * (2 / d * deriv (gaussianChannelInfo μ) t) * (2 / d * deriv (gaussianChannelInfo μ) t) +
        F t * (2 / d * deriv (deriv (gaussianChannelInfo μ)) t)) t := by
    have hh : DifferentiableAt ℝ (deriv (gaussianChannelInfo μ)) t :=
      (hasDerivAt_deriv_measureMutualInfo_sqrt_smul_add hi ht
        (stdOrthonormalBasis ℝ E)).differentiableAt
    apply ((h₁ t ht).mul (hh.hasDerivAt.const_mul (2 / d))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with u hu
    exact (h₁ u hu).deriv
  change ConcaveOn ℝ (Set.Ioi 0) F
  refine concaveOn_of_deriv2_nonpos (convex_Ioi _)
    (fun t ht => (h₁ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h₁ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (h₂ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  have ht' : 0 < t := interior_subset ht
  change deriv (deriv F) t ≤ 0
  rw [(h₂ t ht').deriv]
  have hk := curvature hi ht'
  have hp : 0 < F t := exp_pos _
  change 2 * deriv (gaussianChannelInfo μ) t ^ 2 +
    d * deriv (deriv (gaussianChannelInfo μ)) t ≤ 0 at hk
  field_simp
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le hk]

private theorem perspective {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ioi 0) f) :
    ConcaveOn ℝ (Set.Ioi 0) (fun x => x * f x⁻¹) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  let z := a * x + b * y
  have hz : 0 < z := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  have h := hf.2 (show x⁻¹ ∈ Set.Ioi (0 : ℝ) from inv_pos.mpr hx)
    (show y⁻¹ ∈ Set.Ioi (0 : ℝ) from inv_pos.mpr hy)
    (show 0 ≤ a * x / z by positivity) (show 0 ≤ b * y / z by positivity)
    (by rw [← add_div]; exact div_self hz.ne')
  simp only [smul_eq_mul] at h ⊢
  rw [show a * x / z * x⁻¹ + b * y / z * y⁻¹ = z⁻¹ by field_simp; linear_combination hab] at h
  change _ ≤ z * f z⁻¹
  rw [← div_le_iff₀' hz]
  convert h using 1
  ring

/-- The mutual-information form of Costa's inequality on positive noise variances.
For a signal of finite second moment, the perspective of the exponential of normalized
Gaussian channel information is concave and its derivative is at least one. -/
public theorem concaveOn_gaussian_information_perspective (hi : MemLp id 2 μ) [Nontrivial E] :
    let F := fun a : ℝ => a * exp (2 / (finrank ℝ E : ℝ) *
      (measureMutualInfo ((μ.prod (stdGaussian E)).map
        (fun p => (p.1, √(a⁻¹) • p.1 + p.2)))).toReal)
    ConcaveOn ℝ (Set.Ioi 0) F ∧ ∀ a : ℝ, 0 < a → 1 ≤ deriv F a := by
  let F (a : ℝ) := a * exp (2 / (finrank ℝ E : ℝ) * gaussianChannelInfo μ a⁻¹)
  have hc : ConcaveOn ℝ (Set.Ioi 0) F := perspective (exp_concave hi)
  refine ⟨hc, ?_⟩
  intro x hx
  have hd : DifferentiableAt ℝ (gaussianChannelInfo μ) x⁻¹ :=
    (hasDerivAt_measureMutualInfo_sqrt_smul_add hi (inv_pos.mpr hx)).differentiableAt
  have hF : DifferentiableAt ℝ F x :=
    differentiableAt_id.mul ((hd.comp x (differentiableAt_id.inv hx.ne')).const_mul _).exp
  have hge (y : ℝ) (hy : 0 < y) : y ≤ F y := by
    apply le_mul_of_one_le_right hy.le
    apply one_le_exp_iff.mpr
    unfold gaussianChannelInfo
    positivity
  change 1 ≤ deriv F x
  by_contra! hlt
  let r := (F x - x + 1) / (1 - deriv F x)
  have hr : 0 < r := div_pos (by linarith [hge x hx]) (by linarith)
  have hu := hc.slope_le_deriv hx (show 0 < x + r by positivity) (by linarith) hF
  rw [slope_def_field, add_sub_cancel_left, div_le_iff₀ hr] at hu
  have he : r * (1 - deriv F x) = F x - x + 1 := div_mul_cancel₀ _ (by linarith)
  nlinarith [hge (x + r) (by positivity)]

end Cslib.Probability
