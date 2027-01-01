/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.GaussianShift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Differentiating Gaussian information along a fixed noise sample

Move the observation together with the width of the noise. Differentiating
the log likelihood normalizer then gives a posterior average of an inner
product. This is a step toward [PolyanskiyWu2025], CUP prepublication
2024-08-16, Theorem 3.14 (3.22), p. 59.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s t : ℝ}

private lemma weight_path (hs : 0 < s) (x u v : E) :
    HasDerivAt (fun t : ℝ => gaussianWeight t (x + t • v - u))
      (2 * Real.pi / s ^ 3 * (gaussianWeight s (x + s • v - u) *
        ⟪x + s • v - u, x - u⟫)) s := by
  have h : HasDerivAt (fun t : ℝ => x + t • v - u) v s := by
    simpa using ((((hasDerivAt_id' s).smul_const v).const_add x).sub_const u)
  convert ((h.norm_sq.const_mul (-Real.pi)).div ((hasDerivAt_id' s).pow 2)
    (by simpa using pow_ne_zero 2 hs.ne')).exp using 1 <;> try rfl
  rw [show x - u = x + s • v - u - s • v by abel,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [gaussianWeight, Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, mul_one]
  field_simp
  ring

private lemma inner_path_le (x u v : E) :
    ‖⟪x + v - u, x - u⟫‖ ≤ 2 * ‖x - u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [show x + v - u = x - u + v by abel]
  refine (norm_inner_le_norm _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right (norm_add_le (x - u) v) (norm_nonneg (x - u)),
    sq_nonneg (‖x - u‖ - ‖v‖), sq_nonneg ‖x - u‖, sq_nonneg ‖v‖]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]

private lemma evidence_path (hi : MemLp id 2 μ) (hs : 0 < s) (x v : E) :
    HasDerivAt (fun t : ℝ => gaussianEvidence μ t (x + t • v))
      (∫ u, 2 * Real.pi / s ^ 3 * (gaussianWeight s (x + s • v - u) *
        ⟪x + s • v - u, x - u⟫) ∂μ) s := by
  let B := fun u => 2 * Real.pi / (s / 2) ^ 3 * (2 * ‖x - u‖ ^ 2 + (2 * s) ^ 2 * ‖v‖ ^ 2)
  have hB : Integrable B μ :=
    (((((memLp_const x).sub hi).norm.integrable_sq).const_mul 2).add
      (integrable_const _)).const_mul _
  have hn : Set.Ioo (s / 2) (2 * s) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t u => gaussianWeight t (x + t • v - u))
    (F' := fun t u => 2 * Real.pi / t ^ 3 * (gaussianWeight t (x + t • v - u) *
      ⟪x + t • v - u, x - u⟫)) hn
    (Filter.Eventually.of_forall fun t =>
      (integrable_gaussianWeight_sub μ t _).aestronglyMeasurable)
    (integrable_gaussianWeight_sub μ s _) ?_ ?_ hB ?_).2
  · unfold gaussianWeight
    fun_prop
  · filter_upwards with u t ht
    have ht0 : 0 < t := lt_trans (by positivity) ht.1
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / t ^ 3),
      Real.norm_of_nonneg (gaussianWeight_pos _ _).le]
    have h := inner_path_le x u (t • v)
    rw [norm_smul, Real.norm_of_nonneg ht0.le, mul_pow] at h
    unfold B
    refine mul_le_mul ?_ ((mul_le_of_le_one_left (norm_nonneg _)
      (Cslib.ForMathlib.ProbabilityTheory.gaussianWeight_le_one _ _)).trans (h.trans ?_))
      (by exact mul_nonneg (gaussianWeight_pos _ _).le (norm_nonneg _)) (by positivity)
    · gcongr
      exact ht.1.le
    · gcongr
      exact ht.2.le
  exact Filter.Eventually.of_forall fun u t ht =>
    weight_path (lt_trans (by positivity) ht.1) x u v

/-- Derivative when the observation moves along a fixed noise direction. -/
theorem hasDerivAt_log_gaussianEvidence_path (hi : MemLp id 2 μ) (hs : 0 < s) (x v : E) :
    HasDerivAt (fun t : ℝ => Real.log (gaussianEvidence μ t (x + t • v)))
      (2 * Real.pi / s ^ 3 *
        ∫ u, ⟪x + s • v - u, x - u⟫ ∂gaussianPosterior μ s (x + s • v)) s := by
  have hp := (gaussianEvidence_pos μ s (x + s • v)).ne'
  convert (evidence_path hi hs x v).log hp using 1
  rw [integral_gaussianPosterior, integral_const_mul]
  simp only [smul_eq_mul]
  ring

private lemma posterior_inner_le (hi : MemLp id 2 μ) (s : ℝ) (x y : E) :
    ‖∫ u, ⟪y - u, x - u⟫ ∂gaussianPosterior μ s y‖ ≤
      2 * (2 * ‖y‖ ^ 2 + 2 * ∫ u, ‖u‖ ^ 2 ∂μ) + ‖x - y‖ ^ 2 := by
  have hp := gaussianEvidence_pos μ s y
  have hq : (∫ u, ‖y - u‖ ^ 2 ∂gaussianPosterior μ s y) ≤
      2 * ‖y‖ ^ 2 + 2 * ∫ u, ‖u‖ ^ 2 ∂μ := by
    rw [integral_gaussianPosterior, smul_eq_mul, inv_mul_le_iff₀ hp]
    exact (integral_gaussianWeight_mul_norm_sub_sq_le s hi y).trans
      (mul_le_mul_of_nonneg_left (integral_sq_dist_le hi y) hp.le)
  have hi' : Integrable (fun u => ‖y - u‖ ^ 2) (gaussianPosterior μ s y) :=
    ((memLp_const y).sub (memLp_gaussianPosterior μ hi s y)).norm.integrable_sq
  refine (norm_integral_le_of_norm_le
    ((hi'.const_mul 2).add (integrable_const (‖x - y‖ ^ 2))) ?_).trans ?_
  · filter_upwards with u
    rw [real_inner_comm]
    have he := inner_path_le y u (x - y)
    rw [show y + (x - y) = x by abel] at he
    exact he
  erw [integral_add (hi'.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  gcongr

private lemma path_bound (hi : MemLp id 2 μ) (hs : 0 < s)
    (ht : t ∈ Set.Ioo (s / 2) (2 * s)) (x z : E) :
    let W := Real.sqrt (2 * Real.pi)
    let y := x + (t / W) • z
    let b := (2 * s / W) ^ 2 * ‖z‖ ^ 2
    ‖-(2 * Real.pi / t ^ 3 * ∫ u, ⟪y - u, x - u⟫ ∂gaussianPosterior μ t y)‖ ≤
      2 * Real.pi / (s / 2) ^ 3 *
        (2 * (2 * (2 * ‖x‖ ^ 2 + 2 * b) + 2 * ∫ u, ‖u‖ ^ 2 ∂μ) + b) := by
  intro W y b
  have hw : 0 < W := by unfold W; positivity
  have ht0 : 0 < t := lt_trans (by positivity) ht.1
  have hv : ‖(t / W) • z‖ ^ 2 ≤ b := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ t / W), mul_pow]
    unfold b
    gcongr
    exact ht.2.le
  have hy : ‖y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * b := by
    unfold y
    nlinarith [norm_add_le x ((t / W) • z), norm_nonneg (x + (t / W) • z),
      sq_nonneg (‖x‖ - ‖(t / W) • z‖)]
  have hd : ‖x - y‖ ^ 2 ≤ b := by simpa [y] using hv
  rw [norm_neg, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / t ^ 3)]
  refine mul_le_mul ?_ ((posterior_inner_le hi t x y).trans ?_) (norm_nonneg _) (by positivity)
  · gcongr
    exact ht.1.le
  gcongr

/-- Differentiating the information in nats with respect to the Gaussian
width. The path derivative is integrable under the original independent law. -/
theorem hasDerivAt_measureMutualInfo_gaussianShift_path (hi : MemLp id 2 μ) (hs : 0 < s) :
    let W := Real.sqrt (2 * Real.pi)
    let D := fun p : E × E =>
      let y := p.1 + (s / W) • p.2
      ∫ u, ⟪y - u, p.1 - u⟫ ∂gaussianPosterior μ s y
    Integrable D (μ.prod (stdGaussian E)) ∧
      HasDerivAt (fun t => (measureMutualInfo (μ ⊗ₘ gaussianShift (t / W))).toReal)
        (-(2 * Real.pi / s ^ 3) * ∫ p, D p ∂μ.prod (stdGaussian E)) s := by
  intro W D
  let Q := μ.prod (stdGaussian E)
  let Y := fun (t : ℝ) (p : E × E) => p.1 + (t / W) • p.2
  let F := fun t (p : E × E) => -‖p.2‖ ^ 2 / 2 - Real.log (gaussianEvidence μ t (Y t p))
  let G := fun t (p : E × E) => -(2 * Real.pi / t ^ 3 *
    ∫ u, ⟪Y t p - u, p.1 - u⟫ ∂gaussianPosterior μ t (Y t p))
  have hm : AEStronglyMeasurable (G s) Q := by
    have hf : StronglyMeasurable (fun q : (E × E) × E =>
        ⟪Y s q.1 - q.2, q.1.1 - q.2⟫) := by unfold Y; fun_prop
    have hk := hf.integral_kernel_prod_right'
      (κ := (gaussianPosterior μ s).comap (Y s) (by unfold Y; fun_prop))
    exact (stronglyMeasurable_const.mul hk).neg.aestronglyMeasurable
  have hx : MemLp Prod.fst 2 Q := hi.comp_measurePreserving measurePreserving_fst
  have hz : MemLp Prod.snd 2 Q :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).comp_measurePreserving measurePreserving_snd
  have hb := hz.norm.integrable_sq.const_mul ((2 * s / W) ^ 2)
  have hB := ((((((hx.norm.integrable_sq.const_mul 2).add (hb.const_mul 2)).const_mul 2).add
    (integrable_const (2 * ∫ u, ‖u‖ ^ 2 ∂μ))).const_mul 2).add hb).const_mul
      (2 * Real.pi / (s / 2) ^ 3)
  have hn : Set.Ioo (s / 2) (2 * s) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have hd : ∀ᵐ p ∂Q, ∀ t ∈ Set.Ioo (s / 2) (2 * s), HasDerivAt (F · p) (G t p) t := by
    filter_upwards with p t ht
    have ht0 : 0 < t := lt_trans (by positivity) ht.1
    simpa only [F, G, Y, ← mul_smul, ← div_eq_mul_inv] using
      (hasDerivAt_log_gaussianEvidence_path hi ht0 p.1 (W⁻¹ • p.2)).const_sub (-‖p.2‖ ^ 2 / 2)
  obtain ⟨hg, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hn
    (Filter.Eventually.of_forall fun t =>
      (integrable_gaussianShift_information hi t (t / W)).aestronglyMeasurable)
    (integrable_gaussianShift_information hi s (s / W)) hm
    (Filter.Eventually.of_forall fun p _ ht => path_bound hi hs ht p.1 p.2) hB hd
  constructor
  · have hne : 2 * Real.pi / s ^ 3 ≠ 0 := by positivity
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hne) D).mp
      (integrable_neg_iff.mp hg)
  · unfold G at h
    rw [integral_neg, integral_const_mul, ← neg_mul] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with t ht
    exact (measureMutualInfo_gaussianShift hi ht).2

end Cslib.Probability
