/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.GaussianPath
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Mutual information and mean square error in Gaussian noise

The posterior mean eliminates both cross terms in the information
derivative. Rescaling the output converts the width derivative into a
signal-to-noise ratio derivative.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {s : ℝ}

omit [BorelSpace E] in
private lemma centered_inner (hi : MemLp id 2 μ) (v : E) :
    let m := ∫ x, x ∂μ
    Integrable (fun x => ⟪v, x - m⟫) μ ∧ (∫ x, ⟪v, x - m⟫ ∂μ) = 0 := by
  intro m
  have h : MemLp (fun x => x - m) 2 μ := hi.sub (memLp_const m)
  refine ⟨(h.const_inner v).integrable (by norm_num), ?_⟩
  rw [integral_inner (h.integrable (by norm_num)), integral_sub
    (show Integrable (fun x => x) μ from hi.integrable (by norm_num)) (integrable_const m),
    integral_const, probReal_univ, one_smul, show (∫ x, x ∂μ) = m from rfl,
    sub_self, inner_zero_right]

omit [BorelSpace E] in
private lemma posterior_average (hi : MemLp id 2 μ) (y : E) :
    (∫ x, ∫ u, ⟪y - u, x - u⟫ ∂μ ∂μ) = ∫ u, ‖u - ∫ x, x ∂μ‖ ^ 2 ∂μ := by
  let m := ∫ x, x ∂μ
  have hsq : Integrable (fun u => ‖u - m‖ ^ 2) μ := (hi.sub (memLp_const m)).norm.integrable_sq
  have h (x : E) : (∫ u, ⟪y - u, x - u⟫ ∂μ) =
      ⟪y - m, x - m⟫ + ∫ u, ‖u - m‖ ^ 2 ∂μ := by
    let v := (m - y) + (m - x)
    have he (u : E) : ⟪y - u, x - u⟫ =
        ⟪y - m, x - m⟫ + ⟪v, u - m⟫ + ‖u - m‖ ^ 2 := by
      unfold v
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_sub_left, inner_sub_right]
      rw [real_inner_comm x u, real_inner_comm m u, real_inner_comm x m]
      ring
    rw [funext he]
    obtain ⟨hv, hz⟩ := centered_inner hi v
    erw [integral_add ((integrable_const ⟪y - m, x - m⟫).add hv) hsq,
      integral_add (integrable_const _) hv, hz, add_zero, integral_const, probReal_univ, one_smul]
  simp_rw [h]
  obtain ⟨hv, hz⟩ := centered_inner hi (y - m)
  rw [integral_add hv (integrable_const _), hz, zero_add, integral_const, probReal_univ, one_smul]

private lemma width_deriv (hi : MemLp id 2 μ) (hs : 0 < s) :
    let W := Real.sqrt (2 * Real.pi)
    let R := gaussianPosterior μ s
    HasDerivAt (fun t => (measureMutualInfo (μ ⊗ₘ gaussianShift (t / W))).toReal)
      (-(2 * Real.pi / s ^ 3) *
        ∫ y, ∫ x, ‖x - ∫ u, u ∂R y‖ ^ 2 ∂R y ∂(gaussianShift (s / W) ∘ₘ μ)) s := by
  intro W R
  let g := fun p : E × E => (p.1 + (s / W) • p.2, p.1)
  let F := fun p : E × E => ∫ u, ⟪p.1 - u, p.2 - u⟫ ∂R p.1
  have hg : Measurable g := by unfold g; fun_prop
  have hf : StronglyMeasurable F := by
    have h : StronglyMeasurable (fun q : (E × E) × E =>
        ⟪q.1.1 - q.2, q.1.2 - q.2⟫) := by fun_prop
    exact h.integral_kernel_prod_right' (κ := R.comap Prod.fst measurable_fst)
  have he : (gaussianShift (s / W) ∘ₘ μ) ⊗ₘ R = (μ.prod (stdGaussian E)).map g := by
    unfold W R
    rw [gaussianShift_comp μ hs, compProd_gaussianPosterior μ hs,
      compProd_gaussianShift, Measure.map_map measurable_swap (by fun_prop)]
    rfl
  obtain ⟨hi', hd⟩ := hasDerivAt_measureMutualInfo_gaussianShift_path hi hs
  have hint : Integrable F ((gaussianShift (s / W) ∘ₘ μ) ⊗ₘ R) := by
    rw [he, integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable]
    exact hi'
  have h := Measure.integral_compProd hint
  rw [he, integral_map hg.aemeasurable hf.aestronglyMeasurable] at h
  convert hd using 1
  congr 1
  refine Eq.trans ?_ h.symm
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    (posterior_average (memLp_gaussianPosterior μ hi s y) y).symm)

private lemma rescale_info (μ : Measure E) [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) :
    let W := Real.sqrt (2 * Real.pi)
    measureMutualInfo ((μ.prod (stdGaussian E)).map (fun p => (p.1, a • p.1 + p.2))) =
      measureMutualInfo (μ ⊗ₘ gaussianShift ((W / a) / W)) := by
  intro W
  have hw : 0 < W := by unfold W; positivity
  have h : MeasurableEmbedding (fun x : E => a • x) :=
    (MeasurableEquiv.smul (α := E) (Units.mk0 a ha.ne')).measurableEmbedding
  rw [← measureMutualInfo_map (μ ⊗ₘ gaussianShift ((W / a) / W)) (MeasurableEmbedding.id) h,
    compProd_gaussianShift, Measure.map_map (measurable_id.prodMap h.measurable) (by fun_prop)]
  congr 2
  ext p <;> simp [smul_add, smul_smul, show a * (W / a / W) = 1 by field_simp]

/-- The I-MMSE first derivative, [PolyanskiyWu2025], CUP prepublication
2024-08-16, Theorem 3.14, equation (3.22), p. 59. The product realizes
independent input and standard Gaussian noise. Information is in nats.
For the mean square error we divide the observation by the positive square
root of the signal-to-noise ratio, an invertible rescaling. The inner
integral is the squared error of the conditional mean under the posterior
identified by `compProd_gaussianPosterior`. This does not assert (3.23). -/
theorem hasDerivAt_measureMutualInfo_sqrt_smul_add (hi : MemLp id 2 μ) {γ : ℝ} (hγ : 0 < γ) :
    let s := Real.sqrt (2 * Real.pi) / Real.sqrt γ
    let R := gaussianPosterior μ s
    HasDerivAt (fun t => (measureMutualInfo ((μ.prod (stdGaussian E)).map
      (fun p => (p.1, Real.sqrt t • p.1 + p.2)))).toReal)
      ((1 / 2) * ∫ y, ∫ x, ‖x - ∫ u, u ∂R y‖ ^ 2 ∂R y
        ∂(gaussianShift (Real.sqrt γ)⁻¹ ∘ₘ μ)) γ := by
  intro s R
  let W := Real.sqrt (2 * Real.pi)
  have hw : 0 < W := by unfold W; positivity
  have ha : 0 < Real.sqrt γ := by positivity
  have hs : 0 < s := div_pos hw ha
  have hd := (hasDerivAt_const γ W).div (Real.hasDerivAt_sqrt hγ.ne') ha.ne'
  have h := (width_deriv hi hs).comp γ hd
  have he : s / W = (Real.sqrt γ)⁻¹ := by
    change W / Real.sqrt γ / W = _
    field_simp
  rw [he] at h
  refine HasDerivAt.congr_of_eventuallyEq (f := fun t => (measureMutualInfo
    (μ ⊗ₘ gaussianShift (W / Real.sqrt t / W))).toReal) ?_ ?_
  · convert h using 1 <;> try rfl
    change 1 / 2 * _ = -(2 * Real.pi / s ^ 3) * _ *
      ((0 * Real.sqrt γ - W * (1 / (2 * Real.sqrt γ))) / Real.sqrt γ ^ 2)
    rw [show 2 * Real.pi = W ^ 2 from (Real.sq_sqrt (by positivity)).symm]
    change _ = -(W ^ 2 / (W / Real.sqrt γ) ^ 3) * _ * _
    field_simp
    ring
  · filter_upwards [lt_mem_nhds hγ] with t ht
    exact congrArg ENNReal.toReal (rescale_info μ (Real.sqrt_pos.mpr ht))

end Cslib.Probability
