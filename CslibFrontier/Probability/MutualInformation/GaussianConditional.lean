/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.Conditional
public import CslibFrontier.Probability.MutualInformation.GaussianMMSE
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import CslibFrontier.Probability.MutualInformation.GaussianError
import CslibFrontier.Probability.DifferentialEntropy.Smoothing
import CslibFrontier.Probability.MutualInformation.GaussianSum
import CslibFrontier.Probability.Divergence.Mixture
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional I-MMSE

A side observation selects a prior by a Markov kernel. A single second moment
assumption on the marginal input gives an integrable bound for the derivatives
of the information functions of the conditional priors.
-/

open MeasureTheory ProbabilityTheory Real Filter InformationTheory
open scoped Topology ENNReal

namespace Cslib.Probability

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure S} [IsProbabilityMeasure μ] {K : Kernel S E} [IsMarkovKernel K] {t : ℝ}

/-- The conditional joint law of input and Gaussian observation at parameter `t`,
given a side observation with conditional input kernel `K`. -/
public noncomputable def gaussianChannelJoint (K : Kernel S E) (t : ℝ) : Kernel S (E × E) :=
  (K ×ₖ Kernel.const S (stdGaussian E)).map (fun p => (p.1, √t • p.1 + p.2))

public instance : IsMarkovKernel (gaussianChannelJoint K t) := by
  unfold gaussianChannelJoint
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Each fiber uses fresh independent standard Gaussian noise. -/
public theorem gaussianChannelJoint_apply (K : Kernel S E) [IsMarkovKernel K] (t : ℝ) (s : S) :
    gaussianChannelJoint K t s =
      ((K s).prod (stdGaussian E)).map (fun p => (p.1, √t • p.1 + p.2)) := by
  rw [gaussianChannelJoint, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.const_apply]

private theorem info_meas (K : Kernel S E) [IsMarkovKernel K] (t : ℝ) :
    Measurable fun s => measureMutualInfo (gaussianChannelJoint K t s) := by
  let J := gaussianChannelJoint K t
  simpa only [J, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply, measureMutualInfo,
    Measure.fst, Measure.snd] using measurable_klDiv_kernel J (J.fst ×ₖ J.snd)

omit [IsProbabilityMeasure μ] [IsMarkovKernel K] in
private theorem fiber_moments (hi : MemLp id 2 (K ∘ₘ μ)) :
    (∀ᵐ s ∂μ, MemLp id 2 (K s)) ∧ Integrable (fun s => ∫ x, ‖x‖ ^ 2 ∂K s) μ := by
  have hm : Integrable (fun x => ‖x‖ ^ 2) (K ∘ₘ μ) := hi.norm.integrable_sq
  refine ⟨(Measure.ae_integrable_of_integrable_comp hm).mono fun _ h =>
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr h, ?_⟩
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
    Measure.integrable_integral_norm_of_integrable_comp hm


variable [Nontrivial E]

omit [IsProbabilityMeasure μ] in
private theorem cond_info (hi : MemLp id 2 (K ∘ₘ μ)) (ht : 0 < t) :
    Integrable (fun s => gaussianChannelInfo (K s) t) μ ∧
      measureCondMutualInfo μ (gaussianChannelJoint K t) =
        ENNReal.ofReal (∫ s, gaussianChannelInfo (K s) t ∂μ) := by
  obtain ⟨hf, hm⟩ := fiber_moments hi
  have hmeas := (info_meas K t).ennreal_toReal.aestronglyMeasurable (μ := μ)
  simp_rw [gaussianChannelJoint_apply] at hmeas
  have hint : Integrable (fun s => gaussianChannelInfo (K s) t) μ := by
    refine ((hm.const_mul t).div_const 2).mono' hmeas ?_
    filter_upwards [hf] with s hs
    rw [Real.norm_of_nonneg (show 0 ≤ gaussianChannelInfo (K s) t from ENNReal.toReal_nonneg)]
    exact gaussianChannelInfo_le hs ht
  refine ⟨hint, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ =>
    ENNReal.toReal_nonneg), measureCondMutualInfo]
  refine lintegral_congr_ae ?_
  filter_upwards [hf] with s hs
  rw [gaussianChannelJoint_apply, gaussianChannelInfo, measureMutualInfo_smul_add_eq_gaussianShift
    (K s) (sqrt_pos.mpr ht), ENNReal.ofReal_toReal]
  exact (measureMutualInfo_gaussianShift hs
    (show 0 < √(2 * π) / √t by positivity)).1

omit [IsProbabilityMeasure μ] in
/-- Conditional I-MMSE for arbitrary side information. The information derivative
averages the derivatives for the conditional input laws. Only the unconditional
input needs a finite second moment. -/
public theorem hasDerivAt_measureCondMutualInfo_gaussianChannelJoint
    (hi : MemLp id 2 (K ∘ₘ μ)) (ht : 0 < t) :
    HasDerivAt (fun r => (measureCondMutualInfo μ (gaussianChannelJoint K r)).toReal)
      (∫ s, deriv (gaussianChannelInfo (K s)) t ∂μ) t := by
  let F := fun r s => gaussianChannelInfo (K s) r
  let D := fun r s => deriv (gaussianChannelInfo (K s)) r
  have hf (r : ℝ) : AEStronglyMeasurable (F r) μ := by
    have h := (info_meas K r).ennreal_toReal.aestronglyMeasurable (μ := μ)
    simp_rw [gaussianChannelJoint_apply] at h
    exact h
  obtain ⟨hm, hb⟩ := fiber_moments hi
  have hd : ∀ᵐ s ∂μ, ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt (F · s) (D r s) r := by
    filter_upwards [hm] with s hs r hr
    exact (hasDerivAt_measureMutualInfo_sqrt_smul_add hs hr).differentiableAt.hasDerivAt
  have hd' : AEStronglyMeasurable (D t) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
      (f := fun h s => h⁻¹ • (F (t + h) s - F t s))
      (fun h => ((hf (t + h)).sub (hf t)).const_smul h⁻¹) ?_
    exact hd.mono fun _ h => (h t ht).tendsto_slope_zero_right
  have hbound : ∀ᵐ s ∂μ, ∀ r ∈ Set.Ioi (0 : ℝ),
      ‖D r s‖ ≤ (∫ x, ‖x‖ ^ 2 ∂K s) / 2 :=
    hm.mono fun _ hs _ hr => norm_deriv_gaussianChannelInfo_le hs hr
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (show Set.Ioi (0 : ℝ) ∈ 𝓝 t from lt_mem_nhds ht) (Eventually.of_forall hf)
    (cond_info hi ht).1 hd' hbound (hb.div_const 2) hd).2
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with r hr
  rw [(cond_info hi hr).2, ENNReal.toReal_ofReal]
  exact integral_nonneg fun _ => ENNReal.toReal_nonneg

section Side

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {g : X → E}

omit [Nontrivial E] [StandardBorelSpace X] in
private theorem observe (P : Measure X) [IsProbabilityMeasure P] (hg : Measurable g) (t : ℝ) :
    let L := (gaussianShift (1 : ℝ)).comap (fun y : E => √t • y) (by fun_prop)
    P ⊗ₘ L.comap g hg =
      (P.prod (stdGaussian E)).map (fun p => (p.1, √t • g p.1 + p.2)) := by
  intro L
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_compProd hf, lintegral_map hf (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  apply lintegral_congr
  intro x
  simp only [L, Kernel.comap_apply, gaussianShift_apply, one_smul]
  exact lintegral_map (hf.comp measurable_prodMk_left) (by fun_prop)

omit [Nontrivial E] [StandardBorelSpace X] in
private theorem observe_info (P : Measure X) [IsProbabilityMeasure P] (hg : Measurable g) (t : ℝ) :
    measureMutualInfo ((P.prod (stdGaussian E)).map
      (fun p => (√t • g p.1 + p.2, p.1))) =
    measureMutualInfo (((P.map g).prod (stdGaussian E)).map
      (fun p => (p.1, √t • p.1 + p.2))) := by
  rw [← measureMutualInfo_swap, Measure.map_map measurable_swap (by fun_prop)]
  have he := observe P hg t
  dsimp only at he
  erw [← he, measureMutualInfo_compProd_comap P _ hg]
  have : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  exact observe (P.map g) measurable_id t |> congrArg measureMutualInfo

variable {J : Kernel S X} [IsMarkovKernel J]

/-- Joint law of the side observation, the noisy statistic and the complete input.
The noise is an independent draw, also independent of the side observation. -/
public noncomputable def gaussianSideJoint (μ : Measure S) (J : Kernel S X)
    (g : X → E) (t : ℝ) : Measure ((S × E) × X) :=
  (μ ⊗ₘ (J ×ₖ Kernel.const S (stdGaussian E)).map
    (fun p => (√t • g p.1 + p.2, p.1))).map MeasurableEquiv.prodAssoc.symm

omit [Nontrivial E] in
/-- A noisy statistic adds exactly its conditional information to that of
the other observations, even if the latter information is infinite. -/
public theorem measureMutualInfo_gaussianSideJoint (μ : Measure S) [IsProbabilityMeasure μ]
    (J : Kernel S X) [IsMarkovKernel J] (hg : Measurable g) (t : ℝ) :
    measureMutualInfo (gaussianSideJoint μ J g t) =
      measureMutualInfo (μ ⊗ₘ J) + measureCondMutualInfo μ (gaussianChannelJoint (J.map g) t) := by
  let f := fun p : X × E => (√t • g p.1 + p.2, p.1)
  have hf : Measurable f := by unfold f; fun_prop
  let L := (J ×ₖ Kernel.const S (stdGaussian E)).map f
  have : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ hf
  have : IsMarkovKernel (J.map g) := Kernel.IsMarkovKernel.map _ hg
  have he (s : S) : L s = ((J s).prod (stdGaussian E)).map f := by
    unfold L
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.const_apply]
  have hs : L.snd = J := by
    ext s : 1
    rw [Kernel.snd_apply, he, Measure.map_map measurable_snd hf]
    change ((J s).prod (stdGaussian E)).map Prod.fst = J s
    simp
  unfold gaussianSideJoint
  erw [measureMutualInfo_chain μ L, hs]
  congr 1
  unfold measureCondMutualInfo
  refine lintegral_congr fun s => ?_
  rw [he, gaussianChannelJoint_apply, Kernel.map_apply _ hg]
  exact observe_info (J s) hg t

/-- The conditional chain rule for a variable Gaussian gain, as in
[PolyanskiyWu2025, Remark 3.7, (3.35)]. The side observation may have any law.
Its information with the input is finite so that taking real values preserves
the constant term. -/
public theorem hasDerivAt_measureMutualInfo_gaussianSideJoint
    (hg : Measurable g) (hi : MemLp g 2 (J ∘ₘ μ))
    (hfin : measureMutualInfo (μ ⊗ₘ J) ≠ ⊤) (ht : 0 < t) :
    HasDerivAt (fun r => (measureMutualInfo (gaussianSideJoint μ J g r)).toReal)
      (deriv (fun r => (measureCondMutualInfo μ
        (gaussianChannelJoint (J.map g) r)).toReal) t) t := by
  have : IsMarkovKernel (J.map g) := Kernel.IsMarkovKernel.map _ hg
  have hm : MemLp id 2 (J.map g ∘ₘ μ) := by
    rw [← Measure.map_comp _ _ hg]
    exact (memLp_map_measure_iff (by fun_prop) hg.aemeasurable).mpr hi
  have hd := hasDerivAt_measureCondMutualInfo_gaussianChannelJoint hm ht
  rw [hd.deriv]
  apply (hd.const_add (measureMutualInfo (μ ⊗ₘ J)).toReal).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with r hr
  rw [measureMutualInfo_gaussianSideJoint μ J hg, ENNReal.toReal_add hfin]
  rw [(cond_info hm hr).2]
  exact ENNReal.ofReal_ne_top

end Side

omit [Nontrivial E] in
/-- I-MMSE with the unscaled observation, so that the statistic and observation
may be projected or regrouped using the posterior-error identities. -/
public theorem deriv_gaussianChannelInfo_eq_posteriorError {P : Measure E}
    [IsProbabilityMeasure P] (hi : MemLp id 2 P) (ht : 0 < t) :
    deriv (gaussianChannelInfo P) t =
      1 / 2 * posteriorError ((P.prod (stdGaussian E)).map
        (fun p => (√t • p.1 + p.2, p.1))) := by
  let W := √(2 * π)
  let s := W / √t
  have hw : 0 < W := by unfold W; positivity
  have hs : 0 < s := by unfold s; positivity
  have hu : 0 < √t := sqrt_pos.mpr ht
  let e : E ≃ᵐ E := MeasurableEquiv.smul (α := E) (Units.mk0 (√t) hu.ne')
  have hσ : s / W = (√t)⁻¹ := by unfold s; field_simp
  let R := (gaussianShift (s / W) ∘ₘ P) ⊗ₘ gaussianPosterior P s
  have he : R.map (Prod.map e id) =
      (P.prod (stdGaussian E)).map (fun p => (√t • p.1 + p.2, p.1)) := by
    unfold R W
    rw [compProd_gaussianPosterior_eq_map P hs,
      Measure.map_map (e.measurable.prodMap measurable_id) (by fun_prop)]
    congr 1
    funext p
    change (√t • (p.1 + (s / W) • p.2), p.1) = _
    rw [hσ, smul_add, smul_inv_smul₀ hu.ne']
  simp only [← he, posteriorError_map_equiv]
  unfold R gaussianChannelInfo
  rw [posteriorError_compProd, (hasDerivAt_measureMutualInfo_sqrt_smul_add hi ht).deriv, hσ]
  rfl

/-- Averaging the errors for the conditional priors gives exactly the error with
both observations. This identifies the partial derivative in (3.35). -/
public theorem deriv_measureCondMutualInfo_eq_posteriorError
    [MeasurableSpace.CountableOrCountablyGenerated S E]
    (hi : MemLp id 2 (K ∘ₘ μ)) (ht : 0 < t) :
    deriv (fun r => (measureCondMutualInfo μ (gaussianChannelJoint K r)).toReal) t =
      1 / 2 * posteriorError
        ((μ ⊗ₘ (gaussianChannelJoint K t).swapRight).map MeasurableEquiv.prodAssoc.symm) := by
  have he : (gaussianChannelJoint K t).fst = K := by
    ext s : 1
    rw [Kernel.fst_apply, gaussianChannelJoint_apply, Measure.map_map measurable_fst (by fun_prop)]
    change ((K s).prod (stdGaussian E)).map Prod.fst = K s
    simp
  have hm : MemLp id 2 ((gaussianChannelJoint K t).swapRight.snd ∘ₘ μ) := by
    rw [Kernel.snd_swapRight, he]
    exact hi
  rw [(hasDerivAt_measureCondMutualInfo_gaussianChannelJoint hi ht).deriv,
    posteriorError_assoc _ hm, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(fiber_moments hi).1] with s hs
  simp only [deriv_gaussianChannelInfo_eq_posteriorError hs ht, Kernel.swapRight_apply,
    gaussianChannelJoint_apply, Measure.map_map measurable_swap
      (show Measurable (fun p : E × E => (p.1, √t • p.1 + p.2)) by fun_prop)]
  rfl

omit [Nontrivial E] in
/-- Realize a side observation and a Gaussian channel by adding fresh Gaussian noise
to a statistic of the original input. -/
public theorem gaussianSideJoint_eq_map {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] (ρ : Measure (S × X))
    [IsProbabilityMeasure ρ] {g : X → E} (hg : Measurable g) (t : ℝ) :
    gaussianSideJoint ρ.fst ρ.condKernel g t =
      (ρ.prod (stdGaussian E)).map
        (fun ((y, x), z) => ((y, √t • g x + z), x)) := by
  let F := fun p : X × E => (√t • g p.1 + p.2, p.1)
  have hm : Measurable F := by unfold F; fun_prop
  unfold gaussianSideJoint
  rw [Measure.compProd_map hm, Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (by fun_prop), Measure.lintegral_compProd (by fun_prop),
    lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop)]
  conv_rhs =>
    enter [1]
    rw [← ρ.disintegrate ρ.condKernel]
  rw [Measure.lintegral_compProd (by fun_prop)]
  apply lintegral_congr
  intro s
  rw [Kernel.prod_apply, Kernel.const_apply, lintegral_prod _ (by fun_prop)]
  rfl

omit [Nontrivial E] in
/-- Keeping only the input statistic gives the conditional channel law. -/
public theorem gaussianSideJoint_map_statistic {X : Type*} [MeasurableSpace X]
    (μ : Measure S) [IsProbabilityMeasure μ] (J : Kernel S X) [IsMarkovKernel J]
    {g : X → E} (hg : Measurable g) (t : ℝ) :
    (gaussianSideJoint μ J g t).map (Prod.map id g) =
      (μ ⊗ₘ (gaussianChannelJoint (J.map g) t).swapRight).map MeasurableEquiv.prodAssoc.symm := by
  have : IsMarkovKernel (J.map g) := Kernel.IsMarkovKernel.map _ hg
  unfold gaussianSideJoint
  rw [Measure.map_map (measurable_id.prodMap hg) (by fun_prop)]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (by fun_prop), Measure.lintegral_compProd (by fun_prop),
    lintegral_map hf (by fun_prop), Measure.lintegral_compProd (by fun_prop)]
  apply lintegral_congr
  intro s
  have h := Measure.map_prod_map (J s) (stdGaussian E) hg measurable_id
  rw [Measure.map_id] at h
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.const_apply,
    Kernel.swapRight_apply, gaussianChannelJoint_apply, Kernel.map_apply _ hg, h,
    lintegral_map (by fun_prop) (by fun_prop), lintegral_map (by fun_prop) (by fun_prop),
    lintegral_map (by fun_prop) (by fun_prop), lintegral_map (by fun_prop) (by fun_prop)]
  rfl

omit [Nontrivial E] in
private theorem info_concave {P : Measure E} [IsProbabilityMeasure P] (hi : MemLp id 2 P) :
    ConcaveOn ℝ (Set.Ioi 0) (gaussianChannelInfo P) := by
  let b := stdOrthonormalBasis ℝ E
  have hd (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ (gaussianChannelInfo P) r :=
    (hasDerivAt_measureMutualInfo_sqrt_smul_add hi hr).differentiableAt
  refine concaveOn_of_deriv2_nonpos (convex_Ioi _)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt) ?_ ?_ ?_
  all_goals rw [isOpen_Ioi.interior_eq]
  · exact fun r hr => (hd r hr).differentiableWithinAt
  · exact fun r hr => (hasDerivAt_deriv_measureMutualInfo_sqrt_smul_add hi hr b).differentiableAt
      |>.differentiableWithinAt
  intro r hr
  change deriv (deriv (gaussianChannelInfo P)) r ≤ 0
  unfold gaussianChannelInfo
  rw [(hasDerivAt_deriv_measureMutualInfo_sqrt_smul_add hi hr b).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _)

omit [IsProbabilityMeasure μ] in
/-- Conditional information in the Gaussian channel is concave in its signal-to-noise
parameter. This also applies to a scalar channel with the other coordinates held fixed. -/
public theorem concaveOn_measureCondMutualInfo_gaussianChannelJoint
    (hi : MemLp id 2 (K ∘ₘ μ)) :
    ConcaveOn ℝ (Set.Ioi 0) (fun r => (measureCondMutualInfo μ
      (gaussianChannelJoint K r)).toReal) := by
  have h (r : ℝ) (hr : 0 < r) :
      (measureCondMutualInfo μ (gaussianChannelJoint K r)).toReal =
        ∫ s, gaussianChannelInfo (K s) r ∂μ := by
    rw [(cond_info hi hr).2, ENNReal.toReal_ofReal]
    exact integral_nonneg fun _ => ENNReal.toReal_nonneg
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := convex_Ioi (𝕜 := ℝ) (0 : ℝ) hx hy ha hb hab
  dsimp only
  erw [h x hx, h y hy, h _ hxy, ← integral_smul, ← integral_smul,
    ← integral_add ((cond_info hi hx).1.smul a) ((cond_info hi hy).1.smul b)]
  refine integral_mono_ae (((cond_info hi hx).1.smul a).add ((cond_info hi hy).1.smul b))
    (cond_info hi hxy).1 ?_
  filter_upwards [(fiber_moments hi).1] with s hs
  exact (info_concave hs).2 hx hy ha hb hab

/-- Varying the gain of the last channel preserves concavity with the other
observations fixed. If the side observation already has infinite information,
the real-valued function is identically zero by the convention for `toReal`. -/
public theorem gaussianSideJoint_slice {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Kernel S X} [IsMarkovKernel J] {g : X → E} (hg : Measurable g)
    (hi : MemLp g 2 (J ∘ₘ μ)) :
    let F := fun r => (measureMutualInfo (gaussianSideJoint μ J g r)).toReal
    ConcaveOn ℝ (Set.Ioi 0) F ∧ ∀ r, 0 < r → DifferentiableAt ℝ F r := by
  intro F
  by_cases hfin : measureMutualInfo (μ ⊗ₘ J) = ⊤
  · have he : F = fun _ => 0 := by
      funext r
      simp [F, measureMutualInfo_gaussianSideJoint μ J hg, hfin]
    rw [he]
    exact ⟨concaveOn_const _ (convex_Ioi _), fun _ _ => differentiableAt_const _⟩
  have : IsMarkovKernel (J.map g) := Kernel.IsMarkovKernel.map _ hg
  have hm : MemLp id 2 (J.map g ∘ₘ μ) := by
    rw [← Measure.map_comp _ _ hg]
    exact (memLp_map_measure_iff (by fun_prop) hg.aemeasurable).mpr hi
  refine ⟨?_, fun r hr =>
    (hasDerivAt_measureMutualInfo_gaussianSideJoint hg hi hfin hr).differentiableAt⟩
  have hc := (concaveOn_const (measureMutualInfo (μ ⊗ₘ J)).toReal
    (convex_Ioi (𝕜 := ℝ) (0 : ℝ))).add (concaveOn_measureCondMutualInfo_gaussianChannelJoint hm)
  apply hc.congr
  intro r hr
  unfold F
  rw [measureMutualInfo_gaussianSideJoint μ J hg, ENNReal.toReal_add hfin]
  · rfl
  rw [(cond_info hm hr).2]
  exact ENNReal.ofReal_ne_top

end Cslib.Probability
