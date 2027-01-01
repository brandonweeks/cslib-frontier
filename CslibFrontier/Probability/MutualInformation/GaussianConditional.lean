/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.Conditional
public import CslibFrontier.Probability.MutualInformation.GaussianMMSE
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
public theorem gaussianChannelJoint_apply (K : Kernel S E) (t : ℝ) (s : S) :
    gaussianChannelJoint K t s =
      ((K s).prod (stdGaussian E)).map (fun p => (p.1, √t • p.1 + p.2)) := by
  rw [gaussianChannelJoint, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.const_apply]

private theorem info_meas (K : Kernel S E) [IsMarkovKernel K] (t : ℝ) :
    Measurable fun s => measureMutualInfo (gaussianChannelJoint K t s) := by
  let J := gaussianChannelJoint K t
  simpa only [J, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply, measureMutualInfo,
    Measure.fst, Measure.snd] using measurable_klDiv_kernel J (J.fst ×ₖ J.snd)

private theorem fiber_moments (hi : MemLp id 2 (K ∘ₘ μ)) :
    (∀ᵐ s ∂μ, MemLp id 2 (K s)) ∧ Integrable (fun s => ∫ x, ‖x‖ ^ 2 ∂K s) μ := by
  have hm : Integrable (fun x => ‖x‖ ^ 2) (K ∘ₘ μ) := hi.norm.integrable_sq
  refine ⟨(Measure.ae_integrable_of_integrable_comp hm).mono fun _ h =>
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr h, ?_⟩
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
    Measure.integrable_integral_norm_of_integrable_comp hm

#check aestronglyMeasurable_of_tendsto_ae
#check Kernel.IsMarkovKernel.map
#check Kernel.IsMarkovKernel.map_of_measurable
#check integral_toReal
#check lintegral_ofReal_eq_integral_toReal
#check ofReal_integral_eq_lintegral_ofReal
