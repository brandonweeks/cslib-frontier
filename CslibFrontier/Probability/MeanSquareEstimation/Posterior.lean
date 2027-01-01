/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral


/-!
# Posterior mean squared error

For a joint law of observation and signal, average the conditional squared
deviation from the posterior mean. The real integrals below are used with
square-integrable signals. The linear and affine errors in `MeanSquareEstimation`
instead optimize over restricted estimator classes.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {S T E : Type*} [MeasurableSpace S] [MeasurableSpace T] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {P : Measure E} [IsProbabilityMeasure P] {μ : Measure S}

/-- A centered linear observation is integrable and has zero expectation. -/
theorem integral_inner_sub_mean (hi : MemLp id 2 P) (v : E) :
    let m := ∫ x, x ∂P
    Integrable (fun x => ⟪v, x - m⟫) P ∧ (∫ x, ⟪v, x - m⟫ ∂P) = 0 := by
  intro m
  have h : MemLp (fun x => x - m) 2 P := hi.sub (memLp_const m)
  refine ⟨(h.const_inner v).integrable (by norm_num), ?_⟩
  rw [integral_inner (h.integrable (by norm_num)), integral_sub
    (show Integrable (fun x => x) P from hi.integrable (by norm_num)) (integrable_const m),
    integral_const, probReal_univ, one_smul, show (∫ x, x ∂P) = m from rfl,
    sub_self, inner_zero_right]

/-- Squared deviation from the mean, averaged under the signal law. -/
@[expose] noncomputable def meanSquareDeviation (P : Measure E) : ℝ := ∫ x, ‖x - ∫ u, u ∂P‖ ^ 2 ∂P

/-- Pythagorean identity for a scalar multiple of a signal plus a fixed vector. -/
theorem integral_norm_smul_add_sq (hp : MemLp id 2 P) (c : ℝ) (v : E) :
    (∫ x, ‖c • x + v‖ ^ 2 ∂P) =
      c ^ 2 * meanSquareDeviation P + ‖c • (∫ x, x ∂P) + v‖ ^ 2 := by
  let m := ∫ x, x ∂P
  let w := c • m + v
  have he (x : E) : ‖c • x + v‖ ^ 2 =
      ‖w‖ ^ 2 + 2 * (c * ⟪w, x - m⟫) + c ^ 2 * ‖x - m‖ ^ 2 := by
    rw [show c • x + v = w + c • (x - m) by unfold w; rw [smul_sub]; abel,
      norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  obtain ⟨hi, hz⟩ := integral_inner_sub_mean hp w
  rw [funext he]
  have hl := (hi.const_mul c).const_mul 2
  have hr := (hp.sub (memLp_const m)).norm.integrable_sq.const_mul (c ^ 2)
  erw [integral_add ((integrable_const _).add hl) hr, integral_add (integrable_const _) hl,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hz,
    integral_const_mul, mul_zero, mul_zero, add_zero, add_comm]
  rfl

variable [BorelSpace E]

/-- The mean squared error of the posterior mean. The observation is first
and the estimated signal second. -/
@[expose] noncomputable def posteriorError (ρ : Measure (S × E)) [IsFiniteMeasure ρ] : ℝ :=
  ∫ y, meanSquareDeviation (ρ.condKernel y) ∂ρ.fst

/-- The posterior squared deviations are integrable for a square-integrable signal. -/
theorem integrable_meanSquareDeviation {K : Kernel S E} [IsMarkovKernel K]
    (hi : MemLp id 2 (K ∘ₘ μ)) : Integrable (fun y => meanSquareDeviation (K y)) μ := by
  have hm : Integrable (fun x => ‖x‖ ^ 2) (K ∘ₘ μ) := hi.norm.integrable_sq
  have h := Measure.integrable_integral_norm_of_integrable_comp hm
  simp only [Real.norm_of_nonneg (sq_nonneg _)] at h
  refine h.mono' ?_ ?_
  · have he : Measurable (fun y => ∫ x, x ∂K y) :=
      (stronglyMeasurable_id.integral_kernel (κ := K)).measurable
    have hf : StronglyMeasurable (fun p : S × E => ‖p.2 - ∫ x, x ∂K p.1‖ ^ 2) := by
      exact ((measurable_snd.sub (he.comp measurable_fst)).norm.pow_const 2).stronglyMeasurable
    exact (hf.integral_kernel_prod_right' (κ := K)).aestronglyMeasurable
  filter_upwards [Measure.ae_integrable_of_integrable_comp hm] with y hy
  have hi' : MemLp id 2 (K y) := (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hy
  have he := integral_norm_smul_add_sq hi' 1 0
  simp only [one_smul, add_zero, one_pow, one_mul] at he
  rw [Real.norm_of_nonneg (show 0 ≤ meanSquareDeviation (K y) from
    integral_nonneg fun _ => sq_nonneg _), he]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable [IsProbabilityMeasure μ]

/-- An explicit posterior computes the squared error without choosing a new version. -/
theorem posteriorError_compProd (μ : Measure S) [IsProbabilityMeasure μ]
    (K : Kernel S E) [IsMarkovKernel K] :
    posteriorError (μ ⊗ₘ K) = ∫ y, meanSquareDeviation (K y) ∂μ := by
  rw [posteriorError, Measure.fst_compProd]
  exact integral_congr_ae ((condKernel_compProd μ K).mono fun _ he =>
    congrArg meanSquareDeviation he)

/-- Giving a second observation averages the squared errors conditional on the first.
The kernel describes the second observation paired with the signal. -/
theorem posteriorError_assoc [MeasurableSpace.CountableOrCountablyGenerated S T]
    (K : Kernel S (T × E)) [IsMarkovKernel K] (hi : MemLp id 2 (K.snd ∘ₘ μ)) :
    posteriorError ((μ ⊗ₘ K).map MeasurableEquiv.prodAssoc.symm) =
      ∫ s, posteriorError (K s) ∂μ := by
  let L := K.condKernel
  have he : K.fst ⊗ₖ L = K := K.disintegrate L
  have h1 : (μ ⊗ₘ K).map MeasurableEquiv.prodAssoc.symm = (μ ⊗ₘ K.fst) ⊗ₘ L := by
    rw [← Measure.compProd_assoc, he]
  have h2 : L ∘ₘ (μ ⊗ₘ K.fst) = K.snd ∘ₘ μ := by
    rw [← Measure.snd_compProd, ← h1, Measure.snd, Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.snd_compProd, Kernel.snd_eq, Measure.compProd_map measurable_snd,
      Measure.snd, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hi' : MemLp id 2 (L ∘ₘ (μ ⊗ₘ K.fst)) := h2.symm ▸ hi
  simp only [h1, posteriorError_compProd]
  rw [Measure.integral_compProd (integrable_meanSquareDeviation hi')]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  have ha := Kernel.apply_eq_measure_condKernel_of_compProd_eq he s
  dsimp only
  rw [posteriorError, Measure.fst, ← Kernel.fst_apply]
  exact integral_congr_ae (ha.mono fun _ h => congrArg meanSquareDeviation h)

/-- Reparametrizing the observation by a measurable equivalence preserves the error. -/
theorem posteriorError_map_equiv (ρ : Measure (S × E)) [IsProbabilityMeasure ρ] (e : S ≃ᵐ T) :
    posteriorError (ρ.map (Prod.map e id)) = posteriorError ρ := by
  let K := ρ.condKernel.comap e.symm e.symm.measurable
  have he : ρ.map (Prod.map e id) = ρ.fst.map e ⊗ₘ K := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (e.measurable.prodMap measurable_id), Measure.lintegral_compProd hf]
    conv_lhs =>
      enter [1]
      rw [← ρ.disintegrate ρ.condKernel]
    rw [Measure.lintegral_compProd (by fun_prop),
      lintegral_map (hf.lintegral_kernel_prod_right' (κ := K)) e.measurable]
    simp [K, Kernel.comap_apply]
  have : IsProbabilityMeasure (ρ.fst.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  simp only [he, posteriorError_compProd]
  rw [e.measurableEmbedding.integral_map]
  simp [K, Kernel.comap_apply, posteriorError]

variable {ι : Type*} [Fintype ι]

private theorem deviation_sum (hp : MemLp id 2 P) (b : OrthonormalBasis ι ℝ E) :
    meanSquareDeviation P = ∑ i, meanSquareDeviation (P.map (fun x => ⟪b i, x⟫)) := by
  let m := ∫ x, x ∂P
  have hi (i : ι) : Integrable (fun x => ⟪b i, x - m⟫ ^ 2) P :=
    ((hp.sub (memLp_const m)).const_inner (b i)).integrable_sq
  unfold meanSquareDeviation
  simp_rw [← b.sum_sq_inner_right]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    integral_inner (show Integrable (fun x => x) P from hp.integrable (by norm_num))]
  simp [inner_sub_right, m]

/-- In an orthonormal basis, the posterior mean squared error is the sum of
the scalar errors with the same observation. -/
theorem posteriorError_eq_sum (ρ : Measure (S × E)) [IsProbabilityMeasure ρ]
    (hi : MemLp id 2 ρ.snd) (b : OrthonormalBasis ι ℝ E) :
    posteriorError ρ = ∑ i, posteriorError (ρ.map (Prod.map id (fun x => ⟪b i, x⟫))) := by
  let K := ρ.condKernel
  let g := fun i x => ⟪b i, x⟫
  have hg (i : ι) : Measurable (g i) := by unfold g; fun_prop
  have he : ρ.fst ⊗ₘ K = ρ := ρ.disintegrate K
  have hm : K ∘ₘ ρ.fst = ρ.snd := by rw [← Measure.snd_compProd, he]
  have hj (i : ι) : IsMarkovKernel (K.map (g i)) := Kernel.IsMarkovKernel.map K (hg i)
  have h (i : ι) : Integrable (fun y => meanSquareDeviation (K.map (g i) y)) ρ.fst := by
    apply integrable_meanSquareDeviation
    rw [← Measure.map_comp _ _ (hg i), hm]
    exact (memLp_map_measure_iff (by fun_prop) (hg i).aemeasurable).mpr (hi.const_inner (b i))
  have hp (i : ι) : ρ.map (Prod.map id (g i)) = ρ.fst ⊗ₘ K.map (g i) := by
    rw [Measure.compProd_map (hg i), he]
  change posteriorError ρ = ∑ i, posteriorError (ρ.map (Prod.map id (g i)))
  simp_rw [hp, posteriorError_compProd]
  rw [← integral_finsetSum _ (fun i _ => h i), posteriorError]
  have ha : Integrable (fun x => ‖x‖ ^ 2) (K ∘ₘ ρ.fst) := by
    rw [hm]
    exact hi.norm.integrable_sq
  apply integral_congr_ae
  filter_upwards [Measure.ae_integrable_of_integrable_comp ha] with s hs
  have h' : MemLp id 2 (K s) := (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hs
  simp_rw [fun i => Kernel.map_apply K (hg i)]
  exact deviation_sum h' b

end Cslib.Probability
