/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy.Kernel
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Probability.Divergence.Information
import CslibFrontier.Probability.Divergence.LogRatio

/-!
# Entropy decomposed into information and remaining uncertainty

Marginal log loss equals the sum of posterior entropy and divergence from the
marginal. The identity is additive even when both entropies are infinite.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 44, Theorem 3.4(a–c).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

namespace PMF

private lemma loss_difference (p q : PMF X) (x : X) :
    logRatioPos p.toMeasure q.toMeasure Measure.count x * p x +
      p x * ENNReal.ofReal (surprisal p x) * ENNReal.ofReal (Real.log 2) =
    logRatioPos q.toMeasure p.toMeasure Measure.count x * p x +
      p x * (if q x = 0 then ⊤ else ENNReal.ofReal (surprisal q x)) *
        ENNReal.ofReal (Real.log 2) := by
  rw [logRatioPos_eq, logRatioPos_eq, rnDeriv_toMeasure_count, rnDeriv_toMeasure_count]
  by_cases hp : p x = 0
  · simp [hp]
  have hl := Real.log_pos one_lt_two
  by_cases hq : q x = 0
  · simp [hq, ENNReal.div_zero hp, ENNReal.top_mul hp, ENNReal.mul_top hp,
      ENNReal.top_mul (ENNReal.ofReal_pos.mpr hl).ne']
  have ha := p.apply_ne_top x
  have hb := q.apply_ne_top x
  have h₁ := ENNReal.toReal_pos hp ha
  have h₂ := ENNReal.toReal_pos hq hb
  rw [ite_eq_right hq, ENNReal.log_pos_real (by simp [hp, hb]) (ENNReal.div_ne_top ha hq),
    ENNReal.log_pos_real (by simp [hq, ha]) (ENNReal.div_ne_top hb hp)]
  simp only [EReal.real_coe_toENNReal, ENNReal.toReal_div, Real.log_div h₁.ne' h₂.ne',
    Real.log_div h₂.ne' h₁.ne']
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hl.le,
    ENNReal.toReal_ofReal (surprisal_nonneg _ _), ENNReal.toReal_ofReal']
  simp only [surprisal, Real.logb, mul_assoc, neg_mul, div_mul_cancel₀ _ hl.ne']
  rcases le_total (Real.log (p x).toReal) (Real.log (q x).toReal) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

/-- In nats, cross entropy is entropy plus divergence, even when the model assigns
zero probability to an observed outcome or the entropy is infinite. -/
theorem klDiv_add_extendedEntropy (p q : PMF X) :
    klDiv p.toMeasure q.toMeasure + extendedEntropy p * ENNReal.ofReal (Real.log 2) =
      crossEntropy p q * ENNReal.ofReal (Real.log 2) := by
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_logRatioPos_reverse_le_exp_neg_one (absolutelyContinuous_count p.toMeasure)
      (absolutelyContinuous_count q.toMeasure))
  apply (ENNReal.add_right_inj hn).mp
  rw [← add_assoc, add_comm _ (klDiv _ _),
    ← lintegral_logRatioPos_eq (absolutelyContinuous_count p.toMeasure)
      (absolutelyContinuous_count q.toMeasure),
    extendedEntropy_eq_tsum, crossEntropy, lintegral_countable', lintegral_countable']
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← ENNReal.tsum_mul_right, ← tsum_add]
  exact tsum_congr (loss_difference p q)

end PMF

variable [MeasurableSpace Y]

/-- The discrete entropy of an outcome is the information supplied by an arbitrary
observation plus the remaining uncertainty. Entropies are converted from bits to nats. -/
theorem measureMutualInfo_add_kernelConditionalEntropy (μ : Measure Y)
    [IsProbabilityMeasure μ] (κ : Kernel Y X) [IsMarkovKernel κ] :
    measureMutualInfo (μ ⊗ₘ κ) + kernelConditionalEntropy μ κ * ENNReal.ofReal (Real.log 2) =
      PMF.extendedEntropy (κ ∘ₘ μ).toPMF * ENNReal.ofReal (Real.log 2) := by
  rw [measureMutualInfo, Measure.fst_compProd, Measure.snd_compProd,
    klDiv_compProd_prod_comp_eq_lintegral, kernelConditionalEntropy,
    ← lintegral_crossEntropy_marginal, ← lintegral_mul_const _
      (measurable_extendedEntropy_kernel κ),
    ← lintegral_add_right _ ((measurable_extendedEntropy_kernel κ).mul_const _)]
  have hm := measurable_crossEntropy_kernel κ (κ ∘ₘ μ).toPMF
  rw [← lintegral_mul_const _ hm]
  refine lintegral_congr fun y => ?_
  simpa only [Measure.toPMF_toMeasure] using
    PMF.klDiv_add_extendedEntropy (κ y).toPMF (κ ∘ₘ μ).toPMF

/-- A discrete observation fully reveals itself, also at infinite entropy. -/
theorem measureMutualInfo_diag (μ : Measure X) [IsProbabilityMeasure μ] :
    measureMutualInfo (μ.map Function.diag) =
      PMF.extendedEntropy μ.toPMF * ENNReal.ofReal (Real.log 2) := by
  have h := measureMutualInfo_add_kernelConditionalEntropy μ Kernel.id
  have hz (x : X) : PMF.extendedEntropy (PMF.pure x) = 0 := by
    rw [PMF.extendedEntropy_eq_zero_iff, PMF.support_pure]
    exact Set.subsingleton_singleton
  simpa only [Measure.compProd_id, Measure.id_comp, kernelConditionalEntropy, Kernel.id_apply,
    PMF.toPMF_dirac, hz, lintegral_zero, zero_mul, add_zero] using h

/-- For two discrete coordinates, information plus joint entropy equals the sum of
marginal entropies, in nats. No entropy finiteness is needed. -/
theorem measureMutualInfo_add_joint_entropy [Countable Y] [MeasurableSingletonClass Y]
    (P : Measure (Y × X)) [IsProbabilityMeasure P] :
    measureMutualInfo P + PMF.extendedEntropy P.toPMF * ENNReal.ofReal (Real.log 2) =
      (PMF.extendedEntropy P.fst.toPMF + PMF.extendedEntropy P.snd.toPMF) *
        ENNReal.ofReal (Real.log 2) := by
  have hf : P.toPMF.map Prod.fst = P.fst.toPMF := by
    rw [eq_comm, PMF.toPMF_eq_iff_toMeasure_eq, ← PMF.toMeasure_map _ _ measurable_fst,
      Measure.toPMF_toMeasure]
    rfl
  have : Nonempty X := nonempty_of_isProbabilityMeasure P.snd
  have he : kernelConditionalEntropy P.fst P.condKernel =
      PMF.extendedConditionalEntropy P.toPMF := by
    have ha := kernelConditionalEntropy_eq_extendedConditionalEntropy P.condKernel P.toPMF
    rw [hf, Measure.toPMF_toMeasure] at ha
    apply ha
    rw [ae_iff_of_countable]
    intro y hy
    ext x
    have hm : y ∈ (P.toPMF.map Prod.fst).support := by
      rw [hf, PMF.mem_support_iff, Measure.toPMF_apply]
      exact hy
    rw [Measure.toPMF_apply, Measure.condKernel_apply_of_ne_zero hy,
      PMF.conditionalSnd_apply _ _ hm, hf, Measure.toPMF_apply, Measure.toPMF_apply,
      Set.singleton_prod_singleton, div_eq_mul_inv, mul_comm]
  have h := measureMutualInfo_add_kernelConditionalEntropy P.fst P.condKernel
  have hs : P.condKernel ∘ₘ P.fst = P.snd := by
    rw [← Measure.snd_compProd, Measure.disintegrate]
  simp only [hs, Measure.disintegrate, he] at h
  rw [PMF.extendedEntropy_chain_rule, hf, add_mul, add_mul, ← h]
  ac_rfl

end Cslib.Probability
