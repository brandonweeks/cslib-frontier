/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy.BinaryGaussian
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.MutualInformation.Entropy

/-!
# Mutual information for binary antipodal Gaussian signalling

Use the posterior probability of the transmitted symbol to evaluate conditional
entropy. Reflecting the noise in one branch gives the same standard normal
integral for both signs.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, pp. 48–49, Example 3.4.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Real
open Cslib.ForMathlib.ProbabilityTheory (gaussianReal_eq_map_affine)
open scoped ENNReal NNReal

local notation "π₂" => PMF.toMeasure (PMF.uniformOfFintype Bool)
local notation "K" v:max => Kernel.boolKernel (gaussianReal (-1) v) (gaussianReal 1 v)

private noncomputable def loss (v : ℝ≥0) (z : Bool × ℝ) :=
  ENNReal.ofReal (log (1 + exp ((if z.1 then -2 else 2) * z.2 / v)))

private lemma loss_measurable (v : ℝ≥0) : Measurable (loss v) := by
  unfold loss
  apply measurable_from_prod_countable_right
  intro b
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private lemma entropy_loss {v : ℝ≥0} (hv : v ≠ 0) :
    kernelConditionalEntropy (K v ∘ₘ π₂) ((K v)†π₂) * ENNReal.ofReal (log 2) =
      ∫⁻ z, loss v z ∂(π₂ ⊗ₘ K v) := by
  have ht := posterior_binaryGaussian_true (-1) 1 hv
  rw [← Measure.snd_compProd] at ht
  have hp := ae_of_ae_map (μ := π₂ ⊗ₘ K v) measurable_snd.aemeasurable ht
  rw [kernelConditionalEntropy_eq_lintegral, compProd_posterior_eq_map_swap,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    show (@Prod.swap Bool ℝ) = ⇑(MeasurableEquiv.prodComm : Bool × ℝ ≃ᵐ ℝ × Bool) from rfl,
    lintegral_map_equiv]
  refine lintegral_congr_ae ?_
  filter_upwards [hp] with z h
  let q := (((K v)†π₂) z.2).toPMF
  have ht' : (q true).toReal = (1 + exp (-2 * z.2 / v))⁻¹ := by
    unfold q
    rw [Measure.toPMF_apply, h, gaussianPDF_div_add_eq_logistic _ _ hv]
    congr 4
    ring
  have hf : (q false).toReal = (1 + exp (2 * z.2 / v))⁻¹ := by
    rw [eq_sub_of_add_eq' ((Fintype.sum_bool fun b => (q b).toReal).symm.trans
      (PMF.sum_toReal q)), ht', neg_mul, neg_div, exp_neg]
    field_simp
    ring
  change ENNReal.ofReal (PMF.surprisal q z.1) * _ = _
  rw [← ENNReal.ofReal_mul (PMF.surprisal_nonneg _ _), PMF.surprisal, logb, neg_mul,
    div_mul_cancel₀ _ (log_pos one_lt_two).ne']
  unfold loss
  cases z.1 <;> simp [ht', hf]

/-- Mutual information in nats for a fair input taking values ±1 and independent
Gaussian noise of variance `v`. The expectation is over a standard normal. -/
theorem measureMutualInfo_binaryAntipodal {v : ℝ≥0} (hv : v ≠ 0) :
    measureMutualInfo (π₂ ⊗ₘ K v) = ENNReal.ofReal (log 2) -
      ∫⁻ z, ENNReal.ofReal (log (1 + exp (-2 / (v : ℝ) + 2 / √(v : ℝ) * z)))
        ∂gaussianReal 0 1 := by
  let L := fun z => ENNReal.ofReal (log (1 + exp (-2 / (v : ℝ) + 2 / √(v : ℝ) * z)))
  let I := ∫⁻ z, L z ∂gaussianReal 0 1
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hr := Real.sq_sqrt v.coe_nonneg
  have hb (b : Bool) : ∫⁻ y, loss v (b, y) ∂((K v) b) = I := by
    have hm : Measurable fun y => loss v (b, y) :=
      (loss_measurable v).comp (measurable_const.prodMk measurable_id)
    cases b
    · rw [Kernel.boolKernel_false, ← gaussianReal_eq_map_affine, lintegral_map hm (by fun_prop)]
      refine lintegral_congr fun z => ?_
      simp only [loss, L, Bool.false_eq_true, ↓reduceIte]
      congr 4
      field_simp
      nlinarith [congrArg (fun x => x * z) hr]
    · rw [Kernel.boolKernel_true, ← gaussianReal_eq_map_affine, lintegral_map hm (by fun_prop)]
      have hn := gaussianReal_map_neg (μ := 0) (v := 1)
      rw [neg_zero] at hn
      unfold I
      conv_rhs => rw [← hn, lintegral_map (show Measurable L by unfold L; fun_prop) (by fun_prop)]
      refine lintegral_congr fun z => ?_
      simp only [loss, L, ↓reduceIte]
      congr 4
      field_simp
      nlinarith [congrArg (fun x => x * z) hr]
  have he := measureMutualInfo_add_kernelConditionalEntropy (K v ∘ₘ π₂) ((K v)†π₂)
  rw [entropy_loss hv, Measure.lintegral_compProd (loss_measurable v)] at he
  simp_rw [hb] at he
  rw [compProd_posterior_eq_map_swap, measureMutualInfo_swap] at he
  simp only [posterior_comp_self,
    PMF.toMeasure_toPMF, PMF.extendedEntropy_eq_ofReal, PMF.entropy_uniform,
    Fintype.card_bool, Nat.cast_two, logb, div_self (log_pos one_lt_two).ne',
    ENNReal.ofReal_one, one_mul, lintegral_const, measure_univ, mul_one] at he
  exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_add_self).trans he.le)) he)

/-- Rescaling zero-one signalling to antipodal signalling doubles the noise
standard deviation. This preserves equivocation for every prior, including at
zero noise. -/
theorem kernelConditionalEntropy_binaryAntipodal (prior : Measure Bool) [IsProbabilityMeasure prior]
    (v : ℝ≥0) :
    kernelConditionalEntropy (K (4 * v) ∘ₘ prior) ((K (4 * v))†prior) =
      kernelConditionalEntropy (binaryGaussian v ∘ₘ prior) ((binaryGaussian v)†prior) := by
  let F := fun y : ℝ => 2 * y - 1
  let G := fun y : ℝ => (y + 1) / 2
  have hf : Measurable F := by unfold F; fun_prop
  have hg : Measurable G := by unfold G; fun_prop
  have he : Kernel.deterministic F hf ∘ₖ binaryGaussian v = K (4 * v) := by
    rw [binaryGaussian_eq_boolKernel, Kernel.comp_boolKernel, Measure.deterministic_comp_eq_map hf,
      Measure.deterministic_comp_eq_map hf]
    have h (m : ℝ) : (gaussianReal m v).map F = gaussianReal (2 * m - 1) (4 * v) := by
      change (gaussianReal m v).map ((· - 1) ∘ (2 * ·)) = _
      rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        gaussianReal_map_sub_const, show NNReal.mk ((2 : ℝ) ^ 2) (sq_nonneg _) = 4 from
          NNReal.eq (by norm_num)]
    rw [h, h]
    norm_num
  have h₁ := kernelConditionalEntropy_le_posterior_comp prior (binaryGaussian v)
    (Kernel.deterministic F hf)
  have h₂ := kernelConditionalEntropy_le_posterior_comp prior (K (4 * v))
    (Kernel.deterministic G hg)
  simp only [he] at h₁
  have hgf : G ∘ F = id := by ext y; simp [F, G]
  have he₁ : Kernel.deterministic G hg ∘ₖ K (4 * v) = binaryGaussian v := by
    rw [← he, ← Kernel.comp_assoc, Kernel.deterministic_comp_deterministic]
    simp only [hgf]
    exact Kernel.id_comp _
  simp only [he₁] at h₂
  exact le_antisymm h₂ h₁

end Cslib.Probability
