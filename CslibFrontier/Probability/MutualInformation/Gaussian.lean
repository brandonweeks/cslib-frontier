/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Coding.GaussianNoise
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.MutualInformation.Projection

/-!
# Information through a Gaussian channel

Average the divergence from each translated noise law to the output law.
For Gaussian input the quadratic contribution cancels the variance ratio.
The input need not be centered or have positive variance.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 48, Example 3.3,
  p. 68, Remark 4.1, and pp. 100–101, Theorem 5.11(1–2).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

private lemma mean_gaussian_kl {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (m : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0)
    (hi : Integrable (fun x => (x - m) ^ 2) μ) :
    (∫⁻ x, klDiv (gaussianNoise v x) (gaussianReal m w) ∂μ) =
      ENNReal.ofReal ((log (w / v) +
        ((v : ℝ) + ∫ x, (x - m) ^ 2 ∂μ) / w - 1) / 2) := by
  simp only [gaussianNoise_apply, klDiv_gaussianReal _ _ hv hw]
  have hj : Integrable (fun x => (v + (x - m) ^ 2) / (w : ℝ)) μ :=
    ((integrable_const (v : ℝ)).add hi).div_const (w : ℝ)
  have hk : Integrable (fun x => log (w / v) + (v + (x - m) ^ 2) / w) μ :=
    (integrable_const (log (w / v))).add hj
  have ha : Integrable (fun x => (log (w / v) + (v + (x - m) ^ 2) / w - 1) / 2)
      μ := (hk.sub (integrable_const 1)).div_const 2
  rw [← ofReal_integral_eq_lintegral_ofReal ha
    (Filter.Eventually.of_forall fun x => gaussianKL_nonneg (x - m) hv hw)]
  rw [integral_div, integral_sub hk (integrable_const _), integral_add (integrable_const _) hj,
    integral_div, integral_add (integrable_const _) hi]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma gaussian_projection {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (m : ℝ) (s : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0)
    (hi : Integrable (fun x => (x - m) ^ 2) μ) :
    measureMutualInfo (μ ⊗ₘ gaussianNoise v) +
        klDiv (gaussianNoise v ∘ₘ μ) (gaussianReal m (s + v)) =
      ENNReal.ofReal ((log (1 + (s : ℝ) / v) +
        ((∫ x, (x - m) ^ 2 ∂μ) - s) / (s + (v : ℝ))) / 2) := by
  have hw : s + v ≠ 0 := by positivity
  rw [← lintegral_klDiv_eq_measureMutualInfo_add, mean_gaussian_kl m hv hw hi, NNReal.coe_add]
  rw [add_div, div_self (by positivity), add_comm _ (1 : ℝ)]
  congr 1
  field_simp
  ring

/-- Information in nats from a Gaussian input through independent additive
Gaussian noise, as half the logarithm of one plus the signal-to-noise ratio. -/
theorem measureMutualInfo_gaussianNoise (m : ℝ) (s : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0) :
    measureMutualInfo (gaussianReal m s ⊗ₘ gaussianNoise v) =
      ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2) := by
  have h := gaussian_projection (μ := gaussianReal m s) m s hv
    (((memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const m)).integrable_sq)
  simpa only [gaussianNoise_comp_gaussianReal, klDiv_self, add_zero,
    integral_sub_mean_sq_gaussianReal, sub_self, zero_div] using h

/-- Theorem 5.11(2). Gaussian input maximizes information at a given variance
budget. The printed equality case needs the centering convention of the proof:
without centering, every translate of the Gaussian is optimal. -/
theorem gaussianNoise_optimal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s v : ℝ≥0} (hv : v ≠ 0) (hi : MemLp id 2 μ) (hs : Var[id; μ] ≤ s) :
    measureMutualInfo (μ ⊗ₘ gaussianNoise v) ≤ ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2) ∧
    (measureMutualInfo (μ ⊗ₘ gaussianNoise v) = ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2) ↔
      μ = gaussianReal (∫ x, x ∂μ) s) := by
  let m := ∫ x, x ∂μ
  have h := gaussian_projection (μ := μ) m s hv ((hi.sub (memLp_const m)).integrable_sq)
  rw [variance_eq_integral measurable_id.aemeasurable] at hs
  have hnon : ((∫ x, (x - m) ^ 2 ∂μ) - s) / (s + (v : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by positivity)
  have hb := h.le.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (add_le_of_nonpos_right hnon) zero_le_two))
  refine ⟨le_self_add.trans hb, ?_, fun hμ => ?_⟩
  · intro he
    rw [he] at hb
    have hk := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
      (hb.trans_eq (add_zero _).symm)
    apply gaussianNoise_comp_injective v
    rw [gaussianNoise_comp_gaussianReal]
    exact klDiv_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hk)
  · rw [hμ, measureMutualInfo_gaussianNoise _ _ hv]

private lemma moment_about {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : MemLp id 2 μ) (m : ℝ) :
    (∫ x, (x - m) ^ 2 ∂μ) = Var[id; μ] + ((∫ x, x ∂μ) - m) ^ 2 := by
  have h := variance_eq_sub (hi.sub (memLp_const m))
  change Var[fun x => id x - m; μ] =
    (∫ x, (x - m) ^ 2 ∂μ) - (∫ x, x - m ∂μ) ^ 2 at h
  rw [variance_sub_const hi.aestronglyMeasurable,
    integral_sub (f := fun x : ℝ => x) (hi.integrable (by norm_num)) (integrable_const m),
    integral_const, probReal_univ, one_smul] at h
  exact (eq_sub_iff_add_eq.mp h).symm

/-- Remark 4.1. Among all Gaussian reference laws, including point masses,
the moment-matched output minimizes the mean divergence. Taking unit noise
variance gives the printed bound. -/
theorem isLeast_gaussianNoise_reference {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) (hi : MemLp id 2 μ) :
    IsLeast {d | ∃ (m : ℝ) (w : ℝ≥0),
      d = ∫⁻ x, klDiv (gaussianNoise v x) (gaussianReal m w) ∂μ}
      (ENNReal.ofReal (log (1 + Var[id; μ] / v) / 2)) := by
  let m := ∫ x, x ∂μ
  let s : ℝ≥0 := ⟨Var[id; μ], variance_nonneg _ _⟩
  let G := gaussianReal m s
  have hg : MemLp id 2 G := memLp_id_gaussianReal' 2 (by norm_num)
  have same (z : ℝ) (w : ℝ≥0) :
      (∫⁻ x, klDiv (gaussianNoise v x) (gaussianReal z w) ∂μ) =
       ∫⁻ x, klDiv (gaussianNoise v x) (gaussianReal z w) ∂G := by
    by_cases hw : w = 0
    · have ht (x : ℝ) : klDiv (gaussianNoise v x) (gaussianReal z w) = ⊤ := by
        have := nullSingletonClass_gaussianReal (μ := x) hv
        rw [gaussianNoise_apply, hw, gaussianReal_zero_var, klDiv_eq_top_iff]
        intro hac
        have h := hac (show Measure.dirac z {z}ᶜ = 0 by simp)
        simp [prob_compl_eq_one_sub (measurableSet_singleton z)] at h
      simp [ht]
    rw [mean_gaussian_kl z hv hw ((hi.sub (memLp_const z)).integrable_sq),
      mean_gaussian_kl z hv hw ((hg.sub (memLp_const z)).integrable_sq),
      moment_about hi, moment_about hg]
    unfold G
    rw [variance_id_gaussianReal, integral_id_gaussianReal]
    rfl
  change IsLeast _ (ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2))
  rw [← measureMutualInfo_gaussianNoise m s hv]
  constructor
  · refine ⟨m, s + v, ?_⟩
    rw [same, lintegral_klDiv_eq_measureMutualInfo_add]
    simp [G, gaussianNoise_comp_gaussianReal]
  rintro _ ⟨z, w, rfl⟩
  rw [same, lintegral_klDiv_eq_measureMutualInfo_add]
  exact le_self_add

end Cslib.Probability
