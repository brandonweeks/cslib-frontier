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
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Probability.MutualInformation.Convexity
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.MutualInformation.Projection

/-!
# Information through a Gaussian channel

Average the divergence from each translated noise law to the output law.
For Gaussian input the quadratic contribution cancels the variance ratio.
The input need not be centered or have positive variance.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 48, Example 3.3,
  p. 68, Remark 4.1, Example 5.1 on p. 98, and pp. 100–101, Theorem 5.11(1–2).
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

private lemma fourth_moment (s : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal 0 s = 3 * (s : ℝ) ^ 2 := by
  have hm : (gaussianReal 0 1).map (√(s : ℝ) * ·) = gaussianReal 0 s := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) (NNReal.eq (Real.sq_sqrt s.coe_nonneg))
  rw [← hm, integral_map (by fun_prop : Measurable (√(s : ℝ) * ·)).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 4) _)]
  simp only [mul_pow, integral_const_mul, integral_pow_four_gaussianReal]
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt s.coe_nonneg, mul_comm]

private lemma moments_mix {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ≥0∞} (hab : a + b = 1) (hμ : MemLp id 4 μ) (hν : MemLp id 4 ν)
    (n : ℕ) (hn : n ≤ 4) :
    (∫ x, x ^ n ∂(a • μ + b • ν)) =
      a.toReal * (∫ x, x ^ n ∂μ) + b.toReal * (∫ x, x ^ n ∂ν) := by
  have hi (P : Measure ℝ) [IsProbabilityMeasure P] (hp : MemLp id 4 P) :
      Integrable (fun x => x ^ n) P := by
    by_cases hz : n = 0
    · simp [hz]
    have h : MemLp id (n : ℝ≥0∞) P := hp.mono_exponent (by exact_mod_cast hn)
    exact (integrable_norm_iff (by fun_prop)).mp (by simpa using h.integrable_norm_pow hz)
  rw [integral_add_measure ((hi μ hμ).smul_measure
      (ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq hab)))
    ((hi ν hν).smul_measure (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hab))),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]

private lemma gaussian_second (s : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal 0 s = (s : ℝ) := by
  simpa using integral_sub_mean_sq_gaussianReal 0 s

private lemma excess_moments (s : ℝ≥0) (hs : s ≠ 0) {k : ℝ}
    (hk : 3 * (s : ℝ) ^ 2 < k) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp id 4 ν ∧ (∫ x, x ∂ν) = 0 ∧
      (∫ x, x ^ 2 ∂ν) = (s : ℝ) ∧ (∫ x, x ^ 4 ∂ν) = k := by
  have hs' : 0 < (s : ℝ) := by positivity
  have hk' : 0 < k := lt_of_le_of_lt (by positivity) hk
  let w : ℝ≥0 := ⟨k / (3 * s), by positivity⟩
  have hw : (s : ℝ) < w := (lt_div_iff₀ (by positivity : 0 < 3 * (s : ℝ))).mpr (by nlinarith)
  let t := (s : ℝ) / w
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr (div_le_one_of_le₀ hw.le (by positivity))
  let a := ENNReal.ofReal t
  let b := ENNReal.ofReal (1 - t)
  have hab : a + b = 1 := by
    unfold a b
    rw [← ENNReal.ofReal_add ht ht']
    simp
  have hm (v : ℝ≥0) : MemLp id 4 (gaussianReal 0 v) := memLp_id_gaussianReal' _ (by norm_num)
  refine ⟨a • gaussianReal 0 w + b • gaussianReal 0 0, ⟨by simp [hab]⟩,
    ((hm w).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hm 0).smul_measure ENNReal.ofReal_ne_top), ?_, ?_, ?_⟩
  · simpa [integral_id_gaussianReal] using moments_mix hab (hm w) (hm 0) 1 (by decide)
  · rw [moments_mix hab (hm w) (hm 0) 2 (by decide), gaussian_second, gaussian_second]
    simp [a, ENNReal.toReal_ofReal ht, t, div_mul_cancel₀ _ (hs'.trans hw).ne']
  · rw [moments_mix hab (hm w) (hm 0) 4 le_rfl, fourth_moment, fourth_moment]
    rw [show a.toReal = t from ENNReal.toReal_ofReal ht]
    simp only [t, show (w : ℝ) = k / (3 * s) from rfl, NNReal.coe_zero]
    field_simp
    ring

/-- Centered real probability laws with specified second and fourth moments.
The fourth-moment integrability requirement rules out the default value of
the Bochner integral on nonintegrable functions. -/
def centeredMomentLaws (s : ℝ≥0) (k : ℝ) : Set (Measure ℝ) :=
  {μ | IsProbabilityMeasure μ ∧ MemLp id 4 μ ∧ (∫ x, x ∂μ) = 0 ∧
    (∫ x, x ^ 2 ∂μ) = (s : ℝ) ∧ (∫ x, x ^ 4 ∂μ) = k}

private lemma mix_member {s : ℝ≥0} (hs : s ≠ 0) {k : ℝ}
    (hk : 3 * (s : ℝ) ^ 2 < k) {a : ℝ≥0∞} (ha : a < 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      a • gaussianReal 0 s + (1 - a) • ν ∈ centeredMomentLaws s k := by
  let b := 1 - a
  have hab : a + b = 1 := add_tsub_cancel_of_le ha.le
  have hat := ne_top_of_le_ne_top ENNReal.one_ne_top ha.le
  have hbt := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hab)
  have hb : 0 < b.toReal := ENNReal.toReal_pos (tsub_pos_of_lt ha).ne' hbt
  have hr : a.toReal + b.toReal = 1 := by rw [← ENNReal.toReal_add hat hbt, hab, ENNReal.toReal_one]
  obtain ⟨ν, hν, hv, hm, h₂, h₄⟩ := excess_moments s hs
    (show 3 * (s : ℝ) ^ 2 < 3 * (s : ℝ) ^ 2 + (k - 3 * (s : ℝ) ^ 2) / b.toReal from
      lt_add_of_pos_right _ (div_pos (sub_pos.mpr hk) hb))
  have hg : MemLp id 4 (gaussianReal 0 s) := memLp_id_gaussianReal' _ (by norm_num)
  refine ⟨ν, hν, ⟨by simp [add_tsub_cancel_of_le ha.le]⟩,
    (hg.smul_measure hat).add_measure (hv.smul_measure hbt), ?_, ?_, ?_⟩
  · simpa [integral_id_gaussianReal, hm] using moments_mix hab hg hv 1 (by decide)
  · rw [moments_mix hab hg hv 2 (by decide), gaussian_second, h₂, ← add_mul, hr, one_mul]
  · rw [moments_mix hab hg hv 4 le_rfl, fourth_moment, h₄, mul_add b.toReal,
      mul_div_cancel₀ _ hb.ne', ← add_assoc, ← add_mul, hr, one_mul, add_sub_cancel]

/-- Example 5.1. A fourth moment above the Gaussian value leaves the capacity
unchanged, but no feasible input attains it. The unique optimal reference is
the Gaussian output. This holds at any positive power and noise variance.

The printed single extra atom would change the mean and variance. Instead
mix the original Gaussian with a small amount of a second centered law
of exactly the same variance, itself a mixture of zero and a wider Gaussian. -/
theorem gaussianNoise_fourth_moment {s v : ℝ≥0} (hs : s ≠ 0) (hv : v ≠ 0)
    {k : ℝ} (hk : 3 * (s : ℝ) ^ 2 < k) :
    let C := ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2)
    (⨆ μ ∈ centeredMomentLaws s k, measureMutualInfo (μ ⊗ₘ gaussianNoise v)) = C ∧
    (∀ μ ∈ centeredMomentLaws s k, measureMutualInfo (μ ⊗ₘ gaussianNoise v) < C) ∧
    ∀ R : Measure ℝ, IsProbabilityMeasure R →
      ((⨆ μ ∈ centeredMomentLaws s k, ∫⁻ x, klDiv (gaussianNoise v x) R ∂μ) = C ↔
        R = gaussianReal 0 (s + v)) := by
  intro C
  let κ := gaussianNoise v
  let G := gaussianReal 0 s
  have hg : measureMutualInfo (G ⊗ₘ κ) = C := measureMutualInfo_gaussianNoise _ _ hv
  have upper (μ : Measure ℝ) (hμ : μ ∈ centeredMomentLaws s k) :
      measureMutualInfo (μ ⊗ₘ κ) < C ∧
      (∫⁻ x, klDiv (κ x) (gaussianReal 0 (s + v)) ∂μ) = C := by
    obtain ⟨hprob, h4, hm, h₂, h₄⟩ := hμ
    have hi : MemLp id 2 μ := h4.mono_exponent (by norm_num)
    have hvar : Var[id; μ] = s := by
      rw [variance_eq_sub hi]
      change (∫ x, x ^ 2 ∂μ) - (∫ x, x ∂μ) ^ 2 = _
      simp [hm, h₂]
    obtain ⟨hle, he⟩ := gaussianNoise_optimal hv hi hvar.le
    refine ⟨lt_of_le_of_ne hle (fun h => ?_), ?_⟩
    · have heq := he.mp h
      rw [hm] at heq
      rw [heq, fourth_moment] at h₄
      exact hk.ne h₄
    rw [lintegral_klDiv_eq_measureMutualInfo_add, gaussian_projection 0 s hv
      ((hi.sub (memLp_const 0)).integrable_sq)]
    simp [h₂, C]
  refine ⟨le_antisymm (iSup₂_le fun μ hμ => (upper μ hμ).1.le) ?_,
    fun μ hμ => (upper μ hμ).1, fun R hR => ⟨fun he => ?_, fun he => ?_⟩⟩
  · refine ENNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
    obtain ⟨ν, hν, hm⟩ := mix_member hs hk ha
    rw [← hg]
    refine le_iSup_of_le _ (le_iSup_of_le hm ?_)
    exact le_self_add.trans (le_measureMutualInfo_smul_add_smul_compProd G ν κ
      (add_tsub_cancel_of_le ha.le))
  · have hb : (∫⁻ x, klDiv (κ x) R ∂G) ≤ C := by
      refine ENNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
      obtain ⟨ν, hν, hm⟩ := mix_member hs hk ha
      rw [← he]
      refine le_iSup_of_le _ (le_iSup_of_le hm ?_)
      rw [lintegral_add_measure, lintegral_smul_measure]
      exact le_self_add
    have h := hb.trans_eq hg.symm
    have heq := (lintegral_klDiv_eq_measureMutualInfo_iff G R κ).mp
      (le_antisymm h ((isLeast_lintegral_klDiv G κ).2 ⟨R, hR, rfl⟩))
    exact (heq.resolve_left (hg.trans_ne ENNReal.ofReal_ne_top)).symm.trans
      (gaussianNoise_comp_gaussianReal _ _ _)
  · subst R
    obtain ⟨ν, _, hm⟩ := mix_member hs hk zero_lt_one
    exact le_antisymm (iSup₂_le fun μ hμ => (upper μ hμ).2.le)
      (le_iSup_of_le _ (le_iSup_of_le hm (upper _ hm).2.ge))

end Cslib.Probability
