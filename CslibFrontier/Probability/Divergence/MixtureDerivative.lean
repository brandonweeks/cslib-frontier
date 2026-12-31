/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Right derivatives of divergence along a mixture

The forward derivative vanishes at the reference law for finite divergence.
In the reverse direction the derivative measures the missing mass of the
Radon–Nikodym density.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Proposition 2.20, pp. 36–37.
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Filter Real Set
open scoped ENNReal Topology

variable {α : Type*} [MeasurableSpace α] {P Q : Measure α}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The mixture with weight `t` on `P` and weight `1 - t` on `Q` for `0 ≤ t ≤ 1`.
Outside this interval negative weights are truncated to zero. -/
noncomputable def lawMix (P Q : Measure α) (t : ℝ) : Measure α :=
  ENNReal.ofReal t • P + ENNReal.ofReal (1 - t) • Q

private theorem lawMix_prob (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsProbabilityMeasure (lawMix P Q t) where
  measure_univ := by
    simp [lawMix, ← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]

private theorem density_lawMix (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂Q, ((lawMix P Q t).rnDeriv Q x).toReal =
      t * (P.rnDeriv Q x).toReal + (1 - t) := by
  have := Measure.smul_finite P (ENNReal.ofReal_ne_top (r := t))
  have := Measure.smul_finite Q (ENNReal.ofReal_ne_top (r := 1 - t))
  filter_upwards [Measure.rnDeriv_add (ENNReal.ofReal t • P) (ENNReal.ofReal (1 - t) • Q) Q,
    Measure.rnDeriv_smul_left_of_ne_top P Q (ENNReal.ofReal_ne_top (r := t)),
    Measure.rnDeriv_smul_left_of_ne_top Q Q (ENNReal.ofReal_ne_top (r := 1 - t)),
    Measure.rnDeriv_self Q, Measure.rnDeriv_ne_top P Q] with x ha hp hq he hn
  rw [lawMix, ha, Pi.add_apply, hp, hq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, he, mul_one, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

private theorem klFun_mix_le {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : 0 ≤ u) :
    klFun (t * u + (1 - t)) ≤ t * klFun u := by
  simpa only [smul_eq_mul, mul_one, klFun_one, mul_zero, add_zero] using
    convexOn_klFun.2 (show u ∈ Ici 0 from hu) (show (1 : ℝ) ∈ Ici 0 from zero_le_one)
      ht.1 (sub_nonneg.mpr ht.2) (by ring)

/-- Finiteness along the forward segment, so real conversion preserves divergence. -/
theorem klDiv_lawMix_left_ne_top (h : klDiv P Q ≠ ⊤) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    klDiv (lawMix P Q t) Q ≠ ⊤ := by
  have := lawMix_prob P Q ht
  obtain ⟨ha, hi⟩ := klDiv_ne_top_iff.mp h
  have hm : lawMix P Q t ≪ Q :=
    (ha.smul_left _).add_left (Measure.AbsolutelyContinuous.rfl.smul_left _)
  refine klDiv_ne_top hm ((integrable_klFun_rnDeriv_iff hm).mp ?_)
  apply (((integrable_klFun_rnDeriv_iff ha).mpr hi).const_mul t).mono' (by
    apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [density_lawMix P Q ht] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg), hx]
  exact klFun_mix_le ht ENNReal.toReal_nonneg

private theorem deriv_integral_mix {Q : Measure α} {u bound : α → ℝ} (hu : Measurable u)
    {g : ℝ → ℝ} (hg : Measurable g) {c : ℝ} (hd : HasDerivAt g c 1) (hg1 : g 1 = 0)
    (hi : Integrable bound Q)
    (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂Q, |g (t * u x + (1 - t))| ≤ t * bound x)
    {F : ℝ → ℝ} (h0 : F 0 = 0)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t = ∫ x, g (t * u x + (1 - t)) ∂Q) :
    HasDerivWithinAt F (∫ x, (u x - 1) * c ∂Q) (Ici 0) 0 := by
  let G := fun (t : ℝ) x => g (t * u x + (1 - t)) / t
  have ht : Tendsto (fun t => ∫ x, G t x ∂Q) (𝓝[>] 0) (𝓝 (∫ x, (u x - 1) * c ∂Q)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun t => ?_) ?_ hi (Eventually.of_forall fun x => ?_)
    · apply Measurable.aestronglyMeasurable
      exact (hg.comp ((measurable_const.mul hu).add measurable_const)).div_const t
    · filter_upwards [hb, self_mem_nhdsWithin] with t h ht
      filter_upwards [h] with x hx
      have ht' : 0 < t := ht
      unfold G
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht', div_le_iff₀ ht', mul_comm (bound x)]
      exact hx
    · have hd' : HasDerivAt (fun t => t * u x + (1 - t)) (u x - 1) 0 := by
        simpa [sub_eq_add_neg] using! (((hasDerivAt_id' (0 : ℝ)).mul_const (u x)).add
          ((hasDerivAt_id' (0 : ℝ)).const_sub 1))
      have hd'' : HasDerivAt g c (0 * u x + (1 - 0)) := by simpa using hd
      simpa [G, Function.comp_def, hg1, div_eq_inv_mul, mul_comm] using
        (hd''.comp 0 hd').tendsto_slope_zero_right
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ici (0 : ℝ) \ {0} = Ioi 0 by
    ext; simp]
  refine ht.congr' ?_
  filter_upwards [he] with t h
  simp only [G, integral_div, slope_def_field, h0, sub_zero, h]

/-- The right derivative of forward KL vanishes for finite initial divergence.
See `klDiv_lawMix_left_ne_top` for finiteness on the segment. -/
theorem hasDerivWithinAt_klDiv_lawMix_left (h : klDiv P Q ≠ ⊤) :
    HasDerivWithinAt (fun t => (klDiv (lawMix P Q t) Q).toReal) 0 (Ici 0) 0 := by
  obtain ⟨ha, hi⟩ := klDiv_ne_top_iff.mp h
  have hd : HasDerivAt klFun 0 1 := by simpa using hasDerivAt_klFun one_ne_zero
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc (0 : ℝ) 1 :=
    Icc_mem_nhdsGT zero_lt_one
  have hlim := deriv_integral_mix (Q := Q) (u := fun x => (P.rnDeriv Q x).toReal)
    (by fun_prop) measurable_klFun hd klFun_one ((integrable_klFun_rnDeriv_iff ha).mpr hi)
    (F := fun t => (klDiv (lawMix P Q t) Q).toReal)
  simp only [mul_zero, integral_zero] at hlim
  apply hlim
  · filter_upwards [ht] with t ht
    apply Eventually.of_forall
    intro x
    rw [abs_of_nonneg (klFun_nonneg (add_nonneg (mul_nonneg ht.1 ENNReal.toReal_nonneg)
      (sub_nonneg.mpr ht.2)))]
    exact klFun_mix_le ht ENNReal.toReal_nonneg
  · simp [lawMix]
  · filter_upwards [ht] with t ht
    have := lawMix_prob P Q ht
    rw [toReal_klDiv_eq_integral_klFun (klDiv_ne_top_iff.mp (klDiv_lawMix_left_ne_top h ht)).1]
    exact integral_congr_ae ((density_lawMix P Q ht).mono fun x hx => congrArg klFun hx)

private theorem abs_log_mix_le {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (hu : 0 ≤ u) :
    |log (t * u + (1 - t))| ≤ t * (u + 2) := by
  have h := mul_nonneg ht.1 hu
  have ht' := ht.2
  have hp : 0 < 1 - t := by linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hi : (1 - t)⁻¹ ≤ 1 + 2 * t := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht')]
    have hm := log_le_log hp (le_add_of_nonneg_left h)
    linarith [one_sub_inv_le_log_of_pos hp]
  · linarith [log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos h hp), ht.1]

private theorem llr_lawMix (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    Q ≪ lawMix P Q t ∧ ∀ᵐ x ∂Q, llr Q (lawMix P Q t) x =
      -log (t * (P.rnDeriv Q x).toReal + (1 - t)) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have := lawMix_prob P Q ht'
  have ha : Q ≪ lawMix P Q t := by
    rw [lawMix, add_comm]
    exact (Measure.AbsolutelyContinuous.rfl.smul_right
      (ENNReal.ofReal_ne_zero_iff.mpr (by linarith [ht.2]))).add_right _
  refine ⟨ha, ?_⟩
  filter_upwards [neg_llr ha, density_lawMix P Q ht'] with x hx hy
  change -llr Q (lawMix P Q t) x = log (((lawMix P Q t).rnDeriv Q x).toReal) at hx
  rw [hy] at hx
  exact neg_eq_iff_eq_neg.mp hx

/-- Reverse KL is finite throughout a right neighborhood of zero. -/
theorem klDiv_lawMix_right_ne_top (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    klDiv Q (lawMix P Q t) ≠ ⊤ := by
  obtain ⟨ha, he⟩ := llr_lawMix P Q ht
  have := lawMix_prob P Q (t := t) ⟨ht.1, by linarith [ht.2]⟩
  refine klDiv_ne_top ha ?_
  have hi := Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q)
  apply ((hi.add (integrable_const 2)).const_mul t).mono' (by fun_prop)
  filter_upwards [he] with x hx
  rw [hx, Real.norm_eq_abs, abs_neg]
  exact abs_log_mix_le ht ENNReal.toReal_nonneg

/-- The reverse derivative is the mass of the singular component of `P`
relative to `Q`, expressed as one minus the integral of its density. -/
theorem hasDerivWithinAt_klDiv_lawMix_right (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    HasDerivWithinAt (fun t => (klDiv Q (lawMix P Q t)).toReal)
      (1 - ∫ x, (P.rnDeriv Q x).toReal ∂Q) (Ici 0) 0 := by
  have hd : HasDerivAt (fun z => -log z) (-1) 1 := by
    simpa using! (hasDerivAt_log one_ne_zero).neg
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc (0 : ℝ) (1 / 2) :=
    Icc_mem_nhdsGT (by norm_num)
  have hi := Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q)
  have hlim := deriv_integral_mix (Q := Q) (u := fun x => (P.rnDeriv Q x).toReal)
    (by fun_prop) (by fun_prop) hd (by simp) (hi.add (integrable_const 2))
    (F := fun t => (klDiv Q (lawMix P Q t)).toReal)
  simp only [mul_neg_one, neg_sub, integral_sub (integrable_const _) hi,
    integral_const, probReal_univ, one_smul] at hlim
  apply hlim
  · filter_upwards [ht] with t ht
    exact Eventually.of_forall fun x => by
      rw [abs_neg]
      exact abs_log_mix_le ht ENNReal.toReal_nonneg
  · simp [lawMix]
  · filter_upwards [ht] with t ht
    have := lawMix_prob P Q (t := t) ⟨ht.1, by linarith [ht.2]⟩
    obtain ⟨ha, he⟩ := llr_lawMix P Q ht
    rw [toReal_klDiv_of_measure_eq ha (by simp)]
    exact integral_congr_ae he

/-- Equation (2.29). No support assumption or finite divergence is required. -/
theorem hasDerivWithinAt_klDiv_lawMix_right_zero_iff (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    HasDerivWithinAt (fun t => (klDiv Q (lawMix P Q t)).toReal) 0 (Ici 0) 0 ↔ P ≪ Q := by
  have hd := hasDerivWithinAt_klDiv_lawMix_right P Q
  constructor
  · intro h
    have hu := uniqueDiffWithinAt_Ici (0 : ℝ)
    have he := sub_eq_zero.mp ((hd.derivWithin hu).symm.trans (h.derivWithin hu))
    have hi := Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q)
    apply Measure.absolutelyContinuous_iff_withDensity_rnDeriv_eq.mpr
    apply Measure.eq_of_le_of_measure_univ_eq (Measure.withDensity_rnDeriv_le P Q)
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, measure_univ,
      ← ENNReal.ofReal_one, he, ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun x => ENNReal.toReal_nonneg)]
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_ne_top P Q] with x hx
    exact (ENNReal.ofReal_toReal hx).symm
  · intro h
    simpa [Measure.integral_toReal_rnDeriv h] using hd

end Cslib.Probability
