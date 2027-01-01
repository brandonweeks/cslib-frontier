/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.DifferentialEntropy.Extended
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Probability.Entropy.Infinite
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# A density whose entropy becomes infinite under addition

Put unit density on intervals of lengths given by a discrete law of infinite
entropy. A unit range of translations of each interval stays in a separate block.
Thus the sum of the average output densities over the intervals is finite for
almost every translation. The log inequality then transfers divergence of the
discrete entropy to the entropy of the sum.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 27, warning after Example 2.4.
-/

namespace Cslib.Probability

open MeasureTheory Real Set
open scoped ENNReal

namespace EntropySum

variable (p : PMF ℕ)

private def spike (n : ℕ) : Set ℝ := Ico (2 * n) (2 * n + (p n).toReal)

private lemma width (n : ℕ) : volume (spike p n) = p n := by
  rw [spike, volume_Ico, add_sub_cancel_left, ENNReal.ofReal_toReal (p.apply_ne_top _)]

private lemma narrow (n : ℕ) : (p n).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using p.coe_le_one n)

private def block (b : ℝ) (n : ℕ) := Ico (b + 2 * n) (b + 2 * (↑(n + 1 : ℕ) : ℝ))

private lemma disjoint_blocks (b : ℝ) : Pairwise (Function.onFun Disjoint (block b)) :=
  (show Monotone (fun n : ℕ => b + 2 * (n : ℝ)) from
    fun _ _ h => by dsimp; gcongr).pairwise_disjoint_on_Ico_succ

private lemma disjoint_spikes : Pairwise (Function.onFun Disjoint (spike p)) := by
  have hs (n : ℕ) : spike p n ⊆ block 0 n := by
    intro x hx
    simp only [spike, block, mem_Ico, zero_add, Nat.cast_add, Nat.cast_one] at *
    exact ⟨hx.1, by linarith [hx.2, narrow p n]⟩
  exact fun i j hij => (disjoint_blocks 0 hij).mono (hs i) (hs j)

variable {r : ℝ → ℝ≥0∞}

private lemma avg_le (hr : Measurable r) (b : ℝ) (n : ℕ) :
    (∫⁻ y in Ico b (b + 1), (p n)⁻¹ * ∫⁻ x in spike p n, r (y + x)) ≤
      ∫⁻ z in block b n, r z := by
  have hm : Measurable (fun y => ∫⁻ x in spike p n, r (y + x)) :=
    Measurable.lintegral_prod_right (f := fun y x => r (y + x)) (by fun_prop)
  rw [lintegral_const_mul _ hm, lintegral_lintegral_swap (by fun_prop)]
  have h (x : ℝ) (hx : x ∈ spike p n) :
      (∫⁻ y in Ico b (b + 1), r (y + x)) ≤ ∫⁻ z in block b n, r z := by
    rw [← lintegral_indicator (s := block b n) measurableSet_Ico r,
      ← lintegral_add_right_eq_self ((block b n).indicator r) x]
    rw [← lintegral_indicator measurableSet_Ico]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ Ico b (b + 1)
    · have hz : y + x ∈ block b n := by
        simp only [spike, block, mem_Ico, Nat.cast_add, Nat.cast_one] at hx hy ⊢
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, narrow p n]
      simp [hy, hz]
    · rw [indicator_of_notMem hy]
      exact zero_le
  refine le_trans (mul_le_mul_of_nonneg_left (lintegral_mono_ae
    ((ae_restrict_mem measurableSet_Ico).mono h)) zero_le) ?_
  rw [setLIntegral_const, width, mul_comm _ (p n), ← mul_assoc]
  exact mul_le_of_le_one_left zero_le (by rw [mul_comm]; exact ENNReal.mul_inv_le_one _)

private lemma ae_avg (hr : Measurable r) (hi : (∫⁻ z, r z) ≠ ⊤) :
    ∀ᵐ y : ℝ, (∑' n, (p n)⁻¹ * ∫⁻ x in spike p n, r (y + x)) ≠ ⊤ := by
  let F (n : ℕ) (y : ℝ) := (p n)⁻¹ * ∫⁻ x in spike p n, r (y + x)
  have hm (n : ℕ) : Measurable (F n) := measurable_const.mul
    (Measurable.lintegral_prod_right (f := fun y x => r (y + x)) (by fun_prop))
  have hb (k : ℤ) : ∀ᵐ y ∂volume.restrict (Ico (k : ℝ) (k + 1 : ℝ)),
      (∑' n, F n y) ≠ ⊤ := by
    refine (ae_lt_top (f := fun y => ∑' n, F n y) (Measurable.tsum hm) ?_).mono fun _ h => h.ne
    rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    apply ne_top_of_le_ne_top hi
    refine (tsum_le_tsum (avg_le p hr k)).trans ?_
    rw [← lintegral_iUnion (s := block k) (fun _ => measurableSet_Ico) (disjoint_blocks k)]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  filter_upwards [ae_all_iff.mpr fun k => (ae_restrict_iff' measurableSet_Ico).mp (hb k)]
    with y hy
  exact hy ⌊y⌋ ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private lemma pointwise (n : ℕ) (q : ℝ≥0∞) (hq : 0 < q) (ht : q ≤ 1) :
    ENNReal.ofReal (PMF.surprisal p n) * ENNReal.ofReal (log 2) ≤
      ENNReal.ofReal (-log q.toReal) + (p n)⁻¹ * q := by
  by_cases hn : p n = 0
  · simp [PMF.surprisal, hn]
  have hp := ENNReal.toReal_pos hn (p.apply_ne_top n)
  have hq' := ENNReal.toReal_pos hq.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top ht)
  rw [← ENNReal.ofReal_mul (PMF.surprisal_nonneg _ _), PMF.surprisal, logb, neg_mul,
    div_mul_cancel₀ _ (log_pos one_lt_two).ne']
  have he : -log (p n).toReal ≤ -log q.toReal + (p n).toReal⁻¹ * q.toReal := by
    have h := log_le_sub_one_of_pos (div_pos hq' hp)
    rw [log_div hq'.ne' hp.ne', div_eq_inv_mul] at h
    linarith
  refine (ENNReal.ofReal_le_ofReal he).trans (ENNReal.ofReal_add_le.trans ?_)
  gcongr
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hp,
    ENNReal.ofReal_toReal (p.apply_ne_top _), ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top ht)]

private lemma shift_infinite (hp : PMF.extendedEntropy p = ⊤)
    (hr : Measurable r) {y : ℝ}
    (hi : (∑' n, (p n)⁻¹ * ∫⁻ x in spike p n, r (y + x)) ≠ ⊤)
    (hq : ∀ᵐ x ∂volume.restrict (⋃ n, spike p n), 0 < r (y + x) ∧ r (y + x) ≤ 1) :
    (∫⁻ x in ⋃ n, spike p n, ENNReal.ofReal (-log (r (y + x)).toReal)) = ⊤ := by
  have hb (n : ℕ) :
      p n * ENNReal.ofReal (PMF.surprisal p n) * ENNReal.ofReal (log 2) ≤
        (∫⁻ x in spike p n, ENNReal.ofReal (-log (r (y + x)).toReal)) +
          (p n)⁻¹ * ∫⁻ x in spike p n, r (y + x) := by
    have hm : Measurable (fun x => r (y + x)) := by fun_prop
    have hq' : ∀ᵐ x ∂volume.restrict (spike p n), 0 < r (y + x) ∧ r (y + x) ≤ 1 :=
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono (subset_iUnion _ n) le_rfl)).ae_le hq
    rw [← lintegral_const_mul _ hm,
      ← lintegral_add_right _ (show Measurable (fun x => (p n)⁻¹ * r (y + x)) by fun_prop),
      mul_assoc, mul_comm (p n), ← width p n, ← setLIntegral_const, width]
    exact lintegral_mono_ae (hq'.mono fun x h => pointwise p n _ h.1 h.2)
  have h := tsum_le_tsum hb
  rw [ENNReal.tsum_mul_right, ← PMF.extendedEntropy_eq_tsum, hp,
    ENNReal.top_mul (ENNReal.ofReal_pos.mpr (log_pos one_lt_two)).ne',
    tsum_add] at h
  rw [lintegral_iUnion (s := spike p) (fun _ => measurableSet_Ico) (disjoint_spikes p)]
  exact (ENNReal.add_eq_top.mp (top_unique h)).resolve_right hi

private lemma conv_le (Q P : Measure ℝ) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hP : P ≤ volume) : Q ∗ P ≤ volume := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [← setLIntegral_one, ← lintegral_indicator hs,
    Measure.lintegral_conv (measurable_const.indicator hs)]
  refine le_trans (lintegral_mono fun y =>
    lintegral_mono' hP (le_refl (fun x => s.indicator (fun _ => 1) (y + x)))) ?_
  simp_rw [lintegral_add_left_eq_self (s.indicator (fun _ => 1))]
  simp [lintegral_indicator hs]

private lemma uniform_zero {S : Set ℝ} (hs : MeasurableSet S) (hv : volume S = 1) :
    extendedDiffEntropy (volume.restrict S) volume = some 0 := by
  let P := volume.restrict S
  have ha : P ≪ volume := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have : IsProbabilityMeasure P := ⟨by simp [P, hv]⟩
  have hr : P.rnDeriv volume =ᵐ[volume] S.indicator 1 := by
    unfold P
    conv_lhs => rw [← withDensity_indicator_one hs]
    exact Measure.rnDeriv_withDensity _ (measurable_const.indicator hs)
  have he : (fun x => negMulLog (P.rnDeriv volume x).toReal) =ᵐ[volume] 0 := by
    filter_upwards [hr] with x hx
    by_cases h : x ∈ S <;> simp [hx, h]
  have hi := (integrable_zero ℝ ℝ volume).congr he.symm
  rw [extendedDiffEntropy_eq_diffEntropy ha hi]
  simp [Cslib.ForMathlib.Analysis.diffEntropy, integral_congr_ae he]

private lemma entropy_sum_infinite (hp : PMF.extendedEntropy p = ⊤)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ : Q ≪ volume)
    [IsProbabilityMeasure (volume.restrict (⋃ n, spike p n))] :
    extendedDiffEntropy (Q ∗ volume.restrict (⋃ n, spike p n)) volume = some ⊤ := by
  let P := volume.restrict (⋃ n, spike p n)
  let R := Q ∗ P
  let r := R.rnDeriv volume
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  have hR : R ≤ volume := conv_le Q P Measure.restrict_le_self
  have ha := Measure.absolutelyContinuous_of_le hR
  have hq : ∀ᵐ x ∂R, 0 < r x ∧ r x ≤ 1 :=
    (Measure.rnDeriv_pos ha).and (ha.ae_le (Measure.rnDeriv_le_one_of_le hR))
  have hn : (∫⁻ x, ENNReal.ofReal (log (r x).toReal) ∂R) = 0 := by
    apply (lintegral_eq_zero_iff (by fun_prop)).mpr
    filter_upwards [hq] with x hx
    exact ENNReal.ofReal_eq_zero.mpr (log_nonpos ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hx.2)))
  have hi : (∫⁻ z, r z) ≠ ⊤ := by
    rw [Measure.lintegral_rnDeriv ha, measure_univ]
    exact ENNReal.one_ne_top
  have hg : ∀ᵐ y ∂Q, ∀ᵐ x ∂P, 0 < r (y + x) ∧ r (y + x) ≤ 1 :=
    Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_add.aemeasurable hq)
  have ht : (∫⁻ z, ENNReal.ofReal (-log (r z).toReal) ∂R) = ⊤ := by
    unfold R
    rw [Measure.lintegral_conv (by fun_prop)]
    have he : (fun y => ∫⁻ x, ENNReal.ofReal (-log (r (y + x)).toReal) ∂P) =ᵐ[Q]
        fun _ => ⊤ := by
      filter_upwards [hg, hQ.ae_le (ae_avg p hr hi)] with y hy hy'
      exact shift_infinite p hp hr hy' hy
    rw [lintegral_congr_ae he, lintegral_const, measure_univ, mul_one]
  change extendedDiffEntropy R volume = _
  rw [extendedDiffEntropy_eq_expectation ha]
  simp only [r] at ht hn
  simp [ht, hn]

end EntropySum

open EntropySum in
/-- The warning after [PolyanskiyWu2025, Example 2.4]. A law of entropy zero
whose convolution with any absolutely continuous law has entropy positive infinity.
The second law need not have a well-defined entropy. -/
public theorem exists_extendedDiffEntropy_conv_eq_top :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P ≪ volume ∧
      extendedDiffEntropy P volume = some 0 ∧
      ∀ Q : Measure ℝ, IsProbabilityMeasure Q → Q ≪ volume →
        extendedDiffEntropy (P ∗ Q) volume = some ⊤ := by
  obtain ⟨p, _, _, _, hp⟩ := PMF.exists_logTail_extendedEntropy_eq_top
  let S := ⋃ n, spike p n
  have hs : MeasurableSet S := MeasurableSet.iUnion fun _ => measurableSet_Ico
  have hv : volume S = 1 := by
    rw [measure_iUnion (disjoint_spikes p) (fun _ => measurableSet_Ico)]
    simp_rw [width, p.tsum_coe]
  have : IsProbabilityMeasure (volume.restrict S) := ⟨by simp [hv]⟩
  refine ⟨volume.restrict S, this, Measure.absolutelyContinuous_of_le Measure.restrict_le_self,
    uniform_zero hs hv, fun Q hQ ha => ?_⟩
  rw [Measure.conv_comm]
  exact entropy_sum_infinite p hp Q ha

end Cslib.Probability
