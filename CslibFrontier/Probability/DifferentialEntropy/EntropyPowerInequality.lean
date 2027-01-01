/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.DifferentialEntropy.Smoothing
import CslibFrontier.Probability.DifferentialEntropy.Maximum
import CslibFrontier.Probability.MutualInformation.GaussianSum

/-!
# Entropy power inequality

Integrate the comparison of Gaussian information derivatives from zero signal,
then remove the independent smoothing noise. Equalizing the entropy powers of
the two inputs gives the additive bound. A separate monotonicity argument handles
zero entropy power without dividing by it.
-/

open MeasureTheory ProbabilityTheory Real Module Filter
open scoped Topology ENNReal

namespace Cslib.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {P Q R : Measure E}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] {a b t : ℝ}

private theorem power_upper (hp : MemLp id 2 P) (ha : 0 < a)
    (hm : (∫ x, ‖x‖ ^ 2 ∂P) ≤ a) : entropyPower P ≤ a / finrank ℝ E := by
  let d := (finrank ℝ E : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr finrank_pos
  let c := 2 * π * exp 1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨h, he, hu⟩ := (gaussian_max_entropy_second_moment E finrank_pos ha).2.2
    P hp.norm.integrable_sq hm
  have h' := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ ((2 / d : ℝ) : EReal) from EReal.coe_nonneg.mpr (by positivity))
  have heq : 2 / d * (d / 2 * log (c * a / d)) = log (c * a / d) := by field_simp
  rw [← EReal.coe_mul, heq] at h'
  have hx := EReal.exp_le_exp_iff.mpr h'
  rw [EReal.exp_coe, exp_log (by positivity)] at hx
  rw [entropyPower, he, Option.getD_some]
  have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  rw [ENNReal.toReal_ofReal (by positivity)] at hi
  refine (div_le_div_of_nonneg_right hi hc.le).trans_eq ?_
  change c * a / d / c = a / d
  field_simp

private theorem info_upper (hp : MemLp id 2 P) (ht : 0 < t) :
    gaussianChannelInfo P t ≤ t * (∫ x, ‖x‖ ^ 2 ∂P) / 2 := by
  let m := ∫ x, ‖x‖ ^ 2 ∂P
  let d := (finrank ℝ E : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr finrank_pos
  have hm : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hi, he⟩ := gaussianShift_second_moment hp (√(t⁻¹))
  rw [sq_sqrt (by positivity)] at he
  have hu := power_upper hi (show 0 < m + t⁻¹ * d by positivity) he.le
  rw [entropyPower_gaussianShift hp (by positivity), inv_inv] at hu
  change t⁻¹ * exp (2 / d * gaussianChannelInfo P t) ≤ _ at hu
  have hh := (mul_le_mul_of_nonneg_left
    (add_one_le_exp (2 / d * gaussianChannelInfo P t)) (inv_nonneg.mpr ht.le)).trans hu
  change t⁻¹ * _ ≤ (m + t⁻¹ * d) / d at hh
  field_simp at hh
  change _ ≤ t * m / 2
  linarith

private theorem info_zero (hp : MemLp id 2 P) :
    Tendsto (gaussianChannelInfo P) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun t => t * (∫ x, ‖x‖ ^ 2 ∂P) / 2) ?_
    (Eventually.of_forall fun t => ENNReal.toReal_nonneg) ?_
  · simpa using (show Continuous (fun t : ℝ => t * (∫ x, ‖x‖ ^ 2 ∂P) / 2)
      by fun_prop).continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin] with t ht using info_upper hp ht

private theorem info_mix (hp : MemLp id 2 P) (hq : MemLp id 2 Q) (hr : MemLp id 2 R)
    (hab : a ^ 2 + b ^ 2 = 1)
    (he : (P.prod Q).map (fun p => a • p.1 + b • p.2) = R) (ht : 0 < t) :
    a ^ 2 * gaussianChannelInfo P t + b ^ 2 * gaussianChannelInfo Q t ≤
      gaussianChannelInfo R t := by
  let F := fun x => gaussianChannelInfo R x -
    (a ^ 2 * gaussianChannelInfo P x + b ^ 2 * gaussianChannelInfo Q x)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt F (deriv (gaussianChannelInfo R) x -
      (a ^ 2 * deriv (gaussianChannelInfo P) x + b ^ 2 * deriv (gaussianChannelInfo Q) x)) x := by
    have h {μ : Measure E} [IsProbabilityMeasure μ] (hi : MemLp id 2 μ) :
        DifferentiableAt ℝ (gaussianChannelInfo μ) x :=
      (hasDerivAt_measureMutualInfo_sqrt_smul_add hi hx).differentiableAt
    exact (h hr).hasDerivAt.sub (((h hp).hasDerivAt.const_mul _).add
      ((h hq).hasDerivAt.const_mul _))
  have hm : MonotoneOn F (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · rw [isOpen_Ioi.interior_eq]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    rw [isOpen_Ioi.interior_eq]
    intro x hx
    rw [(hd x hx).deriv, sub_nonneg, ← he]
    exact le_deriv_measureMutualInfo_gaussian_mix hp hq hab hx
  have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero, sub_zero] using
      (info_zero hr).sub (((info_zero hp).const_mul (a ^ 2)).add
        ((info_zero hq).const_mul (b ^ 2)))
  apply sub_nonneg.mp
  refine le_of_tendsto h0 ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with x hx hx'
  exact hm hx ht (le_of_lt hx')

private theorem power_mix (hp : MemLp id 2 P) (hq : MemLp id 2 Q) (hr : MemLp id 2 R)
    (hab : a ^ 2 + b ^ 2 = 1) (he : (P.prod Q).map (fun p => a • p.1 + b • p.2) = R) :
    min (entropyPower P) (entropyPower Q) ≤ entropyPower R := by
  have hl {μ : Measure E} [IsProbabilityMeasure μ] (hi : MemLp id 2 μ) :
      Tendsto (fun t : ℝ => entropyPower (gaussianShift (√t) ∘ₘ μ)) (𝓝[>] 0)
        (𝓝 (entropyPower μ)) :=
    (tendsto_entropyPower_gaussianShift hi).comp
      (by
        simpa using (continuous_sqrt.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  refine le_of_tendsto_of_tendsto ((hl hp).min (hl hq)) (hl hr) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [entropyPower_gaussianShift hp ht, entropyPower_gaussianShift hq ht,
    entropyPower_gaussianShift hr ht]
  have hi := info_mix hp hq hr hab he (inv_pos.mpr ht)
  have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  let z := min (gaussianChannelInfo P t⁻¹) (gaussianChannelInfo Q t⁻¹)
  have hz : z ≤ gaussianChannelInfo R t⁻¹ := by
    calc
      z = a ^ 2 * z + b ^ 2 * z := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))).trans hi
  have hm : Monotone (fun x => t * exp (2 / (finrank ℝ E : ℝ) * x)) :=
    fun _ _ h => mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))) ht.le
  exact hm.map_min.symm.le.trans (hm hz)

/-- **Entropy power inequality** [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Theorem 3.16, p. 64. The convolution is the sum law under the independent product
of the given laws. We use nats and allow singular laws and entropy minus infinity. -/
public theorem entropyPower_add_le_conv (hp : MemLp id 2 P) (hq : MemLp id 2 Q) :
    entropyPower P + entropyPower Q ≤ entropyPower (P ∗ Q) := by
  by_cases hx : 0 < entropyPower P
  swap
  · simp only [Measure.conv_comm P Q]
    exact (add_le_of_nonpos_left (not_lt.mp hx)).trans (entropyPower_le_conv hq hp)
  by_cases hy : 0 < entropyPower Q
  swap
  · exact (add_le_of_nonpos_right (not_lt.mp hy)).trans (entropyPower_le_conv hp hq)
  let c := entropyPower P + entropyPower Q
  have hc : 0 < c := add_pos hx hy
  let u := √(entropyPower P / c)
  let v := √(entropyPower Q / c)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hu' : u ^ 2 = entropyPower P / c := sq_sqrt (by positivity)
  have hv' : v ^ 2 = entropyPower Q / c := sq_sqrt (by positivity)
  have huv : u ^ 2 + v ^ 2 = 1 := by rw [hu', hv', ← add_div]; exact div_self hc.ne'
  let U := P.map (fun x => u⁻¹ • x)
  let V := Q.map (fun y => v⁻¹ • y)
  have hU : IsProbabilityMeasure U :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hV : IsProbabilityMeasure V :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hpu : MemLp id 2 U := (memLp_map_measure_iff (by fun_prop)
    (by fun_prop)).mpr (hp.const_smul u⁻¹)
  have hqv : MemLp id 2 V := (memLp_map_measure_iff (by fun_prop)
    (by fun_prop)).mpr (hq.const_smul v⁻¹)
  have hsum : (U.prod V).map (fun p => u • p.1 + v • p.2) = P ∗ Q := by
    unfold U V
    rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), Measure.conv]
    congr 1
    ext p
    simp [smul_smul, hu.ne', hv.ne']
  refine le_trans (le_min ?_ ?_) (power_mix hpu hqv (memLp_id_conv hp hq) huv hsum)
  · have h : entropyPower U = (u⁻¹) ^ 2 * entropyPower P :=
      entropyPower_map_smul hp (inv_pos.mpr hu)
    rw [h, inv_pow, hu']
    change c ≤ _
    field_simp
    exact le_rfl
  · have h : entropyPower V = (v⁻¹) ^ 2 * entropyPower Q :=
      entropyPower_map_smul hq (inv_pos.mpr hv)
    rw [h, inv_pow, hv']
    change c ≤ _
    field_simp
    exact le_rfl

end Cslib.Probability
