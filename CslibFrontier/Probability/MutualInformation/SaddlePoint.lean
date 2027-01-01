/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.Measure
public import CslibFrontier.Probability.MutualInformation.Projection
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import CslibFrontier.Probability.Divergence.LowerSemicontinuity
import CslibFrontier.Probability.Divergence.Mixture
import CslibFrontier.Probability.Divergence.MixtureDerivative

/-!
# The saddle point of a channel

Perturb an optimal input law towards a competitor. The golden formula
bounds the competitor's mean divergence to each perturbed output. Setwise
lower semicontinuity and Fatou's lemma pass to the optimal output.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, §5.2, pp. 94–95.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountableOrCountablyGenerated X Y]
  (κ : Kernel X Y) [IsMarkovKernel κ] {S : Set (Measure X)}
  (hS : Convex ℝ≥0∞ S) (hp : ∀ P ∈ S, IsProbabilityMeasure P)
  {P : Measure X} (hP : P ∈ S)
  (hmax : IsMaxOn (fun μ => measureMutualInfo (μ ⊗ₘ κ)) S P)

include hS hp hP hmax

/-- Theorem 5.4. At any maximizing input in a convex family of probability laws,
its output minimizes the average divergence, and holding that output fixed the
same input maximizes the average divergence. This includes infinite capacity. -/
theorem saddlePoint_lintegral_klDiv {Q : Measure X} (hQ : Q ∈ S)
    (R : Measure Y) [IsProbabilityMeasure R] :
    (∫⁻ x, klDiv (κ x) (κ ∘ₘ P) ∂Q) ≤ ∫⁻ x, klDiv (κ x) (κ ∘ₘ P) ∂P ∧
    (∫⁻ x, klDiv (κ x) (κ ∘ₘ P) ∂P) ≤ ∫⁻ x, klDiv (κ x) R ∂P := by
  have := hp P hP
  have := hp Q hQ
  rw [lintegral_klDiv_eq_measureMutualInfo_add P, klDiv_self, add_zero,
    lintegral_klDiv_eq_measureMutualInfo_add P]
  refine ⟨?_, le_self_add⟩
  let C := measureMutualInfo (P ⊗ₘ κ)
  by_cases hc : C = ⊤
  · exact le_top.trans_eq hc.symm
  let t := fun n : ℕ => (1 / 2 : ℝ) ^ n
  have ht (n : ℕ) : t n ∈ Ioc (0 : ℝ) 1 :=
    ⟨by unfold t; positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hw (n : ℕ) : ENNReal.ofReal (t n) + ENNReal.ofReal (1 - t n) = 1 := by
    rw [← ENNReal.ofReal_add (ht n).1.le (sub_nonneg.mpr (ht n).2)]
    simp
  have hm (n : ℕ) : lawMix Q P (t n) ∈ S := hS hQ hP zero_le zero_le (hw n)
  let q : ℕ → ProbabilityMeasure Y := fun n =>
    have := hp _ (hm n)
    ⟨κ ∘ₘ lawMix Q P (t n), inferInstance⟩
  have bound (n : ℕ) : (∫⁻ x, klDiv (κ x) (q n) ∂Q) ≤ C := by
    have := hp _ (hm n)
    have h := lintegral_klDiv_eq_measureMutualInfo_add (lawMix Q P (t n)) (q n) κ
    rw [show klDiv (κ ∘ₘ lawMix Q P (t n)) (q n) = 0 from
        klDiv_self (q n : Measure Y),
      add_zero] at h
    have hle := h.le.trans (hmax (hm n))
    rw [lawMix, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      smul_eq_mul, smul_eq_mul, lintegral_klDiv_eq_measureMutualInfo_add P] at hle
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (ht n).1).ne'
      ENNReal.ofReal_ne_top).mp
    apply (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 - t n)) hc)).mp
    rw [← add_mul, hw, one_mul]
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left le_self_add zero_le)) hle
  have hout (s : Set Y) : Tendsto (fun n => (q n : Measure Y) s) atTop (𝓝 ((κ ∘ₘ P) s)) := by
    have h₀ : Tendsto t atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h₁ := (ENNReal.continuous_mul_const (measure_ne_top (κ ∘ₘ Q) s)).continuousAt.tendsto.comp
      (ENNReal.tendsto_ofReal h₀)
    have h₂ := (ENNReal.continuous_mul_const (measure_ne_top (κ ∘ₘ P) s)).continuousAt.tendsto.comp
      (ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub h₀))
    simpa [q, lawMix, Measure.comp_add, Measure.comp_smul, Function.comp_def] using h₁.add h₂
  refine le_trans (b := ∫⁻ x, liminf (fun n => klDiv (κ x) (q n)) atTop ∂Q)
    (lintegral_mono fun x => ?_) ?_
  · exact klDiv_le_liminf_of_setwise (P := ⟨κ x, inferInstance⟩)
      (Q := ⟨κ ∘ₘ P, inferInstance⟩) (p := fun _ => ⟨κ x, inferInstance⟩) (q := q)
      (fun _ _ => tendsto_const_nhds) (fun s _ => hout s)
  exact (lintegral_liminf_le (f := fun n x => klDiv (κ x) (q n)) fun n =>
    measurable_klDiv_kernel κ (Kernel.const X (q n))).trans
      (liminf_le_of_frequently_le (Eventually.of_forall bound).frequently)

/-- Corollary 5.5. Every feasible output is dominated by the optimal output
at finite capacity, with divergence bounded by the capacity. -/
theorem klDiv_output_le_of_isMaxOn {Q : Measure X} (hQ : Q ∈ S)
    (hc : measureMutualInfo (P ⊗ₘ κ) ≠ ⊤) :
    klDiv (κ ∘ₘ Q) (κ ∘ₘ P) ≤ measureMutualInfo (P ⊗ₘ κ) ∧ (κ ∘ₘ Q) ≪ (κ ∘ₘ P) := by
  have := hp P hP
  have := hp Q hQ
  have h := (saddlePoint_lintegral_klDiv κ hS hp hP hmax hQ (κ ∘ₘ P)).1
  rw [lintegral_klDiv_eq_measureMutualInfo_add, lintegral_klDiv_eq_measureMutualInfo_add,
    klDiv_self, add_zero] at h
  have he := le_add_self.trans h
  exact ⟨he, (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top hc he)).1⟩

/-- Corollary 5.5. At finite capacity all maximizing inputs have the same output. -/
theorem output_eq_of_isMaxOn {Q : Measure X} (hQ : Q ∈ S)
    (hopt : IsMaxOn (fun μ => measureMutualInfo (μ ⊗ₘ κ)) S Q)
    (hc : measureMutualInfo (P ⊗ₘ κ) ≠ ⊤) : κ ∘ₘ Q = κ ∘ₘ P := by
  have := hp P hP
  have := hp Q hQ
  have h := (saddlePoint_lintegral_klDiv κ hS hp hP hmax hQ (κ ∘ₘ P)).1
  rw [lintegral_klDiv_eq_measureMutualInfo_add P, klDiv_self, add_zero] at h
  have he : measureMutualInfo (Q ⊗ₘ κ) = measureMutualInfo (P ⊗ₘ κ) :=
    le_antisymm (hmax hQ) (hopt hP)
  have hl := (isLeast_lintegral_klDiv Q κ).2
    (show _ from ⟨κ ∘ₘ P, inferInstance, rfl⟩)
  exact ((lintegral_klDiv_eq_measureMutualInfo_iff Q (κ ∘ₘ P) κ).mp
    (le_antisymm (h.trans_eq he.symm) hl)).resolve_left (he ▸ hc)

/-- Corollary 5.6. The minimum over reference laws of the worst feasible
conditional divergence equals the maximum information. The output of a
maximizer attains the minimum, even at infinite capacity. -/
theorem isLeast_iSup_lintegral_klDiv :
    IsLeast (Set.range fun R : ProbabilityMeasure Y =>
      ⨆ Q ∈ S, ∫⁻ x, klDiv (κ x) (R : Measure Y) ∂Q) (measureMutualInfo (P ⊗ₘ κ)) := by
  have := hp P hP
  have he := lintegral_klDiv_eq_measureMutualInfo_add P (κ ∘ₘ P) κ
  rw [klDiv_self, add_zero] at he
  constructor
  · refine ⟨⟨κ ∘ₘ P, inferInstance⟩, le_antisymm (iSup_le fun Q => iSup_le fun hQ => ?_)
      (le_iSup_of_le P (le_iSup_of_le hP he.ge))⟩
    exact (saddlePoint_lintegral_klDiv κ hS hp hP hmax hQ (κ ∘ₘ P)).1.trans_eq he
  rintro _ ⟨R, rfl⟩
  exact le_iSup_of_le P (le_iSup_of_le hP (he.ge.trans
    (saddlePoint_lintegral_klDiv κ hS hp hP hmax hP (R : Measure Y)).2))

omit hS hp hP hmax in
/-- [PolyanskiyWu2025], CUP prepublication 2024-08-16, Corollary 5.8, p. 97.
Capacity is bounded by information radius, which is bounded by the KL diameter.
No maximizing input or minimizing reference is required. -/
theorem capacity_le_radius_le_diameter [Nonempty X] :
    (⨆ P : ProbabilityMeasure X, measureMutualInfo ((P : Measure X) ⊗ₘ κ)) ≤
      ⨅ R : ProbabilityMeasure Y, ⨆ x, klDiv (κ x) (R : Measure Y) ∧
    (⨅ R : ProbabilityMeasure Y, ⨆ x, klDiv (κ x) (R : Measure Y)) ≤
      ⨆ x, ⨆ y, klDiv (κ x) (κ y) := by
  constructor
  · refine iSup_le fun P => le_iInf fun R => ?_
    have h := lintegral_klDiv_eq_measureMutualInfo_add (P : Measure X) (R : Measure Y) κ
    refine le_trans (le_self_add.trans_eq h.symm) ?_
    simpa only [lintegral_const, measure_univ, mul_one] using
      (lintegral_mono (μ := (P : Measure X)) fun x =>
        le_iSup (fun y => klDiv (κ y) (R : Measure Y)) x)
  obtain ⟨y⟩ := ‹Nonempty X›
  refine iInf_le_of_le (⟨κ y, inferInstance⟩ : ProbabilityMeasure Y) (iSup_le fun x => ?_)
  exact le_iSup_of_le x (le_iSup_of_le y le_rfl)

end Cslib.Probability
