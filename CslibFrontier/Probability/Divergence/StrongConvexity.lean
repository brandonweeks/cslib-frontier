/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import CslibFrontier.Probability.MutualInformation.Projection
import CslibFrontier.Probability.Divergence.Mixture
import CslibFrontier.Probability.Pinsker
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Strong convexity of relative entropy in the first law

Project the binary mixture onto its marginal to express the convexity gap
as an average divergence to the mixture. Pinsker and the triangle inequality
give a lower bound in total variation.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Remark 5.2, p. 92,
  and Exercise I.37, p. 182.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] (P Q R : Measure X)
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

private lemma weighted_sq {a b x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hz : 0 ≤ z) (h : z ≤ x + y) :
    a * b * (z ^ 2 / 2) ≤ a * (x ^ 2 / 2) + b * (y ^ 2 / 2) := by
  calc
    _ ≤ a * b * ((x + y) ^ 2 / 2) := by gcongr
    _ ≤ _ := by
      have he : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) =
          a * b * ((x + y) ^ 2 / 2) + (a * x - b * y) ^ 2 / 2 := by
        linear_combination -(a * x ^ 2 + b * y ^ 2) / 2 * hab
      rw [he]
      exact le_add_of_nonneg_right (by positivity)

/-- Exercise I.37 in nats. Mathlib's `tvDist` is twice the book's TV.
The additive form remains valid even for infinite divergence. -/
theorem klDiv_smul_add_smul_add_tvDist_le {a b : ℝ≥0∞} (hab : a + b = 1) :
    klDiv (a • P + b • Q) R + a * b * ENNReal.ofReal (tvDist P Q ^ 2 / 2) ≤
      a * klDiv P R + b * klDiv Q R := by
  let M := a • P + b • Q
  let π := a • Measure.dirac true + b • Measure.dirac false
  let κ := Kernel.boolKernel Q P
  have : IsProbabilityMeasure π := ⟨by simp [π, hab]⟩
  have : IsProbabilityMeasure M := ⟨by simp [M, hab]⟩
  have hout : κ ∘ₘ π = M := by rw [boolKernel_comp_measure]; simp [π, M]
  have hgap : a * klDiv P R + b * klDiv Q R =
      a * klDiv P M + b * klDiv Q M + klDiv M R := by
    have hr := lintegral_klDiv_eq_measureMutualInfo_add π R κ
    have hm := lintegral_klDiv_eq_measureMutualInfo_add π M κ
    rw [hout, klDiv_self, add_zero] at hm
    rw [hout, ← hm] at hr
    simpa [π, κ, lintegral_fintype, mul_comm, add_comm, add_left_comm, add_assoc] using hr
  rw [hgap, add_comm _ (klDiv M R)]
  refine add_le_add le_rfl (le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (ofReal_tvDist_sq_div_two_le_klDiv P M) zero_le)
    (mul_le_mul_of_nonneg_left (ofReal_tvDist_sq_div_two_le_klDiv Q M) zero_le)))
  have ha := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq hab)
  have hb := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hab)
  have h := tvDist_triangle P M Q
  rw [tvDist_comm M Q] at h
  have hw : a.toReal + b.toReal = 1 := by rw [← ENNReal.toReal_add ha hb, hab, ENNReal.toReal_one]
  have hs := weighted_sq ENNReal.toReal_nonneg ENNReal.toReal_nonneg hw tvDist_nonneg h
  have hi := ENNReal.ofReal_le_ofReal hs
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb] at hi
  exact hi

/-- Joint convexity need not be strict (Remark 5.2). If the mixture index
can be read off the sample under both models, no divergence is lost. For
example take both true-index laws to be the point mass at true, both
false-index laws the point mass at false and the decoder the identity. -/
theorem klDiv_smul_add_smul_eq_of_decoder (S : Measure X) [IsProbabilityMeasure S]
    {a b : ℝ≥0∞} (hab : a + b = 1) {f : X → Bool} (hf : Measurable f)
    (hP : ∀ᵐ x ∂P, f x = true) (hQ : ∀ᵐ x ∂Q, f x = false)
    (hR : ∀ᵐ x ∂R, f x = true) (hS : ∀ᵐ x ∂S, f x = false) :
    klDiv (a • P + b • Q) (a • R + b • S) = a * klDiv P R + b * klDiv Q S := by
  let π := a • Measure.dirac true + b • Measure.dirac false
  have : IsProbabilityMeasure π := ⟨by simp [π, hab]⟩
  let g := fun x => (f x, x)
  have hg : Measurable g := hf.prodMk measurable_id
  have lift (U V : Measure X) [IsProbabilityMeasure U] [IsProbabilityMeasure V]
      (hU : ∀ᵐ x ∂U, f x = true) (hV : ∀ᵐ x ∂V, f x = false) :
      (a • U + b • V).map g = π ⊗ₘ Kernel.boolKernel V U := by
    rw [Measure.map_add _ _ hg, Measure.map_smul a hg.aemeasurable,
      Measure.map_smul b hg.aemeasurable]
    unfold π
    rw [Measure.compProd_add_left, Measure.compProd_smul_left, Measure.compProd_smul_left,
      Measure.dirac_compProd, Measure.dirac_compProd,
      Kernel.boolKernel_true, Kernel.boolKernel_false]
    exact congrArg₂ (· + ·) (congrArg (a • ·) (Measure.map_congr (hU.mono fun x hx =>
      Prod.ext hx rfl))) (congrArg (b • ·) (Measure.map_congr (hV.mono fun x hx =>
      Prod.ext hx rfl)))
  refine le_antisymm (klDiv_smul_add_smul_le _ _ _ _ hab) ?_
  have : IsProbabilityMeasure (a • P + b • Q) := ⟨by simp [hab]⟩
  have : IsProbabilityMeasure (a • R + b • S) := ⟨by simp [hab]⟩
  have h := klDiv_map_le (a • P + b • Q) (a • R + b • S) hg
  rw [lift P Q hP hQ, lift R S hR hS, klDiv_compProd_right_eq_lintegral] at h
  simpa [π, lintegral_fintype, mul_comm, add_comm] using h

end Cslib.Probability
