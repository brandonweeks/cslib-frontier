/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.Measure
public import CslibFrontier.Probability.MutualInformation.Projection
import CslibFrontier.Probability.Divergence.Mixture

/-!
# Mixing input laws and channels

For a fixed channel the golden formula writes information as a minimum
of linear costs. For a fixed input marginal, joint convexity of divergence
applies to both the joint law and the product of its marginals.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {a b : ℝ≥0∞}

/-- Fixed-input convexity, [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Theorem 5.3, p. 92. Mixing channels with the same input law mixes their joint
laws with exactly the same weights. -/
theorem measureMutualInfo_smul_add_smul_le (P Q : Measure (X × Y))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P.fst = Q.fst) (hab : a + b = 1) :
    measureMutualInfo (a • P + b • Q) ≤ a * measureMutualInfo P + b * measureMutualInfo Q := by
  have he : (a • P + b • Q).fst = Q.fst := by
    simp only [Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable]
    change a • P.fst + b • Q.fst = Q.fst
    rw [h, ← add_smul, hab, one_smul]
  have hs : (a • P + b • Q).snd = a • P.snd + b • Q.snd := by
    simp only [Measure.snd, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable]
  simp only [measureMutualInfo, he, hs, h, Measure.prod_add, Measure.prod_smul_right]
  exact klDiv_smul_add_smul_le _ _ _ _ hab

/-- Fixed-channel concavity, [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Theorem 5.3, p. 92. Both input laws enter the lower bound, correcting the
repeated first input in the displayed inequality in the first proof. -/
theorem le_measureMutualInfo_smul_add_smul_compProd
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel X Y) [IsMarkovKernel κ] (hab : a + b = 1) :
    a * measureMutualInfo (P ⊗ₘ κ) + b * measureMutualInfo (Q ⊗ₘ κ) ≤
      measureMutualInfo ((a • P + b • Q) ⊗ₘ κ) := by
  let ν := κ ∘ₘ (a • P + b • Q)
  have : IsProbabilityMeasure (a • P + b • Q) := ⟨by simp [hab]⟩
  have he := lintegral_klDiv_eq_measureMutualInfo_add (a • P + b • Q) ν κ
  rw [show klDiv (κ ∘ₘ (a • P + b • Q)) ν = 0 from klDiv_self ν, add_zero,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_klDiv_eq_measureMutualInfo_add, lintegral_klDiv_eq_measureMutualInfo_add] at he
  rw [← he]
  exact add_le_add (mul_le_mul_of_nonneg_left le_self_add zero_le)
    (mul_le_mul_of_nonneg_left le_self_add zero_le)

end Cslib.Probability
