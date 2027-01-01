/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.Probability.Kernel.Composition.RadonNikodym
import CslibFrontier.Probability.Divergence.LogRatio
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-!
# Lower bounds from a proposed posterior

Use the joint law in observation-first order. Under finite information,
the posterior density relative to the input marginal gives the optimal
logarithmic score. A candidate may vanish on a set of positive joint
probability, so the score can be negative infinity.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 4.4, p. 70.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated Y X]
    (P : Measure (Y × X)) [IsProbabilityMeasure P] (κ : Kernel Y X) [IsMarkovKernel κ]

/-- Expected log density of a proposed posterior relative to the input
marginal, in nats. At infinite information the positive and negative
parts can both be infinite. Only use the difference when defined. -/
noncomputable def posteriorLogScore : EReal :=
  let L := fun p : Y × X => ENNReal.log (κ.rnDeriv (Kernel.const Y P.snd) p.1 p.2)
  ((∫⁻ p, (L p).toENNReal ∂P) : EReal) - (∫⁻ p, (-L p).toENNReal ∂P)

private lemma score_parts (h : measureMutualInfo P ≠ ⊤)
    (hk : ∀ᵐ y ∂P.fst, κ y ≪ P.snd) :
    let L := fun p : Y × X => ENNReal.log (κ.rnDeriv (Kernel.const Y P.snd) p.1 p.2)
    let a := ∫⁻ p, (L p).toENNReal ∂P
    let b := ∫⁻ p, (-L p).toENNReal ∂P
    a ≠ ⊤ ∧ a + klDiv P (P.fst ⊗ₘ κ) = b + measureMutualInfo P := by
  intro L a b
  let Q := P.fst.prod P.snd
  let R := P.fst ⊗ₘ κ
  have hp : P ≪ Q := (klDiv_ne_top_iff.mp h).1
  have hr : R ≪ Q := by
    unfold Q R
    rw [← Measure.compProd_const, Measure.absolutelyContinuous_compProd_right_iff]
    exact hk
  have he : R.rnDeriv Q =ᵐ[Q] fun p => κ.rnDeriv (Kernel.const Y P.snd) p.1 p.2 := by
    unfold R Q
    rw [← Measure.compProd_const]
    exact rnDeriv_measure_compProd_right _ _ _
  have ha : a = ∫⁻ p, logRatioPos R Q Q p ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hp.ae_le he, hp.ae_le Q.rnDeriv_self] with p hv hu
    simp [L, logRatioPos_eq, hu, hv]
  have hb : b = ∫⁻ p, logRatioPos Q R Q p ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hp.ae_le he, hp.ae_le Q.rnDeriv_self] with p hv hu
    simp [L, logRatioPos_eq, hu, hv, ENNReal.log_inv]
  obtain ⟨hf, hd⟩ := lintegral_logRatioPos_difference hp
    (Measure.AbsolutelyContinuous.rfl : Q ≪ Q) hr (.inl h)
  rw [← ha, ← hb] at hf hd
  refine ⟨hf.elim id fun hn => ?_, hd⟩
  have hi : klDiv P Q ≠ ⊤ := h
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hn, hi⟩) (hd ▸ le_self_add)

private lemma gap {a b i d : ℝ≥0∞} (ha : a ≠ ⊤) (hi : i ≠ ⊤) (he : a + d = b + i) :
    (a : EReal) - b = (i : EReal) - d := by
  by_cases hd : d = ⊤
  · have hb : b = ⊤ := by
      by_contra hn
      exact (ENNReal.add_ne_top.mpr ⟨hn, hi⟩) (by rw [← he, hd, add_top])
    simp [hd, hb, sub_eq_add_neg]
  have hb := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ha, hd⟩)
    (show b ≤ a + d by rw [he]; exact le_self_add)
  have h := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add ha hd, ENNReal.toReal_add hb hi] at h
  rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb,
    ← EReal.coe_ennreal_toReal hi, ← EReal.coe_ennreal_toReal hd, ← EReal.coe_sub,
    ← EReal.coe_sub]
  congr 1
  linarith

/-- Equation (4.8). The gap is the divergence from the proposed joint law.
This includes score minus infinity for an infinite mismatch. -/
theorem posteriorLogScore_eq_sub (h : measureMutualInfo P ≠ ⊤)
    (hk : ∀ᵐ y ∂P.fst, κ y ≪ P.snd) :
    posteriorLogScore P κ = (measureMutualInfo P : EReal) - klDiv P (P.fst ⊗ₘ κ) :=
  gap (score_parts P κ h hk).1 h (score_parts P κ h hk).2

/-- Theorem 4.4. An admissible posterior gives a lower bound on information.
At infinite information this comparison is automatic for every defined score. -/
theorem posteriorLogScore_le (hk : ∀ᵐ y ∂P.fst, κ y ≪ P.snd) :
    posteriorLogScore P κ ≤ (measureMutualInfo P : EReal) := by
  by_cases h : measureMutualInfo P = ⊤
  · simp [h]
  rw [posteriorLogScore_eq_sub P κ h hk]
  rw [sub_eq_add_neg]
  apply add_le_of_nonpos_right
  simpa only [neg_zero] using EReal.neg_le_neg_iff.mpr
    (EReal.coe_ennreal_nonneg (klDiv P (P.fst ⊗ₘ κ)))

/-- The supremum in (4.7) is attained by the conditional kernel. -/
theorem isGreatest_posteriorLogScore [StandardBorelSpace X] [Nonempty X]
    (h : measureMutualInfo P ≠ ⊤) :
    IsGreatest {r | ∃ η : Kernel Y X, IsMarkovKernel η ∧
      (∀ᵐ y ∂P.fst, η y ≪ P.snd) ∧ r = posteriorLogScore P η} (measureMutualInfo P : EReal) := by
  constructor
  · have hk : ∀ᵐ y ∂P.fst, P.condKernel y ≪ P.snd := by
      have hp : P ≪ P.fst.prod P.snd := (klDiv_ne_top_iff.mp h).1
      rw [← Measure.compProd_const] at hp
      exact Measure.absolutelyContinuous_compProd_right_iff.mp
        (show P.fst ⊗ₘ P.condKernel ≪ P.fst ⊗ₘ Kernel.const Y P.snd by
          rw [Measure.disintegrate]; exact hp)
    refine ⟨P.condKernel, inferInstance, hk, ?_⟩
    rw [posteriorLogScore_eq_sub P _ h hk, Measure.disintegrate, klDiv_self,
      EReal.coe_ennreal_zero, sub_zero]
  rintro _ ⟨η, hη, hk, rfl⟩
  exact posteriorLogScore_le P η hk

end Cslib.Probability
