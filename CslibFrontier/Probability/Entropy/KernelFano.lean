/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy.Kernel
public import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.ToMeasure

/-!
# Fano's inequality for a stochastic decoder

Conditioning on the observation leaves at most the uncertainty remaining
after decoding. The decoded value and the target have a finite joint law,
so the discrete Fano inequality applies to their identity estimator.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 3.12 (3.18), p. 57.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The conditional entropy of a countable kernel is the discrete conditional
entropy of its joint law. No choice of conditional law on null atoms matters. -/
theorem kernelConditionalEntropy_compProd [Countable X] [MeasurableSingletonClass X]
    [Countable Y] [MeasurableSingletonClass Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Kernel Y X) [IsMarkovKernel κ] :
    kernelConditionalEntropy μ κ = PMF.extendedConditionalEntropy (μ ⊗ₘ κ).toPMF := by
  let p := (μ ⊗ₘ κ).toPMF
  have hf : (p.map Prod.fst).toMeasure = μ := by
    rw [← PMF.toMeasure_map _ _ measurable_fst, show p.toMeasure = μ ⊗ₘ κ from
      Measure.toPMF_toMeasure _]
    exact Measure.fst_compProd _ _
  have ha (y) : (p.map Prod.fst) y = μ {y} := by
    rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hf]
  rw [← kernelConditionalEntropy_eq_extendedConditionalEntropy κ p, hf]
  rw [hf, ae_iff_of_countable]
  intro y hy
  ext x
  have hs : y ∈ (p.map Prod.fst).support := by rwa [PMF.mem_support_iff, ha]
  rw [PMF.conditionalSnd_apply p y hs, ha, Measure.toPMF_apply]
  unfold p
  rw [Measure.toPMF_apply, ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, ENNReal.mul_div_cancel_right hy (measure_ne_top _ _)]

/-- Fano's inequality in bits for a finite source, an arbitrary standard Borel
observation and a randomized decoder. The error event uses the joint law of
the source and the decoded value. -/
theorem kernelConditionalEntropy_le_fano [Fintype X] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace Y] [Nonempty Y] (π : Measure X) [IsProbabilityMeasure π]
    (K : Kernel X Y) [IsMarkovKernel K] (L : Kernel Y X) [IsMarkovKernel L] :
    let e := (π ⊗ₘ (L ∘ₖ K)).real {z | z.1 ≠ z.2}
    kernelConditionalEntropy (K ∘ₘ π) (K†π) ≤ ENNReal.ofReal
      (Real.binEntropy e / Real.log 2 + e * Real.logb 2 (Fintype.card X - 1)) := by
  refine (kernelConditionalEntropy_le_posterior_comp π K L).trans ?_
  rw [kernelConditionalEntropy_compProd,
    PMF.extendedConditionalEntropy_eq_ofReal]
  apply ENNReal.ofReal_le_ofReal
  have h := PMF.conditionalEntropy_le_binEntropy_add_mul_logb
    (((L ∘ₖ K) ∘ₘ π) ⊗ₘ (L ∘ₖ K)†π).toPMF id
  have hd : MeasurableSet {z : X × X | id z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [← PMF.measureReal_toMeasure_eq_toOuterMeasure, Measure.toPMF_toMeasure,
    show (((L ∘ₖ K) ∘ₘ π) ⊗ₘ (L ∘ₖ K)†π).real {z | id z.1 ≠ z.2} =
      ((π ⊗ₘ (L ∘ₖ K)).map Prod.swap).real {z | id z.1 ≠ z.2} from
      congrArg (fun ρ : Measure (X × X) => ρ.real {z | id z.1 ≠ z.2})
      (compProd_posterior_eq_map_swap (κ := L ∘ₖ K) (μ := π)),
    map_measureReal_apply measurable_swap hd] at h
  rw [show Prod.swap ⁻¹' {z : X × X | id z.1 ≠ z.2} = {z | z.1 ≠ z.2} by
    ext; simp [ne_comm]] at h
  exact h

end Cslib.Probability
