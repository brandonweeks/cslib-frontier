/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Rademacher.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Foundations.Analysis.ChernoffParameter
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpExpect
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Probability.ChangeOfMeasure

/-!
# Rademacher complexity of mixtures with bounded relative entropy

For a fixed sample, the change-of-measure inequality controls the supremum over all
posterior laws at once. Averaging the exponential over signs before integrating against
the prior leaves a scalar Rademacher sum for each parameter [PolyanskiyWu2025, Remark 4.6].
For finite data spaces, `Cslib.MachineLearning.rademacherComplexity_le` transfers the
sample-wise bound to every sampling PMF.
-/

open MeasureTheory InformationTheory Finset Real Cslib.BitString
open scoped BigOperators

namespace Cslib.MachineLearning

/-- Empirical Rademacher complexity of mixtures in a KL ball of radius `C` nats.
The bound is uniform in the sample, with arbitrary measurable parameter space and
no cardinality restriction on the function class [PolyanskiyWu2025, Remark 4.6]. -/
public theorem empiricalRademacherComplexity_le_of_klDiv {Θ Z : Type*} [MeasurableSpace Θ]
    (Q : Measure Θ) [IsProbabilityMeasure Q] {f : Θ → Z → ℝ} {M C : ℝ}
    (hf : ∀ z, Measurable fun θ => f θ z) (hM : 0 ≤ M) (hb : ∀ θ z, |f θ z| ≤ M)
    (hC : 0 ≤ C) {m : ℕ} (hm : 0 < m) (S : Fin m → Z) :
    empiricalRademacherComplexity
      {g | ∃ P : Measure Θ, IsProbabilityMeasure P ∧ klDiv P Q ≤ ENNReal.ofReal C ∧
        ∀ z, g z = ∫ θ, f θ z ∂P} S ≤ M * √(2 * C / m) := by
  let F : Set (Z → ℝ) := {g | ∃ P : Measure Θ, IsProbabilityMeasure P ∧
    klDiv P Q ≤ ENNReal.ofReal C ∧ ∀ z, g z = ∫ θ, f θ z ∂P}
  have : Nonempty F := ⟨⟨_, Q, inferInstance, by simp, fun _ => rfl⟩⟩
  let Y (σ : Fin m → Bool) (θ : Θ) := ∑ i, f θ (S i) * signVal (σ i)
  let A (σ : Fin m → Bool) := ⨆ g : F, ∑ i, g.val (S i) * signVal (σ i)
  have key (t : ℝ) (ht : 0 < t) :
      (𝔼 σ, A σ) ≤ C / t + t * (m * M ^ 2 / 2) := by
    let L (σ : Fin m → Bool) (θ : Θ) := exp (t * Y σ θ)
    have hi (σ) : Integrable (L σ) Q := by
      have hmeas : Measurable (Y σ) :=
        Finset.measurable_fun_sum _ fun i _ => (hf (S i)).mul_const _
      refine Integrable.of_bound (by unfold L; fun_prop) (exp (t * (m * M))) ?_
      filter_upwards with θ
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      apply exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ ht.le
      simpa [Y] using (Finset.sum_le_sum (s := univ) fun i _ =>
        (le_abs_self (f θ (S i) * signVal (σ i))).trans
          (show _ ≤ M by simpa [abs_mul] using hb θ (S i)))
    have hpoint (σ) : exp (t * A σ) ≤ exp C * ∫ θ, L σ θ ∂Q := by
      rw [← exp_log (integral_exp_pos (hi σ)), ← exp_add, exp_le_exp]
      apply (le_div_iff₀' ht).mp
      apply ciSup_le
      rintro ⟨g, P, hp, hk, hg⟩
      apply (le_div_iff₀' ht).mpr
      have hterm (i) : Integrable (fun θ => f θ (S i) * signVal (σ i)) P :=
        (Integrable.of_bound (hf (S i)).aestronglyMeasurable M
          (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hb θ (S i))).mul_const _
      have hy : Integrable (Y σ) P := integrable_finsetSum _ fun i _ => hterm i
      have hu := Probability.integral_le_toReal_klDiv_add_log_integral_exp
        (hk.trans_lt ENNReal.ofReal_lt_top).ne (hy.const_mul t) (hi σ)
      rw [integral_const_mul, show (∫ θ, Y σ θ ∂P) = ∑ i, g (S i) * signVal (σ i) by
        unfold Y
        rw [integral_finsetSum _ fun i _ => hterm i]
        simp only [hg, integral_mul_const]] at hu
      exact hu.trans (add_le_add_left (ENNReal.toReal_le_of_le_ofReal hC hk) _)
    have hmean : (𝔼 σ, ∫ θ, L σ θ ∂Q) ≤ exp (t ^ 2 * (m * M ^ 2) / 2) := by
      rw [Fintype.expect_eq_sum_div_card, ← integral_finsetSum _ (fun σ _ => hi σ),
        ← integral_div]
      refine (integral_mono ((integrable_finsetSum _ (fun σ _ => hi σ)).div_const _)
        (integrable_const (exp (t ^ 2 * (m * M ^ 2) / 2))) ?_).trans_eq (by simp)
      intro θ
      dsimp only
      rw [← Fintype.expect_eq_sum_div_card]
      refine (expect_exp_mul_sum_mul_signVal_le (fun i => f θ (S i)) t).trans ?_
      gcongr
      simpa using (Finset.sum_le_sum (s := univ) fun i _ =>
        sq_le_sq.mpr ((hb θ (S i)).trans (le_abs_self M)))
    have hu : exp (t * 𝔼 σ, A σ) ≤ exp (C + t ^ 2 * (m * M ^ 2) / 2) := by
      rw [mul_expect, exp_add]
      refine (Cslib.ForMathlib.Real.exp_expect_le _).trans ?_
      refine (Finset.expect_le_expect fun σ _ => hpoint σ).trans ?_
      rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left hmean (exp_pos _).le
    rw [exp_le_exp] at hu
    rw [div_add' _ _ _ ht.ne', le_div_iff₀ ht]
    linear_combination hu
  rw [empiricalRademacherComplexity_def, rademacherAverage_eq_expect_ciSup_sum_div]
  refine (div_le_div_of_nonneg_right
    (Cslib.ForMathlib.Real.le_two_mul_sqrt_of_forall_le hC (by positivity) key)
    (Nat.cast_nonneg m)).trans_eq ?_
  have hm' : (0 : ℝ) < m := by positivity
  rw [show C * (m * M ^ 2 / 2) = (M * m / 2) ^ 2 * (2 * C / m) by field_simp,
    sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  field_simp

end Cslib.MachineLearning
