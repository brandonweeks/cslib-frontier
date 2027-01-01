/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Measure
public import CslibFrontier.Probability.DifferentialEntropy.Extended
import CslibFrontier.Probability.DifferentialEntropy.Chain
import CslibFrontier.Probability.DifferentialEntropy.Conditioning
import CslibFrontier.Probability.Divergence.LogRatio

/-!
# Mutual information from differential entropies

Separating the positive and negative log-density integrals before summing lets
the entropy deficit be infinite. The marginal entropies must be defined and
above negative infinity, and the joint entropy defined and below positive
infinity. The joint upper bound alone would allow opposite infinite marginals.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 44, Theorem 3.4(d).
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma llr_parts {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : P ≪ Q) :
    (∫⁻ x, ENNReal.ofReal (-llr P Q x) ∂P) ≠ ⊤ ∧
    (∫⁻ x, ENNReal.ofReal (llr P Q x) ∂P) =
      klDiv P Q + ∫⁻ x, ENNReal.ofReal (-llr P Q x) ∂P := by
  have h₁ : logRatioPos P Q Q =ᵐ[P] fun x => ENNReal.ofReal (llr P Q x) := by
    filter_upwards [h.ae_le Q.rnDeriv_self, Measure.rnDeriv_pos h,
      h.ae_le (Measure.rnDeriv_ne_top P Q)] with x hq hp ht
    rw [logRatioPos_eq, hq, div_one, ENNReal.log_pos_real hp.ne' ht]
    rfl
  have h₂ : logRatioPos Q P Q =ᵐ[P] fun x => ENNReal.ofReal (-llr P Q x) := by
    filter_upwards [h.ae_le Q.rnDeriv_self, Measure.rnDeriv_pos h,
      h.ae_le (Measure.rnDeriv_ne_top P Q)] with x hq hp ht
    rw [logRatioPos_eq, hq, one_div, ENNReal.log_inv, ENNReal.log_pos_real hp.ne' ht]
    rfl
  rw [← lintegral_congr_ae h₁, ← lintegral_congr_ae h₂]
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_logRatioPos_reverse_le_exp_neg_one h .rfl), lintegral_logRatioPos_eq h .rfl⟩

private lemma balance (P : Measure α) {i x y j : α → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hj : Measurable j)
    (he : ∀ᵐ z ∂P, i z + x z + y z = j z) :
    (∫⁻ z, ENNReal.ofReal (i z) ∂P) + (∫⁻ z, ENNReal.ofReal (x z) ∂P) +
      (∫⁻ z, ENNReal.ofReal (y z) ∂P) + (∫⁻ z, ENNReal.ofReal (-j z) ∂P) =
    (∫⁻ z, ENNReal.ofReal (-i z) ∂P) + (∫⁻ z, ENNReal.ofReal (-x z) ∂P) +
      (∫⁻ z, ENNReal.ofReal (-y z) ∂P) + (∫⁻ z, ENNReal.ofReal (j z) ∂P) := by
  iterate 6 rw [← lintegral_add_right _ (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [he] with z hz
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  iterate 6 rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_ofReal']
  have ha (a : ℝ) : max a 0 - max (-a) 0 = a := by grind
  linarith only [hz, ha (i z), ha (x z), ha (y z), ha (j z)]

private lemma deficit {d a b c u v w : ℝ≥0∞} {x y j : EReal}
    (he : d + a + b + c = u + v + w)
    (hx : (if u = ⊤ ∧ a = ⊤ then none else some ((u : EReal) - a)) = some x)
    (hy : (if v = ⊤ ∧ b = ⊤ then none else some ((v : EReal) - b)) = some y)
    (hj : (if c = ⊤ ∧ w = ⊤ then none else some ((c : EReal) - w)) = some j)
    (hx' : x ≠ ⊥) (hy' : y ≠ ⊥) (hj' : j ≠ ⊤) :
    (d : EReal) = x + y - j := by
  have aux {r s : ℝ≥0∞} {t : EReal}
      (h : (if r = ⊤ ∧ s = ⊤ then none else some ((r : EReal) - s)) = some t)
      (ht : t ≠ ⊥) : s ≠ ⊤ := by
    rintro rfl
    split at h
    · contradiction
    · simp only [EReal.coe_ennreal_top, EReal.sub_top, Option.some.injEq] at h
      exact ht h.symm
  have ha := aux hx hx'
  have hb := aux hy hy'
  have hc : c ≠ ⊤ := by
    rintro rfl
    by_cases hw : w = ⊤
    · simp [hw] at hj
    · simp only [hw, and_false, ↓reduceIte, EReal.coe_ennreal_top,
        ← EReal.coe_ennreal_toReal hw, EReal.top_sub_coe, Option.some.injEq] at hj
      exact hj' hj.symm
  simp only [ha, hb, hc, and_false, false_and, ↓reduceIte, Option.some.injEq] at hx hy hj
  subst x y j
  have h := congrArg (fun n : ℝ≥0∞ => (n : EReal)) he
  simp only [EReal.coe_ennreal_add] at h
  rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb,
    ← EReal.coe_ennreal_toReal hc] at h ⊢
  rw [sub_eq_add_neg, EReal.neg_sub (.inl (by simp)) (.inl (by simp))]
  calc
    _ = ((((d : EReal) + a.toReal + b.toReal + c.toReal) - c.toReal) - b.toReal) -
        a.toReal := by simp only [EReal.add_sub_cancel_right]
    _ = _ := by
      rw [h]
      simp only [sub_eq_add_neg, ← EReal.coe_neg]
      ac_rfl

/-- The entropy deficit in nats, including infinite information. Opposite infinite
marginal entropies would make the sum undefined. -/
theorem measureMutualInfo_eq_entropy_deficit {P : Measure (α × β)} [IsProbabilityMeasure P]
    {μ : Measure α} [SigmaFinite μ] {ν : Measure β} [SigmaFinite ν]
    (h : P ≪ μ.prod ν) {x y j : EReal}
    (hx : extendedDiffEntropy P.fst μ = some x) (hy : extendedDiffEntropy P.snd ν = some y)
    (hj : extendedDiffEntropy P (μ.prod ν) = some j)
    (hx' : x ≠ ⊥) (hy' : y ≠ ⊥) (hj' : j ≠ ⊤) :
    (measureMutualInfo P : EReal) = x + y - j := by
  have hs : P.snd ≪ ν :=
    (h.map measurable_snd).trans Measure.quasiMeasurePreserving_snd.absolutelyContinuous
  have hc := absolutelyContinuous_prod_snd h hs
  obtain ⟨hf, hp, hl⟩ := llr_prod_marginals hc
  have he := balance P (i := llr P (P.fst.prod P.snd))
    ((measurable_llr P.fst μ).comp measurable_fst)
    ((measurable_llr P.snd ν).comp measurable_snd) (measurable_llr P (μ.prod ν)) (by
      filter_upwards [hl, llr_joint_eq_add hc hs] with z hz hz'
      simp only [hz, hz', Function.comp_apply, sub_add_cancel])
  obtain ⟨ht, hi⟩ := llr_parts hp
  rw [hi, add_comm (klDiv _ _), add_assoc, add_assoc, add_assoc, add_assoc, add_assoc,
    ENNReal.add_right_inj ht] at he
  rw [extendedDiffEntropy_eq_expectation hf] at hx
  rw [extendedDiffEntropy_eq_expectation hs] at hy
  rw [extendedDiffEntropy_eq_expectation h] at hj
  refine deficit ?_ hx hy hj hx' hy' hj'
  unfold Measure.fst Measure.snd
  iterate 4 rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp only [add_assoc]
  exact he

/-- Taking the observation law as its own reference leaves the marginal
differential entropy minus the conditional one, including infinite information. -/
theorem measureMutualInfo_eq_sub_conditionalDiffEntropy {P : Measure (α × β)}
    [IsProbabilityMeasure P] {μ : Measure α} [SigmaFinite μ]
    (h : P ≪ μ.prod P.snd) {x j : EReal} (hx : extendedDiffEntropy P.fst μ = some x)
    (hj : conditionalDiffEntropy P μ = some j) (hx' : x ≠ ⊥) (hj' : j ≠ ⊤) :
    (measureMutualInfo P : EReal) = x - j := by
  have hs : extendedDiffEntropy P.snd P.snd = some 0 := by
    rw [extendedDiffEntropy_eq_expectation .rfl]
    have hz (f : ℝ → ℝ) (hf : f 0 = 0) :
        ∫⁻ z, ENNReal.ofReal (f (Real.log (P.snd.rnDeriv P.snd z).toReal)) ∂P.snd = 0 := by
      rw [← lintegral_zero (μ := P.snd)]
      apply lintegral_congr_ae
      filter_upwards [P.snd.rnDeriv_self] with z h using by simp [h, hf]
    simp only [hz Neg.neg neg_zero, hz (fun x => x) rfl, ENNReal.zero_ne_top,
      false_and,
      ↓reduceIte, EReal.coe_ennreal_zero, sub_zero]
  simpa only [add_zero] using measureMutualInfo_eq_entropy_deficit h hx hs hj hx'
    (by simp) hj'

end Cslib.Probability
