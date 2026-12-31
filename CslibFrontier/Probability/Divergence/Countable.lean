/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Divergence
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Divergence as a countable log-likelihood sum

The positive part may diverge even with nested supports. The negative part has mass
at most one, so splitting the sum gives a well-defined extended value in nats.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 21, (2.1).
-/

public section

namespace Cslib.Probability.PMF

open InformationTheory
open scoped ENNReal

variable {α : Type*}

private theorem klTerm_add_neg {u v : ℝ≥0∞} (hu : u ≠ ⊤) (hv : v ≠ ⊤)
    (hs : v = 0 → u = 0) :
    efDivTerm klFun ⊤ u v + ENNReal.ofReal (-(u.toReal * Real.log (u.toReal / v.toReal))) + u =
      ENNReal.ofReal (u.toReal * Real.log (u.toReal / v.toReal)) + v := by
  rcases eq_or_ne v 0 with rfl | h
  · simp [hs rfl]
  have hpos := ENNReal.toReal_pos h hv
  rw [efDivTerm_of_ne_zero _ _ h, ← ENNReal.ofReal_toReal hv]
  simp only [ENNReal.toReal_ofReal hpos.le]
  rw [← ENNReal.ofReal_mul hpos.le]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) hu, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (mul_nonneg hpos.le (klFun_nonneg (by positivity))),
    ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', klFun_apply]
  rw [mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ hpos.ne', mul_one]
  grind

/-- The negative log-likelihood contributions sum to at most one nat. This also holds
without support inclusion, with a zero negative contribution where the reference vanishes. -/
theorem tsum_neg_logRatio_le_one (p q : PMF α) :
    (∑' a, ENNReal.ofReal (-((p a).toReal * Real.log ((p a).toReal / (q a).toReal)))) ≤ 1 := by
  refine le_trans (tsum_le_tsum (g := q) fun a => ?_) q.tsum_coe.le
  rcases eq_or_ne (q a) 0 with hq | hq
  · simp [hq]
  by_cases h : 0 ≤ (p a).toReal * Real.log ((p a).toReal / (q a).toReal)
  · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h)]
    exact zero_le
  have he := klTerm_add_neg (p.apply_ne_top a) (q.apply_ne_top a) (fun h => (hq h).elim)
  rw [ENNReal.ofReal_eq_zero.mpr (not_le.mp h).le, zero_add] at he
  exact (le_add_right (le_add_left le_rfl)).trans he.le

/-- Countable divergence in nats, as the positive series minus the finite negative
series on nested supports and infinity otherwise. Zero data masses contribute zero. -/
theorem klDiv_toMeasure_eq_tsum [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (p q : PMF α) [Decidable (p.support ⊆ q.support)] :
    klDiv p.toMeasure q.toMeasure =
      if p.support ⊆ q.support then
        (∑' a, ENNReal.ofReal ((p a).toReal * Real.log ((p a).toReal / (q a).toReal))) -
        ∑' a, ENNReal.ofReal (-((p a).toReal * Real.log ((p a).toReal / (q a).toReal)))
      else ⊤ := by
  split
  · next hs =>
      have he := tsum_congr (L := .unconditional _) fun a =>
        klTerm_add_neg (p.apply_ne_top a) (q.apply_ne_top a)
          (fun h => by_contra fun hp => hs hp h)
      rw [tsum_add, tsum_add, tsum_add, p.tsum_coe, q.tsum_coe] at he
      rw [klDiv_toMeasure_eq_efDiv, efDiv_eq_tsum,
        ← (ENNReal.add_left_inj ENNReal.one_ne_top).mp he,
        ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top ENNReal.one_ne_top
          (tsum_neg_logRatio_le_one p q))]
  · next hs => exact klDiv_of_not_ac (mt toMeasure_absolutelyContinuous_iff.mp hs)

end Cslib.Probability.PMF
