/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balancing an integer quadratic sum

For a fixed total, the sum of squared distances from a common center
is minimized by integer entries that differ by at most one.
-/

public section

namespace Cslib.ForMathlib

open Finset

/-- The squared distances from `v` attainable by `m` integers whose total is `s`. -/
def integerSquareCosts (m : ℕ) (s : ℤ) (v : ℝ) : Set ℝ :=
  {b | ∃ z : Fin m → ℤ, ∑ i, z i = s ∧ b = ∑ i, ((z i : ℝ) - v) ^ 2}

/-- A finite collection of integers with a given sum minimizes the quadratic cost
at a balanced vector. For total `m * c - t` and `t ≤ m`, exactly `t` entries can
be chosen to be `c - 1` and the others `c`, as in [Roth2006], Problem 4.26(1). -/
theorem isLeast_sum_sq_sub_of_sum_eq {m t : ℕ} (ht : t ≤ m) (c : ℤ) (v : ℝ) :
    IsLeast (integerSquareCosts m ((m : ℤ) * c - t) v)
      ((m : ℝ) * ((c : ℝ) - v) ^ 2 + 2 * (v - c) * (t : ℝ) + t) := by
  classical
  let target := (m : ℝ) * ((c : ℝ) - v) ^ 2 + 2 * (v - c) * (t : ℝ) + t
  have hsum (z : Fin m → ℤ) (hz : ∑ i, z i = (m : ℤ) * c - t) :
      ∑ i, ((c : ℝ) - (z i : ℝ)) = t := by
    have hcast : (∑ i, (z i : ℝ)) = (m : ℝ) * c - t := by
      have h := congrArg (fun a : ℤ => (a : ℝ)) hz
      push_cast at h
      exact h
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
    ring
  have hcost (z : Fin m → ℤ) (hz : ∑ i, z i = (m : ℤ) * c - t) :
      (∑ i, ((z i : ℝ) - v) ^ 2) - target =
        ∑ i, (((c : ℝ) - z i) ^ 2 - ((c : ℝ) - z i)) := by
    rw [sum_sub_distrib, hsum z hz]
    have h := hsum z hz
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    dsimp only [target]
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← sum_mul, ← mul_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination 2 * (v - (c : ℝ)) * h
  constructor
  · obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (by simpa using ht)
    let z (i : Fin m) : ℤ := c - if i ∈ J then 1 else 0
    have htotal : ∑ i, z i = (m : ℤ) * c - t := by
      simp only [z, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, hJ, nsmul_eq_mul, mul_one]
    refine ⟨z, htotal, ?_⟩
    have hzero (i : Fin m) : ((c : ℝ) - z i) ^ 2 - ((c : ℝ) - z i) = 0 := by
      by_cases hi : i ∈ J <;> simp [z, hi]
    have hc := hcost z htotal
    rw [sum_eq_zero fun i _ => hzero i] at hc
    exact (sub_eq_zero.mp hc).symm
  · rintro _ ⟨z, hz, rfl⟩
    apply sub_nonneg.mp
    rw [hcost z hz]
    refine sum_nonneg fun i _ => ?_
    have hδ : (c - z i) * (c - z i - 1) ≥ 0 := by
      rcases le_or_gt (c - z i) 0 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
      · exact mul_nonneg h.le (by omega)
    have hδ' : ((c : ℝ) - z i) * ((c : ℝ) - z i - 1) ≥ 0 := by exact_mod_cast hδ
    nlinarith

/-- The two adjacent minima in Roth's integer balancing problem differ by
`2(c-v)-1`, where `s=m*c-t` and `0≤t<m`. -/
theorem sub_isLeast_integerSquareCosts {m t : ℕ} (ht : t < m) (c : ℤ) (v : ℝ)
    {b b' : ℝ} (hb : IsLeast (integerSquareCosts m ((m : ℤ) * c - t) v) b)
    (hb' : IsLeast (integerSquareCosts m ((m : ℤ) * c - t - 1) v) b') :
    b - b' = 2 * ((c : ℝ) - v) - 1 := by
  have h' := isLeast_sum_sq_sub_of_sum_eq (Nat.succ_le_of_lt ht) c v
  simp only [Nat.cast_succ, sub_add_eq_sub_sub] at h'
  rw [hb.unique (isLeast_sum_sq_sub_of_sum_eq ht.le c v), hb'.unique h']
  ring

/-- The minimum quadratic cost is nonincreasing at the step from `s-1` to `s`
exactly when `s≤m*⌊v+1/2⌋`, [Roth2006], Problem 4.26(2), p. 129. -/
theorem isLeast_integerSquareCosts_le_pred_iff {m t : ℕ} (ht : t < m) (c : ℤ) (v : ℝ)
    {b b' : ℝ} (hb : IsLeast (integerSquareCosts m ((m : ℤ) * c - t) v) b)
    (hb' : IsLeast (integerSquareCosts m ((m : ℤ) * c - t - 1) v) b') :
    b ≤ b' ↔ (m : ℤ) * c - t ≤ (m : ℤ) * ⌊v + 1 / 2⌋ := by
  have hdiff := sub_isLeast_integerSquareCosts ht c v hb hb'
  have hc : b ≤ b' ↔ (c : ℝ) ≤ v + 1 / 2 := by constructor <;> intro h <;> linarith
  rw [hc, ← Int.le_floor]
  constructor
  · intro h
    exact (sub_le_self _ (by positivity)).trans
      (mul_le_mul_of_nonneg_left h (by positivity))
  · intro h
    by_contra! hlt
    have hm : (0 : ℤ) ≤ m := by positivity
    have hmul := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr hlt) hm
    have ht' : (t : ℤ) < m := by exact_mod_cast ht
    rw [mul_add, mul_one] at hmul
    omega

end Cslib.ForMathlib
