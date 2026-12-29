/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import CslibFrontier.Foundations.Data.Code.LinearWeight
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# The first weight moment and a bound on low-weight codewords

Surjective coordinate projections of a linear code have equal fibers. Counting the
nonzero coordinates of all words gives the first moment of the weight enumerator.
Evaluating the enumerator below one bounds the number of words of small weight.
-/

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- The ordinary weight enumerator is the homogeneous weight enumerator specialized at
`(1,X)`, with coefficients mapped into the reals. -/
noncomputable def weightEnumerator (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] : ℝ[X] :=
  MvPolynomial.eval₂ (Int.castRingHom ℝ[X]) ![1, X] (homWeightEnum C)

/-- The ordinary weight enumerator has a monomial for each codeword. -/
theorem weightEnumerator_eq_sum (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] :
    weightEnumerator C = ∑ c : C, X ^ vecHammingWeight c.val := by
  rw [weightEnumerator, homWeightEnum_eq_sum_monomials, MvPolynomial.eval₂_sum]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]

/-- The derivative of the weight enumerator at one is the sum of codeword weights. -/
theorem eval_one_derivative_weightEnumerator (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] :
    (weightEnumerator C).derivative.eval 1 = ∑ c : C, (vecHammingWeight c.val : ℝ) := by
  rw [weightEnumerator_eq_sum, derivative_sum, eval_finsetSum]
  simp [derivative_X_pow]

/-- The first weight moment of a code with no identically zero coordinate,
[Roth2006], Chapter 4, Problem 4.22(1), p. 126. Each coordinate projection
is onto the field because it is a nonzero linear functional. -/
theorem sum_vecHammingWeight_of_forall_coord_nonzero (C : Submodule F (Fin n → F))
    [Fintype C] (hC : ∀ i, ∃ c : C, c.val i ≠ 0) :
    ∑ c : C, vecHammingWeight c.val =
      n * (Fintype.card F - 1) * Fintype.card F ^ (Module.finrank F C - 1) := by
  classical
  let q := Fintype.card F
  let k := Module.finrank F C
  have hq : 0 < q := Fintype.card_pos
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [vecHammingWeight]
  have hk : 0 < k := by
    obtain ⟨c, hc⟩ := hC ⟨0, hn⟩
    have hc' : (c : C) ≠ 0 := fun h => hc (by rw [h]; rfl)
    let : Nontrivial C := nontrivial_of_ne c 0 hc'
    exact Module.finrank_pos
  have hcard : Fintype.card C = q ^ k := Module.card_eq_pow_finrank (K := F)
  have h := card_mul_sum_hammingNorm_of_fullSupport C hC
  rw [Fintype.card_fin] at h
  change q * (∑ c : C, vecHammingWeight c.val) = n * (q - 1) * Fintype.card C at h
  have hpow : q ^ k = q ^ (k - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hk)]
  rw [hcard, hpow, ← mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right hq ((mul_comm _ _).trans h)

/-- The derivative at one of a full-support linear code's weight enumerator is
`n * (q - 1) * q ^ (k - 1)`, [Roth2006], Chapter 4, Problem 4.22(1), p. 126. -/
theorem eval_one_derivative_weightEnumerator_of_forall_coord_nonzero
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    (hC : ∀ i, ∃ c : C, c.val i ≠ 0) :
    (weightEnumerator C).derivative.eval 1 =
      ((n * (Fintype.card F - 1) * Fintype.card F ^ (Module.finrank F C - 1) : ℕ) : ℝ) := by
  rw [eval_one_derivative_weightEnumerator, ← Nat.cast_sum,
    sum_vecHammingWeight_of_forall_coord_nonzero C hC]

/-- A positive evaluation at most one bounds the number of codewords of weight
at most `t`, [Roth2006], Chapter 4, Problem 4.22(2), p. 126. -/
theorem card_weight_le_div_weightEnumerator (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] (t : ℕ) {z : ℝ} (hz : z ∈ Set.Ioc 0 1) :
    (#{c : C | vecHammingWeight c.val ≤ t} : ℝ) ≤ (weightEnumerator C).eval z / z ^ t := by
  classical
  apply (le_div_iff₀ (pow_pos hz.1 t)).mpr
  rw [weightEnumerator_eq_sum, eval_finsetSum, card_filter]
  push_cast
  rw [sum_mul]
  refine sum_le_sum fun c _ => ?_
  by_cases hct : vecHammingWeight c.val ≤ t
  · simpa only [ite_eq_left hct, Nat.cast_one, one_mul, eval_pow, eval_X] using
      (pow_le_pow_of_le_one hz.1.le hz.2 hct)
  · simp only [ite_eq_right hct, zero_mul, eval_pow, eval_X]
    exact pow_nonneg hz.1.le _

/-- The infimum of the positive evaluation bounds also bounds the low-weight count. -/
theorem card_weight_le_sInf_weightEnumerator (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] (t : ℕ) :
    (#{c : C | vecHammingWeight c.val ≤ t} : ℝ) ≤
      sInf ((fun z : ℝ => (weightEnumerator C).eval z / z ^ t) '' Set.Ioc 0 1) := by
  refine le_csInf ((Set.nonempty_Ioc.mpr zero_lt_one).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact card_weight_le_div_weightEnumerator C t hz

private theorem eval_weightEnumeratorMoment (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] (t : ℕ) (z : ℝ) :
    (X * (weightEnumerator C).derivative - Polynomial.C (t : ℝ) * weightEnumerator C).eval z =
      ∑ c : C, ((vecHammingWeight c.val : ℝ) - t) * z ^ vecHammingWeight c.val := by
  rw [weightEnumerator_eq_sum, derivative_sum]
  simp only [eval_sub, eval_mul, eval_X, eval_C, eval_finsetSum, derivative_X_pow, eval_pow,
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  cases hw : vecHammingWeight c.val with
  | zero => simp
  | succ w =>
      rw [Nat.add_sub_cancel, pow_succ]
      ring

private theorem strictMonoOn_evalMoment_div (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] {t : ℕ} (ht : 0 < t) :
    StrictMonoOn (fun z : ℝ =>
      (X * (weightEnumerator C).derivative -
        Polynomial.C (t : ℝ) * weightEnumerator C).eval z / z ^ t) (Set.Ioi 0) := by
  classical
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  simp only [eval_weightEnumeratorMoment, div_eq_mul_inv, sum_mul]
  simp only [← div_eq_mul_inv]
  have hterm (z : ℝ) (hz : 0 < z) (w : ℕ) :
      ((w : ℝ) - t) * z ^ w / z ^ t =
        ((w : ℝ) - t) * z ^ ((w : ℤ) - t) := by
    rw [zpow_sub₀ hz.ne', zpow_natCast, zpow_natCast, mul_div_assoc]
  simp only [hterm x hx', hterm y hy']
  refine sum_lt_sum (fun c _ => ?_) ⟨0, mem_univ _, ?_⟩
  · let w := vecHammingWeight c.val
    by_cases hwt : t ≤ w
    · have he : 0 ≤ (w : ℤ) - t := sub_nonneg.mpr (by exact_mod_cast hwt)
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_left₀ he hx'.le hxy.le)
        (sub_nonneg.mpr (by exact_mod_cast hwt))
    · have he : 0 < -((w : ℤ) - t) := by omega
      have hp : 0 < x ^ (-((w : ℤ) - t)) := zpow_pos hx' _
      have hp' : 0 < y ^ (-((w : ℤ) - t)) := zpow_pos hy' _
      have hpow := zpow_le_zpow_left₀ he.le hx'.le hxy.le
      have hinv := (inv_le_inv₀ hp' hp).mpr hpow
      rw [← zpow_neg, ← zpow_neg, neg_neg] at hinv
      exact mul_le_mul_of_nonpos_left hinv (sub_nonpos.mpr (by exact_mod_cast (not_le.mp hwt).le))
  · have hwt : vecHammingWeight ((0 : C).val) = 0 := by
      exact (vecHammingWeight_eq_zero_iff _).mpr rfl
    simp only [hwt, Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast]
    exact mul_lt_mul_of_neg_left
      ((inv_lt_inv₀ (pow_pos hy' t) (pow_pos hx' t)).mpr (pow_lt_pow_left₀ hxy hx'.le ht.ne'))
      (neg_neg_of_pos (by exact_mod_cast ht))

private theorem isMinOn_div_weightEnumerator_of_evalMoment_eq_zero
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] {t : ℕ} (ht : 0 < t)
    {z : ℝ} (hz : 0 < z)
    (hroot : (X * (weightEnumerator C).derivative -
      Polynomial.C (t : ℝ) * weightEnumerator C).eval z = 0) :
    IsMinOn (fun x : ℝ => (weightEnumerator C).eval x / x ^ t) (Set.Ioc 0 1) z := by
  let W := weightEnumerator C
  let Q := X * W.derivative - Polynomial.C (t : ℝ) * W
  let f (x : ℝ) := W.eval x / x ^ t
  have hf (x : ℝ) (hx : 0 < x) : HasDerivAt f (Q.eval x / x ^ (t + 1)) x := by
    have h := (W.hasDerivAt x).div (hasDerivAt_pow t x) (pow_ne_zero _ hx.ne')
    refine h.congr_deriv ?_
    simp only [Q, eval_sub, eval_mul, eval_X, eval_C]
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp
  have hmono : StrictMonoOn (fun x : ℝ => Q.eval x / x ^ t) (Set.Ioi 0) :=
    strictMonoOn_evalMoment_div C ht
  have hQz : Q.eval z / z ^ t = 0 := by rw [show Q.eval z = 0 from hroot, zero_div]
  have hleft : AntitoneOn f (Set.Ioc 0 z) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 z)
      (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (interior_subset hx).1).hasDerivWithinAt) fun x hx => ?_
    have hx' : x ∈ Set.Ioc (0 : ℝ) z := interior_subset hx
    have h := hmono.monotoneOn hx'.1 hz hx'.2
    rw [hQz] at h
    have hQ := (div_le_iff₀ (pow_pos hx'.1 t)).mp h
    rw [zero_mul] at hQ
    exact div_nonpos_of_nonpos_of_nonneg hQ (pow_pos hx'.1 _).le
  have hright : MonotoneOn f (Set.Ici z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici z)
      (fun x hx => (hf x (hz.trans_le hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (hz.trans_le (interior_subset hx))).hasDerivWithinAt) fun x hx => ?_
    have hx' : z ≤ x := interior_subset hx
    have hpos := hz.trans_le hx'
    have h := hmono.monotoneOn hz hpos hx'
    rw [hQz] at h
    have hQ := (le_div_iff₀ (pow_pos hpos t)).mp h
    rw [zero_mul] at hQ
    exact div_nonneg hQ (pow_pos hpos _).le
  apply isMinOn_iff.mpr
  intro x hx
  rcases le_total x z with h | h
  · exact hleft ⟨hx.1, h⟩ ⟨hz, le_rfl⟩ h
  · exact hright (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h

/-- The polynomial `z W'(z) - t W(z)` has exactly one positive root when `t`
is positive and below the mean weight. The root is strictly between zero and
one, minimizes the evaluation bound, and gives the low-weight bound from Problem 4.22(4).
The mean-weight hypothesis follows from the full coordinate support condition
by Problem 4.22(1). -/
private theorem existsUnique_pos_root_weightEnumeratorMoment (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] {t : ℕ} (ht : 0 < t)
    (hmean : (t : ℝ) * Fintype.card C < (weightEnumerator C).derivative.eval 1) :
    let Q := X * (weightEnumerator C).derivative - Polynomial.C (t : ℝ) * weightEnumerator C
    ∃ z ∈ Set.Ioo (0 : ℝ) 1, Q.eval z = 0 ∧
      (∀ y > 0, Q.eval y = 0 → y = z) ∧
      IsMinOn (fun x : ℝ => (weightEnumerator C).eval x / x ^ t) (Set.Ioc 0 1) z ∧
      (#{c : C | vecHammingWeight c.val ≤ t} : ℝ) ≤ (weightEnumerator C).eval z / z ^ t := by
  classical
  let Q : ℝ[X] :=
    X * (weightEnumerator C).derivative - Polynomial.C (t : ℝ) * weightEnumerator C
  have hW0 : (weightEnumerator C).eval 0 = 1 := by
    rw [weightEnumerator_eq_sum, eval_finsetSum]
    simp only [eval_pow, eval_X, zero_pow_eq, vecHammingWeight_eq_zero_iff]
    rw [sum_eq_single 0]
    · simp
    · intro c _ hc
      have hc' : c.val ≠ 0 := fun h => hc (Subtype.ext h)
      simp [hc']
    · simp
  have hW1 : (weightEnumerator C).eval 1 = Fintype.card C := by
    simp [weightEnumerator_eq_sum, eval_finsetSum]
  have hQ0 : Q.eval 0 < 0 := by
    simp only [Q, eval_sub, eval_mul, eval_X, zero_mul, eval_C, hW0, mul_one, zero_sub]
    exact neg_neg_of_pos (by exact_mod_cast ht)
  have hQ1 : 0 < Q.eval 1 := by
    simp only [Q, eval_sub, eval_mul, eval_X, one_mul, eval_C, hW1]
    exact sub_pos.mpr hmean
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc zero_le_one Q.continuous.continuousOn
    ⟨hQ0.le, hQ1.le⟩
  change Q.eval z = 0 at hz0
  have hz' : 0 < z := lt_of_le_of_ne hz.1 fun h => hQ0.ne (h ▸ hz0)
  have hz1 : z < 1 := lt_of_le_of_ne hz.2 fun h => hQ1.ne' (h ▸ hz0)
  refine ⟨z, ⟨hz', hz1⟩, hz0, (fun y hy hy0 => ?_),
    isMinOn_div_weightEnumerator_of_evalMoment_eq_zero C ht hz' hz0,
    card_weight_le_div_weightEnumerator C t ⟨hz', hz1.le⟩⟩
  apply (strictMonoOn_evalMoment_div C ht).injOn hy hz'
  change Q.eval y / _ = Q.eval z / _
  rw [hy0, hz0, zero_div, zero_div]

/-- For a code with no identically zero coordinate, the weight moment polynomial has a
unique positive root in `(0,1)` for every positive threshold below `(1 - 1/q)n`.
This root minimizes the evaluation bound on the number of low-weight words,
[Roth2006], Chapter 4, Problem 4.22(3–4), p. 127. -/
theorem exists_weightEnumerator_lowWeight_root (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] (hC : ∀ i, ∃ c : C, c.val i ≠ 0) {t : ℕ}
    (ht : 0 < t) (ht' : (t : ℝ) < (1 - 1 / (Fintype.card F : ℝ)) * n) :
    let Q := X * (weightEnumerator C).derivative - Polynomial.C (t : ℝ) * weightEnumerator C
    ∃ z ∈ Set.Ioo (0 : ℝ) 1, Q.eval z = 0 ∧
      (∀ y > 0, Q.eval y = 0 → y = z) ∧
      IsMinOn (fun x : ℝ => (weightEnumerator C).eval x / x ^ t) (Set.Ioc 0 1) z ∧
      (#{c : C | vecHammingWeight c.val ≤ t} : ℝ) ≤ (weightEnumerator C).eval z / z ^ t := by
  refine existsUnique_pos_root_weightEnumeratorMoment C ht ?_
  let q := Fintype.card F
  let k := Module.finrank F C
  have hn : 0 < n := by
    by_contra! h
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h
    simp only [hn0, Nat.cast_zero, mul_zero] at ht'
    exact (not_lt_of_ge (Nat.cast_nonneg _)) ht'
  obtain ⟨c, hc⟩ := hC ⟨0, hn⟩
  let : Nontrivial C := nontrivial_of_ne c 0 (fun h => hc (by rw [h]; rfl))
  have hk : 0 < k := Module.finrank_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hpow : (q : ℝ) ^ k = q ^ (k - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hk)]
  have hcard : (Fintype.card C : ℝ) = (q : ℝ) ^ k := by
    exact_mod_cast (Module.card_eq_pow_finrank (K := F) (V := C))
  have hs := eval_one_derivative_weightEnumerator_of_forall_coord_nonzero C hC
  change _ = ((n * (q - 1) * q ^ (k - 1) : ℕ) : ℝ) at hs
  push_cast [Nat.cast_sub hq1] at hs
  rw [hs, hcard, hpow]
  rw [show (1 - 1 / (q : ℝ)) * n = (n * ((q : ℝ) - 1)) / q by
    field_simp] at ht'
  have htq := (lt_div_iff₀ hq).mp ht'
  calc
    (t : ℝ) * ((q : ℝ) ^ (k - 1) * q) = (t * q) * q ^ (k - 1) := by ring
    _ < _ := mul_lt_mul_of_pos_right htq (pow_pos hq _)

end Cslib.Code.MacWilliamsGleason
