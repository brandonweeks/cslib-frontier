/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ChienSearch
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.RoosBCHBounds
public import Mathlib.InformationTheory.Hamming

/-!
# From cyclic generator roots to syndrome decoding

The coefficient of degree `order i` is transmitted at position `i`. Evaluating a multiple of
the generator at a root yields a zero syndrome in this order, even when the roots live in an
extension field. Consecutive roots give exactly the checks required by the Forney decoder.

The locator order may exceed the word length. This allows decoding a shortened code directly
when the omitted coordinates are the high zero coefficients.
-/

public section

namespace Cslib.Code.BerlekampMasseyBCHForney

open Polynomial

variable {F E : Type*} [Field F] [Field E] {n N b t : ℕ} {α : E}

/-- The first `n` powers of a primitive root of order at least `n` are distinct. -/
theorem IsPrimitiveRootOfOrder.injective_pow_fin (hα : IsPrimitiveRootOfOrder α N)
    (hn : n ≤ N) : Function.Injective (fun i : Fin n => α ^ i.val) := by
  intro i j h
  have he := (hα.pow_eq_iff (by have := i.isLt; omega) i.val j.val).mp h
  rw [Nat.mod_eq_of_lt (i.isLt.trans_le hn), Nat.mod_eq_of_lt (j.isLt.trans_le hn)] at he
  exact Fin.ext he

/-- When the locator period is the size of the multiplicative group, every nonzero
field element occurs in the first period. -/
theorem IsPrimitiveRootOfOrder.exists_pow [Fintype E] (hα : IsPrimitiveRootOfOrder α N)
    (hcard : Fintype.card E = N + 1) {x : E} (hx : x ≠ 0) :
    ∃ i : Fin N, α ^ i.val = x := by
  classical
  let f : Fin N → Eˣ := fun i => Units.mk0 (α ^ i.val)
    (pow_ne_zero _ (hα.ne_zero (Nat.zero_lt_of_lt i.isLt)))
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨fun i j h => hα.injective_pow_fin le_rfl (congrArg Units.val h), ?_⟩
    rw [Fintype.card_fin, Fintype.card_units, hcard, Nat.add_sub_cancel]
  obtain ⟨i, hi⟩ := bij.surjective (Units.mk0 x hx)
  exact ⟨i, congrArg Units.val hi⟩

/-- Every power used as a locator has period dividing the order of the root. -/
theorem IsPrimitiveRootOfOrder.pow_pow_eq_one (hα : IsPrimitiveRootOfOrder α N) (j : ℕ) :
    (α ^ j) ^ N = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hα.pow_eq_one, one_pow]

/-- Inverting a power in the first period complements its exponent. -/
theorem IsPrimitiveRootOfOrder.inv_pow (hα : IsPrimitiveRootOfOrder α N) {j : ℕ} (hj : j ≤ N) :
    (α ^ j)⁻¹ = α ^ (N - j) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, Nat.add_sub_of_le hj, hα.pow_eq_one]

/-- In descending coefficient order, Chien search tests successive positive powers
starting at `α`, including the last point `α ^ N = 1`. -/
theorem IsPrimitiveRootOfOrder.inv_pow_rev (hα : IsPrimitiveRootOfOrder α N) (i : Fin N) :
    (α ^ i.rev.val)⁻¹ = α ^ (i.val + 1) := by
  rw [hα.inv_pow i.rev.isLt.le, Fin.val_rev, Nat.sub_sub_self i.isLt]

/-- Evaluating the coefficients at a power of the root gives the same syndrome as
weighting the symbols in any common permutation of the word and its evaluation points. -/
theorem sum_pow_eq_syndrome (order : Equiv.Perm (Fin n)) (c : Fin n → E) (α : E) (r : ℕ) :
    ∑ i, c i * (α ^ r) ^ i.val = ∑ i, c (order i) * (α ^ (order i).val) ^ r := by
  conv_lhs => rw [← Equiv.sum_comp order]
  simp only [← pow_mul, Nat.mul_comm r]

/-- A root of a generator yields a vanishing syndrome in any coordinate order. -/
theorem syndrome_eq_zero_of_mem_cyclicCodeOfGen (ι : F →+* E) (order : Equiv.Perm (Fin n))
    {g : F[X]} {r : ℕ} (root : eval₂ ι (α ^ r) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n g) :
    ∑ i, ι (c (order i)) * (α ^ (order i).val) ^ r = 0 := by
  have hz := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι _ ((mem_cyclicCodeOfGen_iff g c).mp hc) root
  simp only [wordToPolyF, eval₂_finsetSum, eval₂_monomial] at hz
  exact (sum_pow_eq_syndrome order (ι ∘ c) α r).symm.trans hz

/-- Consecutive generator roots give the alternant checks, including over an extension field. -/
theorem isAlternantBCHWord_of_mem_cyclicCodeOfGen (ι : F →+* E) (order : Equiv.Perm (Fin n))
    {g : F[X]} (roots : ∀ j < 2 * t, eval₂ ι (α ^ (b + j)) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n g) :
    IsAlternantBCHWord (fun i => α ^ (order i).val) b t (fun i => ι (c (order i))) :=
  fun j => syndrome_eq_zero_of_mem_cyclicCodeOfGen ι order (roots j.val j.isLt) hc

/-- The cyclic weight of the error vector counts the changed symbols. -/
theorem cyclicWordWeight_sub [DecidableEq E] (rx c : Fin n → E) :
    cyclicWordWeight (rx - c) = hammingDist rx c := by
  simp only [cyclicWordWeight, Pi.sub_apply, sub_ne_zero, hammingDist]

/-- The BCH weight bound controls the minimum distance of the whole cyclic code.
The difference of two distinct codewords is a nonzero word in the same code. -/
theorem bch_cyclic_minDist_bound [DecidableEq F] (ι : F →+* E)
    (hα : IsPrimitiveRootOfOrder α n) (g : F[X]) (b c δ : ℕ) (hcop : Nat.Coprime c n)
    (roots : ∀ i < δ - 1, eval₂ ι (α ^ (b + i * c)) g = 0) :
    (δ : ℕ∞) ≤ minDist (cyclicCodeOfGen n g : Set (Fin n → F)) := by
  refine le_minDist_iff.mpr fun x hx y hy hxy => ?_
  rw [Nat.cast_le]
  by_cases hδ : 2 ≤ δ
  · obtain ⟨i, _⟩ := Function.ne_iff.mp hxy
    rw [← cyclicWordWeight_sub]
    exact bch_cyclic_minWeight_bound ι (Nat.zero_lt_of_lt i.isLt) hα g b c δ hδ hcop roots
      ((cyclicCodeOfGen n g).sub_mem hx hy) (sub_ne_zero.mpr hxy)
  exact (show δ ≤ 1 by omega).trans (hammingDist_pos.mpr hxy)

/-- Recover an alternant word from a received word within the correction radius. -/
theorem bmForneyDecode_eq_of_hammingDist_le [DecidableEq E] {loc : Fin n → E}
    (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc) {c rx : Fin n → E}
    (hc : IsAlternantBCHWord loc b t c) (h : hammingDist rx c ≤ t) :
    bmForneyDecode loc b t rx = c := by
  rw [← cyclicWordWeight_sub] at h
  simpa only [add_sub_cancel] using bmForneyDecode_eq_of_weight_le _ hne hinj b t hc h

/-- When symbols are transmitted highest coefficient first on the full orbit, Chien
search can enumerate successive positive powers directly. The reported length is exactly
the number of mismatches, including errors in the parity symbols. -/
theorem boundedBerlekampMassey_chienSearch_rev [DecidableEq F] {α : F}
    (hα : IsPrimitiveRootOfOrder α n)
    {c rx : Fin n → F} (hc : IsAlternantBCHWord (fun i => α ^ i.rev.val) b t c)
    (h : hammingDist rx c ≤ t) :
    let bad := Finset.univ.filter fun i => rx i ≠ c i
    (boundedBerlekampMassey t (bchSyndromeSeq (fun i => α ^ i.rev.val) b (2 * t) rx)
      (2 * t)).map (fun r => (r.1, chienSearch (fun i : Fin n => α ^ (i.val + 1)) r.2)) =
      some (bad.card, bad) := by
  rw [← cyclicWordWeight_sub] at h
  have hn (i : Fin n) : α ^ i.rev.val ≠ 0 :=
    pow_ne_zero _ (hα.ne_zero (Nat.zero_lt_of_lt i.isLt))
  simpa only [id, hα.inv_pow_rev, cyclicWordWeight, Pi.sub_apply, sub_ne_zero] using
    boundedBerlekampMassey_chienSearch hn
      ((hα.injective_pow_fin le_rfl).comp Fin.revPerm.injective) id hc h

/-- Decode directly from generator divisibility and consecutive roots. Errors can occur at any
coordinates, and the received symbols may lie in the larger field. -/
theorem bmForneyDecode_eq_of_mem_cyclicCodeOfGen [DecidableEq E]
    (ι : F →+* E) (order : Equiv.Perm (Fin n)) (hα : IsPrimitiveRootOfOrder α N)
    (hn : n ≤ N) {g : F[X]} (roots : ∀ j < 2 * t, eval₂ ι (α ^ (b + j)) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n g) {rx : Fin n → E}
    (h : hammingDist rx (fun i => ι (c (order i))) ≤ t) :
    bmForneyDecode (fun i => α ^ (order i).val) b t rx = fun i => ι (c (order i)) :=
  bmForneyDecode_eq_of_hammingDist_le
    (fun i => pow_ne_zero _ (hα.ne_zero (by have := i.isLt; omega)))
    ((hα.injective_pow_fin hn).comp order.injective)
    (isAlternantBCHWord_of_mem_cyclicCodeOfGen ι order roots hc) h

end Cslib.Code.BerlekampMasseyBCHForney
