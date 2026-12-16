/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding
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

/-- Recover an alternant word from a received word within the correction radius. -/
theorem bmForneyDecode_eq_of_hammingDist_le [DecidableEq E] {loc : Fin n → E}
    (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc) {c rx : Fin n → E}
    (hc : IsAlternantBCHWord loc b t c) (h : hammingDist rx c ≤ t) :
    bmForneyDecode loc b t rx = c := by
  have he : cyclicWordWeight (rx - c) ≤ t := by
    simpa only [cyclicWordWeight, Pi.sub_apply, sub_ne_zero, hammingDist] using h
  simpa only [add_sub_cancel] using bmForneyDecode_eq_of_weight_le _ hne hinj b t hc he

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
