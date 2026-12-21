/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicDecoding
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.RoosBCHBounds
public import Mathlib.InformationTheory.Hamming

/-!
# Decoding polynomial codes with consecutive roots from a distance bound

The coefficient of degree `order i` is transmitted at position `i`. Evaluating a multiple of
the generator at a root yields a zero syndrome in this order, even when the roots live in an
extension field. Consecutive roots give exactly the checks required by the Forney decoder.

The polynomial need not divide `X ^ n - 1`. The locator order may exceed the word length,
which covers shortening by omitting high zero coefficients.

The Hamming interface imports analysis. The algebraic decoder in `CyclicDecoding` remains
independent of the real numbers.
-/

public section

namespace Cslib.Code.BerlekampMasseyBCHForney

open Polynomial

variable {F E : Type*} [Field F] [Field E] {n N b t : ℕ} {α : E}

/-- The cyclic weight of the error vector counts the changed symbols. -/
theorem cyclicWordWeight_sub {E : Type*} [AddGroup E] [DecidableEq E] (rx c : Fin n → E) :
    cyclicWordWeight (rx - c) = hammingDist rx c := by
  simp only [cyclicWordWeight, Pi.sub_apply, sub_ne_zero, hammingDist]

/-- Recover an alternant word from a received word within the correction radius. -/
theorem bmForneyDecode_eq_of_hammingDist_le [DecidableEq E] {loc : Fin n → E}
    (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc) {c rx : Fin n → E}
    (hc : IsAlternantBCHWord loc b t c) (h : hammingDist rx c ≤ t) :
    bmForneyDecode loc b t rx = c := by
  rw [← cyclicWordWeight_sub] at h
  simpa only [add_sub_cancel] using bmForneyDecode_eq_of_weight_le _ hne hinj b t hc h

/-- `bmForneyDecode_eq_of_mem_cyclicCodeOfGen` for a received word given by its Hamming distance
to the codeword and a root given by `IsPrimitiveRootOfOrder`. Errors can occur at any coordinates,
and the received symbols may lie in the larger field. -/
theorem bmForneyDecode_eq_of_mem_cyclicCodeOfGen_of_hammingDist_le [DecidableEq E]
    (ι : F →+* E) (order : Equiv.Perm (Fin n)) (hα : IsPrimitiveRootOfOrder α N)
    (hn : n ≤ N) {g : F[X]} (roots : ∀ j < 2 * t, eval₂ ι (α ^ (b + j)) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n g) {rx : Fin n → E}
    (h : hammingDist rx (fun i => ι (c (order i))) ≤ t) :
    bmForneyDecode (fun i => α ^ (order i).val) b t rx = fun i => ι (c (order i)) :=
  bmForneyDecode_eq_of_hammingDist_le
    (fun i => pow_ne_zero _ (hα.ne_zero (Nat.zero_lt_of_lt (i.isLt.trans_le hn))))
    ((hα.injective_pow_fin hn).comp order.injective)
    (isAlternantBCHWord_of_mem_cyclicCodeOfGen ι order roots hc) h

end Cslib.Code.BerlekampMasseyBCHForney
