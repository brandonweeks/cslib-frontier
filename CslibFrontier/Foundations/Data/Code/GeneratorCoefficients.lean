/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Coefficients of monic generator polynomials

There are two common ways to supply the taps for a systematic cyclic encoder.

* A table in increasing coefficient order omits the leading one. It suffices to check that
  the resulting monic polynomial vanishes at all prescribed distinct roots.
* A generator built one factor at a time can be stored in descending coefficient order.
  Multiplication by a new linear factor updates each entry from itself and its predecessor.
  Reflecting the polynomial turns this into the same shifted update used for locators.

Both descriptions use Mathlib's `Lagrange.nodal` for the product of the root factors.
-/

public section

namespace Cslib.Code.SystematicCyclic

open Polynomial Finset Lagrange BerlekampMasseyBCHForney

variable {F : Type*} [Field F] {r : ℕ}

/-- Appending a leading one to the low coefficients of a monic polynomial recovers it. -/
theorem X_pow_add_wordToPolyF_coeff {g : F[X]} (hg : g.Monic) (hd : g.degree = r) :
    X ^ r + wordToPolyF (fun i : Fin r => g.coeff i) = g := by
  ext i
  rw [coeff_add, coeff_X_pow, wordToPolyF_coeff]
  rcases lt_trichotomy i r with h | rfl | h
  · rw [ite_eq_right h.ne, dite_eq_left h, zero_add]
  · rw [ite_eq_left rfl, dite_eq_right (lt_irrefl _), add_zero]
    exact (natDegree_eq_of_degree_eq_some hd ▸ hg.coeff_natDegree).symm
  · rw [ite_eq_right h.ne', dite_eq_right h.not_gt, zero_add,
      coeff_eq_zero_of_natDegree_lt ((natDegree_eq_of_degree_eq_some hd).trans_lt h)]

/-- A monic polynomial of degree equal to the number of distinct nodes is their nodal
polynomial as soon as it vanishes at every node. -/
theorem eq_nodal_of_monic {ι : Type*} {s : Finset ι} {v : ι → F} {g : F[X]}
    (hinj : Set.InjOn v s) (hg : g.Monic) (hd : g.degree = s.card)
    (he : ∀ j ∈ s, eval (v j) g = 0) : g = nodal s v := by
  apply eq_of_degree_le_of_eval_index_eq s hinj hd.le (hd.trans degree_nodal.symm)
    (hg.trans nodal_monic.symm)
  intro j hj
  rw [he j hj, eval_nodal_at_node hj]

/-- A table of low coefficients is correct exactly when the monic polynomial it represents
vanishes at each of the prescribed distinct roots. The check uses field operations only. -/
theorem taps_eq_nodal_coeff_iff {ι : Type*} {s : Finset ι} {v : ι → F}
    (hinj : Set.InjOn v s) (hs : s.card = r) (taps : Fin r → F) :
    taps = (fun i : Fin r => (nodal s v).coeff i) ↔
      ∀ j ∈ s, v j ^ r + ∑ i, taps i * v j ^ i.val = 0 := by
  have hd : (nodal s v).degree = r := by rw [degree_nodal, hs]
  have he (j : ι) : eval (v j) (X ^ r + wordToPolyF taps) =
      v j ^ r + ∑ i, taps i * v j ^ i.val := by
    simp only [wordToPolyF, eval_add, eval_pow, eval_X, eval_finsetSum, eval_monomial]
  simp only [← he]
  constructor
  · rintro rfl j hj
    rw [X_pow_add_wordToPolyF_coeff nodal_monic hd, eval_nodal_at_node hj]
  intro h
  have small : (wordToPolyF taps).degree < (X ^ r : F[X]).degree := by
    rw [degree_X_pow, degree_lt_iff_coeff_zero]
    intro i hi
    rw [wordToPolyF_coeff, dite_eq_right hi.not_gt]
  have eq : X ^ r + wordToPolyF taps = nodal s v := by
    exact eq_nodal_of_monic hinj ((monic_X_pow r).add_of_left small)
      (by rw [degree_add_eq_left_of_degree_lt small, degree_X_pow, hs]) h
  ext i
  rw [← eq, coeff_add, coeff_X_pow, ite_eq_right i.isLt.ne, zero_add, wordToPolyF_coeff,
    dite_eq_left i.isLt]

/-- Appending a root to the generator multiplies its reflection by `1 - v r * X`.
The difference form gives the shifted update on the whole coefficient buffer, including
the leading one. The roots may repeat or be zero. -/
theorem reflect_nodal_range_succ {R : Type*} [CommRing R] [Nontrivial R] (v : ℕ → R) (r : ℕ) :
    reflect (r + 1) (nodal (range (r + 1)) v) =
      reflect r (nodal (range r) v) - C (v r) * (X * reflect r (nodal (range r) v)) := by
  have hd : (nodal (range r) v).natDegree ≤ r := by rw [natDegree_nodal, card_range]
  rw [range_add_one, nodal_insert_eq_nodal notMem_range_self, Nat.add_comm r 1,
    reflect_mul _ _ (natDegree_X_sub_C _).le hd, reflect_sub, reflect_one_X, reflect_C,
    pow_one, sub_mul, one_mul, mul_assoc]

/-- In descending order, adding root `v r` updates entry `j + 1` by adding the product of
entry `j` and the new root. The previous final entry is followed by an implicit zero.
The leading coefficient remains one by `Lagrange.nodal_monic`. -/
theorem coeff_nodal_range_succ [CharP F 2] (v : ℕ → F) {j : ℕ} (hj : j ≤ r) :
    (nodal (range (r + 1)) v).coeff (r - j) =
      (if j < r then (nodal (range r) v).coeff (r - (j + 1)) else 0) +
        (nodal (range r) v).coeff (r - j) * v r := by
  rw [range_add_one, nodal_insert_eq_nodal (notMem_range_self), CharTwo.sub_eq_add,
    add_mul, coeff_add, coeff_C_mul, mul_comm (v r)]
  congr 1
  rcases hj.eq_or_lt with rfl | h
  · rw [Nat.sub_self, coeff_X_mul_zero, ite_eq_right (lt_irrefl _)]
  rw [ite_eq_left h, show r - j = r - (j + 1) + 1 by omega, coeff_X_mul]

end Cslib.Code.SystematicCyclic
