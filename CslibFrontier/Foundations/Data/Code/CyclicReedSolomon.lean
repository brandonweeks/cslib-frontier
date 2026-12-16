/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.CyclicSyndromes
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ReedSolomonDual
import Mathlib.LinearAlgebra.Lagrange

/-!
# Reed–Solomon codes on roots of unity

At all `n` distinct roots of `X ^ n - 1`, the dual evaluation weights are the evaluation
points divided by `n`. Thus the ordinary Reed–Solomon code of dimension `n - r` is cut out by
the power checks with exponents `1, …, r`. This works over any field containing these roots.

For a primitive root `α`, a generator vanishing at `α, …, α ^ r` gives words in that evaluation
code. The same permutation must be used for the coefficients and the evaluation points.
-/

public section

namespace Cslib.Code

open Finset Polynomial Lagrange BerlekampMasseyBCHForney

variable {F : Type*} [Field F] {n r : ℕ} {x : Fin n → F}

private theorem prod_sub_mul_eq_of_pow_eq_one (hinj : Function.Injective x)
    (hx : ∀ i, x i ^ n = 1) (i : Fin n) :
    (∏ j ∈ univ.erase i, (x i - x j)) * x i = (n : F) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have nodal_eq : nodal univ x = X ^ n - 1 := by
    apply eq_of_degree_le_of_eval_index_eq univ hinj.injOn
    · exact degree_nodal.le
    · rw [degree_nodal, card_univ, Fintype.card_fin, ← C_1 (R := F), degree_X_pow_sub_C hn]
    · exact nodal_monic.trans (monic_X_pow_sub_one hn.ne').symm
    · intro j hj
      rw [eval_nodal_at_node hj, eval_sub, eval_pow, eval_X, hx, eval_one, sub_self]
  rw [← eval_nodal, ← eval_nodal_derivative_eval_node_eq (mem_univ i), nodal_eq,
    derivative_sub, derivative_one, sub_zero, derivative_X_pow, eval_mul, eval_C, eval_pow,
    eval_X, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn, hx, mul_one]

/-- On the full set of roots of unity, dimension `n - r` is characterized by the first `r`
positive power checks. The common derivative factor is nonzero by distinctness of the roots. -/
theorem mem_reedSolomon_iff_syndromes_of_pow_eq_one (hinj : Function.Injective x)
    (hx : ∀ i, x i ^ n = 1) (hr : r ≤ n) (c : Fin n → F) :
    c ∈ reedSolomon x (n - r) ↔ ∀ j < r, ∑ i, c i * x i ^ (1 + j) = 0 := by
  refine (LinearCodeIOPP.mem_reedSolomon_iff_orthog (Nat.sub_le n r) hinj c).trans ?_
  simp only [Nat.sub_sub_self hr, Fin.forall_iff]
  have hprod (i : Fin n) : (∏ j ∈ univ.erase i, (x i - x j)) ≠ 0 := by
    exact prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (hinj.ne (mem_erase.mp hj).1.symm)
  have hw (i : Fin n) : (n : F) * (∏ j ∈ univ.erase i, (x i - x j))⁻¹ = x i := by
    rw [← prod_sub_mul_eq_of_pow_eq_one hinj hx i, mul_comm _ (x i),
      mul_inv_cancel_right₀ (hprod i)]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have hn : (n : F) ≠ 0 := by
    let i : Fin n := ⟨j, hj.trans_le hr⟩
    intro h
    have hz := hw i
    rw [h, zero_mul] at hz
    have hpow := hx i
    rw [← hz, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  rw [← mul_eq_zero_iff_left hn, Finset.mul_sum]
  apply iff_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, mul_left_comm (n : F), hw, mul_assoc, pow_add, pow_one]

/-- Generator roots starting at exponent one give membership in the evaluation code on the
full orbit of a primitive root, in any common ordering of symbols and points. -/
theorem mem_reedSolomon_of_mem_cyclicCodeOfGen {α : F} (hα : IsPrimitiveRootOfOrder α n)
    (order : Equiv.Perm (Fin n)) (hr : r ≤ n) {g : F[X]}
    (roots : ∀ j < r, eval (α ^ (1 + j)) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n g) :
    (fun i => c (order i)) ∈ reedSolomon (fun i => α ^ (order i).val) (n - r) := by
  apply (mem_reedSolomon_iff_syndromes_of_pow_eq_one
    ((hα.injective_pow_fin le_rfl).comp order.injective) _ hr _).mpr
  · intro j hj
    exact syndrome_eq_zero_of_mem_cyclicCodeOfGen (RingHom.id F) order
      (α := α) (r := 1 + j) (by rw [eval₂_id]; exact roots j hj) hc
  · intro i
    rw [Function.comp_apply, ← pow_mul, Nat.mul_comm, pow_mul, hα.pow_eq_one, one_pow]

end Cslib.Code
