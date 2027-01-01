/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.VectorFold
public import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Shared column residuals for gaxpy LDLᵀ and Cholesky

The caller chooses the scalar query embedding and the previously computed row
or scaled row. Each active entry subtracts the products in increasing order.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Finset Query

variable {n : ℕ} {K : Type} {Q : Type → Type} (embed : FlopQuery K K → Q K)

private def subtractTerm (A : Matrix (Fin n) (Fin n) K) (i : Fin n) (v : Fin n → K)
    (r : K) (k : Fin n) : FreeM Q K := do
  let p ← FreeM.lift (embed (.arith (.mul (A i k) (v k))))
  FreeM.lift (embed (.arith (.sub r p)))

/-- Subtract a matrix-vector product from the active suffix of column j. -/
def gaxpyResiduals (A : Matrix (Fin n) (Fin n) K) (j : Fin n) (v : Fin n → K) :=
  FreeM.tabulate n fun i =>
    if j ≤ i then ((Iio j).sort (· ≤ ·)).foldlM (subtractTerm embed A i v) (A i j)
    else pure (A i j)

/-- Active residuals under a faithful arithmetic oracle. -/
theorem gaxpyResiduals_eval [Field K] (o : {ι : Type} → Q ι → ι)
    (ho : ∀ q, o (embed q) = FlopQuery.honest q)
    (A : Matrix (Fin n) (Fin n) K) (j : Fin n) (v : Fin n → K) (i : Fin n) (hi : j ≤ i) :
    (gaxpyResiduals embed A j v).eval o i = A i j - ∑ t ∈ Iio j, A i t * v t := by
  have step (l : List (Fin n)) (b : K) :
      (l.foldlM (subtractTerm embed A i v) b).eval o =
        b - (l.map fun k => A i k * v k).sum := by
    induction l generalizing b with
    | nil => simp
    | cons k l ih =>
      rw [List.foldlM_cons, FreeM.eval_bind, ih, List.map_cons, List.sum_cons, ← sub_sub]
      simp [subtractTerm, ho, FlopQuery.honest, ArithQuery.honest]
  simp only [gaxpyResiduals, FreeM.eval_tabulate, hi, ite_true, step]
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

/-- Each of the n−j active entries uses j products and j subtractions. -/
theorem gaxpyResiduals_cost (o : {ι : Type} → Q ι → ι) (w : {ι : Type} → Q ι → ℕ)
    (a m d : ℕ) (hw : ∀ q, w (embed q) = FlopQuery.weight a m d q)
    (A : Matrix (Fin n) (Fin n) K) (j : Fin n) (v : Fin n → K) :
    (gaxpyResiduals embed A j v).cost o w = (n - j.val) * (j.val * (a + m)) := by
  rw [gaxpyResiduals, FreeM.cost_tabulate]
  calc
    _ = ∑ i : Fin n, if j ≤ i then j.val * (a + m) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      split
      · rw [FreeM.cost_foldlM o _ _ (a + m), length_sort, Fin.card_Iio, smul_eq_mul]
        intro r k
        simp [subtractTerm, hw, FlopQuery.weight, ArithQuery.weight, add_comm]
      · simp
    _ = _ := by
      rw [← sum_filter, show univ.filter (fun i => j ≤ i) = Ici j by ext; simp,
        sum_const, Fin.card_Ici, smul_eq_mul]

/-- Sum of the common residual cost, a per-entry price d and a per-column price s. -/
theorem gaxpyColumnCost_sum (a m d s : ℕ) (k : ℕ) (hk : k ≤ n) :
    6 * (∑ j ∈ range k, ((n - j) * (j * (a + m) + d) + s)) +
      (2 * k ^ 3 + k + 3 * n * k) * (a + m) + 3 * k ^ 2 * d =
      (3 * n * k ^ 2 + 3 * k ^ 2) * (a + m) + (6 * n * k + 3 * k) * d + 6 * k * s := by
  induction k with
  | zero => simp
  | succ k ih =>
    specialize ih (Nat.le_of_succ_le hk)
    have he := congrArg (fun r => 6 * r * (k * (a + m) + d)) (Nat.sub_add_cancel
      (Nat.le_of_succ_le hk))
    rw [sum_range_succ]
    ring_nf at he ih ⊢
    omega

end Cslib.LinearAlgebra
