/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Arith.MatMul
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Triangular matrix multiplication

Algorithm 1.2.1 of [GolubVanLoan2013], p. 16.
The arithmetic trace visits only i ≤ k ≤ j. Tabulation also copies lower entries.
-/

public section

namespace Cslib.Query

variable {S : Type} {n : ℕ}

/-- Update a scalar accumulator along a specified sequence of contracted indices. -/
@[expose] def indexedDotUpdate (x y : Fin n → S) :
    List (Fin n) → S → FreeM (ArithQuery S) S
  | [], c => pure c
  | k :: ks, c => do
    let p ← ArithQuery.doMul (x k) (y k)
    let d ← ArithQuery.doAdd c p
    indexedDotUpdate x y ks d

theorem eval_indexedDotUpdate [Ring S] (x y : Fin n → S) (ks : List (Fin n)) (c : S) :
    (indexedDotUpdate x y ks c).eval ArithQuery.honest =
      c + (ks.map fun i => x i * y i).sum := by
  induction ks generalizing c with
  | nil => simp [indexedDotUpdate]
  | cons k ks ih =>
    simp only [indexedDotUpdate, FreeM.eval_bind, ArithQuery.doMul, ArithQuery.doAdd,
      FreeM.eval_lift, ArithQuery.honest, ih, List.map_cons, List.sum_cons, add_assoc]

theorem cost_indexedDotUpdate (oracle : {ι : Type} → ArithQuery S ι → ι)
    (a b : ℕ) (x y : Fin n → S) (ks : List (Fin n)) (c : S) :
    (indexedDotUpdate x y ks c).cost oracle (ArithQuery.weight a b) = ks.length * (a + b) := by
  induction ks generalizing c with
  | nil => simp [indexedDotUpdate]
  | cons k ks ih =>
    simp only [indexedDotUpdate, FreeM.cost_bind, ArithQuery.doMul, ArithQuery.doAdd,
      FreeM.cost_lift, ih, ArithQuery.weight, List.length_cons]
    ring

variable (A B C : Matrix (Fin n) (Fin n) S)

/-- Row-major updates, with each inner dot restricted to the increasing closed interval. -/
@[expose] def triangularProductUpdate :
    FreeM (ArithQuery S) (Matrix (Fin n) (Fin n) S) :=
  FreeM.tabulateMatrix n n fun i j =>
    indexedDotUpdate (A i) (fun k => B k j) ((Finset.Icc i j).sort (· ≤ ·)) (C i j)

theorem eval_triangularProductUpdate [Ring S]
    (ha : A.IsUpperTriangular) (hb : B.IsUpperTriangular) :
    (triangularProductUpdate A B C).eval ArithQuery.honest = C + A * B := by
  rw [triangularProductUpdate, FreeM.eval_tabulateMatrix]
  ext i j
  rw [Matrix.of_apply, eval_indexedDotUpdate, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  simp only [Finset.mem_Icc] at hk
  by_cases h : k < i
  · rw [ha h, zero_mul]
  · rw [hb (show j < k by omega), mul_zero]

private theorem interval_count (n : ℕ) :
    6 * (∑ i : Fin n, ∑ j : Fin n, (j.val + 1 - i.val)) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
    simp_rw [show ∀ i : Fin n, (∑ j : Fin (n+1), (j.val + 1 - (i.val + 1))) =
        ∑ j : Fin n, (j.val + 1 - i.val) from fun i => by
      rw [Fin.sum_univ_succ]
      simp]
    have h (m : ℕ) : 2 * (∑ i : Fin m, (i.val + 1)) = m * (m + 1) := by
      induction m with
      | zero => simp
      | succ m hm =>
        rw [Fin.sum_univ_castSucc, mul_add]
        simp only [Fin.val_castSucc, Fin.val_last, hm]
        ring
    rw [mul_add, ih, show 6 = 3 * 2 by rfl, mul_assoc, h]
    ring

theorem cost_triangularProductUpdate (oracle : {ι : Type} → ArithQuery S ι → ι)
    (a b : ℕ) :
    (triangularProductUpdate A B C).cost oracle (ArithQuery.weight a b) =
      n * (n + 1) * (n + 2) / 6 * (a + b) := by
  simp only [triangularProductUpdate, FreeM.cost_tabulateMatrix, cost_indexedDotUpdate,
    Finset.length_sort, Fin.card_Icc, ← Finset.sum_mul]
  rw [← interval_count n, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]

end Cslib.Query
