/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.IntervalDP.Clients
public import CslibFrontier.Algorithms.Lean.Query.Arith.MatMul
public import CslibFrontier.Algorithms.LinearAlgebra.Gaxpy
import Mathlib.Tactic.Ring

/-!
# Parenthesizing three rectangular factors

Golub and Van Loan (2013), P1.1.4, p. 13. The interval recurrence counts multiplications.
The counted ijk kernel adds every product into an accumulator, whereas schoolbook queries
save the first addition of every nonempty dot product.
-/

public section

namespace Cslib.Query

open Algorithms.Lean.IntervalDP LinearAlgebra

variable {S : Type} {m n p q : ℕ}
  (oracle : {ι : Type} → ArithQuery S ι → ι)
  (A : Matrix (Fin m) (Fin n) S) (B : Matrix (Fin n) (Fin p) S) (C : Matrix (Fin p) (Fin q) S)

/-- Both query orders compute the same product under exact semiring operations. -/
theorem eval_schoolbook_assoc [Semiring S]
    (hadd : ∀ a b, oracle (.add a b) = a + b) (hmul : ∀ a b, oracle (.mul a b) = a * b) :
    (schoolbookMatMul m n p A B >>= fun D => schoolbookMatMul m p q D C).eval oracle =
    (schoolbookMatMul n p q B C >>= fun D => schoolbookMatMul m n q A D).eval oracle := by
  simp only [FreeM.eval_bind, eval_schoolbookMatMul oracle hadd hmul, Matrix.mul_assoc]

/-- Weighted costs for both associations, including truncated subtraction for empty dots. -/
theorem cost_schoolbook_assoc [Zero S] (a b : ℕ) :
    (schoolbookMatMul m n p A B >>= fun D => schoolbookMatMul m p q D C).cost oracle
      (ArithQuery.weight a b) =
        m * p * (n * b + (n - 1) * a) + m * q * (p * b + (p - 1) * a) ∧
    (schoolbookMatMul n p q B C >>= fun D => schoolbookMatMul m n q A D).cost oracle
      (ArithQuery.weight a b) =
        n * q * (p * b + (p - 1) * a) + m * q * (n * b + (n - 1) * a) := by
  simp only [FreeM.cost_bind, cost_schoolbookMatMul, and_self]

/-- The interval DP split charge counts multiplication queries exactly. -/
theorem cost_schoolbook_matrixChainWeight [Zero S] (d : ℕ → ℕ) (i k j : ℕ)
    (X : Matrix (Fin (d i)) (Fin (d k)) S) (Y : Matrix (Fin (d k)) (Fin (d j)) S) :
    (schoolbookMatMul _ _ _ X Y).cost oracle (ArithQuery.weight 0 1) =
      matrixChainWeight d i k j := by
  rw [cost_schoolbookMatMul, matrixChainWeight]
  ring

/-- At every split, accumulating into zero doubles the interval DP charge. -/
theorem ijkUpdate_matrixChainWeight [Semiring S] (o : {ι : Type} → FlopQuery S ι → ι)
    (d : ℕ → ℕ) (i k j : ℕ)
    (X : Matrix (Fin (d i)) (Fin (d k)) S) (Y : Matrix (Fin (d k)) (Fin (d j)) S) :
    let t := ijkUpdate X Y 0 (d i) le_rfl
    t.cost o (FlopQuery.weight 1 1 1) = 2 * matrixChainWeight d i k j := by
  simp only [ijkUpdate_cost, matrixChainWeight]
  ring

/-- Exact total flop counts, including the tie case. -/
theorem ijkUpdate_assoc_cost [Semiring S] (o : {ι : Type} → FlopQuery S ι → ι) :
    let ab := ijkUpdate A B 0 m le_rfl
    let abc := ijkUpdate (A * B) C 0 m le_rfl
    let bc := ijkUpdate B C 0 n le_rfl
    let ac := ijkUpdate A (B * C) 0 m le_rfl
    ab.cost o (FlopQuery.weight 1 1 1) + (abc.cost o (FlopQuery.weight 1 1 1)) =
      2 * (m * p * (n + q)) ∧
    bc.cost o (FlopQuery.weight 1 1 1) + (ac.cost o (FlopQuery.weight 1 1 1)) =
      2 * (n * q * (m + p)) := by
  simp only [ijkUpdate_cost]
  constructor <;> ring

/-- Strict preference for the left association under the update convention.
The product form avoids division even for zero dimensions. -/
theorem ijkUpdate_assoc_lt_iff [Semiring S] (o : {ι : Type} → FlopQuery S ι → ι) :
    let ab := ijkUpdate A B 0 m le_rfl
    let abc := ijkUpdate (A * B) C 0 m le_rfl
    let bc := ijkUpdate B C 0 n le_rfl
    let ac := ijkUpdate A (B * C) 0 m le_rfl
    ab.cost o (FlopQuery.weight 1 1 1) + (abc.cost o (FlopQuery.weight 1 1 1)) <
      bc.cost o (FlopQuery.weight 1 1 1) + (ac.cost o (FlopQuery.weight 1 1 1)) ↔
      m * p * (n + q) < n * q * (m + p) := by
  dsimp only
  rw [(ijkUpdate_assoc_cost A B C o).1, (ijkUpdate_assoc_cost A B C o).2]
  omega

end Cslib.Query
