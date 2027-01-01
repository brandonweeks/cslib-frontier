/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Arith.MatMul
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Tactic.Ring

/-!
# Evaluating a triple sum by dense products

Golub and Van Loan (2013), P1.1.6, p. 14. Two pairs share both indices,
so form their entrywise products before contracting from right to left.
-/

public section

namespace Cslib.Query

open scoped Matrix

variable {S : Type} {m n : ℕ}

/-- Multiply corresponding entries, with one query per pair of indices. -/
@[expose] def hadamardQuery (A B : Matrix (Fin m) (Fin n) S) :
    FreeM (ArithQuery S) (Matrix (Fin m) (Fin n) S) :=
  FreeM.tabulateMatrix m n fun i j => ArithQuery.doMul (A i j) (B i j)

theorem eval_hadamardQuery [Mul S] (oracle : {ι : Type} → ArithQuery S ι → ι)
    (hmul : ∀ a b, oracle (.mul a b) = a * b) (A B : Matrix (Fin m) (Fin n) S) :
    (hadamardQuery A B).eval oracle = A ⊙ B := by
  rw [hadamardQuery, FreeM.eval_tabulateMatrix]
  ext i j
  simp only [Matrix.of_apply, ArithQuery.doMul, FreeM.eval_lift, hmul, Matrix.hadamard_apply]

theorem cost_hadamardQuery (oracle : {ι : Type} → ArithQuery S ι → ι)
    (a b : ℕ) (A B : Matrix (Fin m) (Fin n) S) :
    (hadamardQuery A B).cost oracle (ArithQuery.weight a b) = m * n * b := by
  simp only [hadamardQuery, FreeM.cost_tabulateMatrix, ArithQuery.doMul, FreeM.cost_lift,
    ArithQuery.weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_assoc]

variable (E F G H : Matrix (Fin n) (Fin n) S)

/-- The three contracted indices occur in the chain (E ⊙ F)ᵀ Gᵀ (H ⊙ F) G. -/
@[expose] def tripleContraction [Zero S] :
    FreeM (ArithQuery S) (Matrix (Fin n) (Fin n) S) := do
  let R ← hadamardQuery H F
  let U ← schoolbookMatMul n n n R G
  let V ← schoolbookMatMul n n n Gᵀ U
  let L ← hadamardQuery E F
  schoolbookMatMul n n n Lᵀ V

theorem eval_tripleContraction [Semiring S] (oracle : {ι : Type} → ArithQuery S ι → ι)
    (hadd : ∀ a b, oracle (.add a b) = a + b) (hmul : ∀ a b, oracle (.mul a b) = a * b)
    (i j : Fin n) :
    (tripleContraction E F G H).eval oracle i j =
      ∑ r, ∑ s, ∑ t, E r i * F r i * G s r * H s t * F s t * G t j := by
  simp only [tripleContraction, FreeM.eval_bind, eval_hadamardQuery oracle hmul,
    eval_schoolbookMatMul oracle hadd hmul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.hadamard_apply, Finset.mul_sum, mul_assoc]

theorem cost_tripleContraction [Zero S] (oracle : {ι : Type} → ArithQuery S ι → ι)
    (a b : ℕ) :
    (tripleContraction E F G H).cost oracle (ArithQuery.weight a b) =
      2 * n ^ 2 * b + 3 * n ^ 2 * (n * b + (n - 1) * a) := by
  simp only [tripleContraction, FreeM.cost_bind, cost_hadamardQuery, cost_schoolbookMatMul]
  ring

theorem cost_tripleContraction_le [Zero S] (oracle : {ι : Type} → ArithQuery S ι → ι) :
    (tripleContraction E F G H).cost oracle (ArithQuery.weight 1 1) ≤ 6 * n ^ 3 := by
  rw [cost_tripleContraction]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one]
    ring_nf
    omega

end Cslib.Query
