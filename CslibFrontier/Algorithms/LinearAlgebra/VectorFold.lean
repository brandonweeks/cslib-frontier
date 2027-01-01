/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Algorithms.Lean.Query.Arith.Defs
public import Cslib.Algorithms.Lean.Query.FreeM
import Mathlib.Tactic.Ring
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counted dot products

[GolubVanLoan2013], §1.1.5, Algorithm 1.1.1, p. 4. The fold counts scalar
arithmetic including the first addition to zero, without charging for indexing.
-/

public section

namespace Cslib.Query

/-- Semiring interpretation for algorithms using only additions and products.
The unused subtraction branch returns zero. -/
@[expose] def ArithQuery.evalAddMul {F : Type} [Semiring F] {ι : Type} : ArithQuery F ι → ι
  | .add x y => x + y
  | .mul x y => x * y
  | .sub _ _ => 0

/-- Extend arithmetic queries by a primitive division. Inverting a pivot and
multiplying would charge two operations instead of one. -/
inductive FlopQuery (F : Type) : Type → Type where
  /-- An addition, subtraction or multiplication. -/
  | arith (q : ArithQuery F F) : FlopQuery F F
  /-- A division of the numerator by the denominator. -/
  | div (x y : F) : FlopQuery F F

namespace FlopQuery

variable {F : Type}

/-- Evaluate queries in the underlying arithmetic. -/
@[expose] def honest [Add F] [Sub F] [Mul F] [Div F] {ι : Type} : FlopQuery F ι → ι
  | .arith q => ArithQuery.honest q
  | .div x y => x / y

/-- Semiring interpretation for addition and product programs. The unused
division and subtraction branches return zero. -/
@[expose] def evalAddMul [Semiring F] {ι : Type} : FlopQuery F ι → ι
  | .arith q => ArithQuery.evalAddMul q
  | .div _ _ => 0

/-- Charge independent weights for additive operations, products and divisions. -/
@[expose] def weight (a m d : ℕ) {ι : Type} : FlopQuery F ι → ℕ
  | .arith q => ArithQuery.weight a m q
  | .div _ _ => d

end FlopQuery
end Cslib.Query

namespace Cslib.LinearAlgebra

open Query FlopQuery

variable {F : Type} {n : ℕ}

/-- Accumulate the first k products in index order starting at b. -/
@[expose] def dotPrefix (a x : Fin n → F) (b : F) : (k : ℕ) → k ≤ n → FreeM (FlopQuery F) F
  | 0, _ => pure b
  | k + 1, h => do
    let r ← dotPrefix a x b k (Nat.le_of_succ_le h)
    let p ← FreeM.lift (FlopQuery.arith (.mul (a ⟨k, h⟩) (x ⟨k, h⟩)))
    FreeM.lift (.arith (.add r p))

theorem dotPrefix_eq [Semiring F] (o : {ι : Type} → FlopQuery F ι → ι)
    (ha : ∀ x y, o (.arith (.add x y)) = x + y)
    (hm : ∀ x y, o (.arith (.mul x y)) = x * y) (a x : Fin n → F) (b : F)
    (k : ℕ) (h : k ≤ n) :
    (dotPrefix a x b k h).eval o = b + ∑ j : Fin k, a (j.castLE h) * x (j.castLE h) := by
  induction k with
  | zero => simp [dotPrefix]
  | succ k ih =>
    rw [dotPrefix, FreeM.eval_bind, ih, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_lift,
      ha, hm, Fin.sum_univ_castSucc, ← add_assoc]
    rfl

theorem dotPrefix_cost (o : {ι : Type} → FlopQuery F ι → ι) (c m d : ℕ)
    (a x : Fin n → F) (b : F) (k : ℕ) (h : k ≤ n) :
    (dotPrefix a x b k h).cost o (weight c m d) = k * (c + m) := by
  induction k with
  | zero => simp [dotPrefix]
  | succ k ih =>
    simp only [dotPrefix, FreeM.cost_bind, ih, FreeM.cost_lift, weight, ArithQuery.weight]
    ring

/-- Algorithm 1.1.1 starts the running sum at zero. -/
@[expose] def dotProductCounted [Zero F] (a x : Fin n → F) := dotPrefix a x 0 n le_rfl

theorem dotProductCounted_eq [Semiring F] (o : {ι : Type} → FlopQuery F ι → ι)
    (ha : ∀ x y, o (.arith (.add x y)) = x + y)
    (hm : ∀ x y, o (.arith (.mul x y)) = x * y) (a x : Fin n → F) :
    (dotProductCounted a x).eval o = dotProduct a x := by
  rw [dotProductCounted, dotPrefix_eq o ha hm, zero_add]
  rfl

theorem dotProductCounted_cost (o : {ι : Type} → FlopQuery F ι → ι) (c m d : ℕ)
    [Zero F] (a x : Fin n → F) :
    (dotProductCounted a x).cost o (weight c m d) = n * (c + m) :=
  dotPrefix_cost o c m d _ _ _ _ _

end Cslib.LinearAlgebra
