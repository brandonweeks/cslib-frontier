/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counted dot products

[GolubVanLoan2013], §1.1.5, Algorithm 1.1.1, p. 4. The fold counts scalar
arithmetic including the first addition to zero, without charging for indexing.
-/

public section

namespace Cslib.LinearAlgebra

/-- A computed value and the scalar arithmetic used to obtain it. -/
structure FlopCount (α : Type*) where
  /-- Output of the computation. -/
  value : α
  /-- Scalar multiplications. -/
  muls : ℕ
  /-- Scalar additions and subtractions together. -/
  adds : ℕ
  /-- Scalar divisions. -/
  divs : ℕ

variable {F : Type*} [Semiring F] {n : ℕ}

/-- Accumulate the first `k` products in index order, starting at `b`. -/
@[expose] def dotPrefix (a x : Fin n → F) (b : F) : (k : ℕ) → k ≤ n → FlopCount F
  | 0, _ => ⟨b, 0, 0, 0⟩
  | k + 1, h =>
    let d := dotPrefix a x b k (Nat.le_of_succ_le h)
    ⟨d.value + a ⟨k, h⟩ * x ⟨k, h⟩, d.muls + 1, d.adds + 1, d.divs⟩

/-- Each iteration adds one product to the accumulator. -/
theorem dotPrefix_eq (a x : Fin n → F) (b : F) (k : ℕ) (h : k ≤ n) :
    dotPrefix a x b k h = ⟨b + ∑ j : Fin k, a (j.castLE h) * x (j.castLE h), k, k, 0⟩ := by
  induction k with
  | zero => simp [dotPrefix]
  | succ k ih =>
    rw [dotPrefix, ih, Fin.sum_univ_castSucc, ← add_assoc]
    rfl

/-- Algorithm 1.1.1 starts the running sum at zero. -/
def dotProductCounted (a x : Fin n → F) : FlopCount F :=
  dotPrefix a x 0 n le_rfl

/-- Algorithm 1.1.1 computes the dot product in `n` multiplications and `n` additions. -/
theorem dotProductCounted_eq (a x : Fin n → F) :
    dotProductCounted a x = ⟨dotProduct a x, n, n, 0⟩ := by
  rw [dotProductCounted, dotPrefix_eq, zero_add]
  rfl

end Cslib.LinearAlgebra
