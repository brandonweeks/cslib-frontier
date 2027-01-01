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
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Tridiagonal

/-!
# Vectorized tridiagonal matrix-vector update

[GolubVanLoan2013], §1.5, P1.5.1, printed p. 48. Store the subdiagonal,
diagonal and superdiagonal in that order. In zero-based indexing the first
entry of the superdiagonal is the book's `f(2)`. Three elementwise passes
use only the stored diagonals. Counts exclude indexing and data movement.
-/

public section

namespace Cslib.LinearAlgebra

open Cslib.Query ArithQuery

open Cslib.ForMathlib.Matrix

variable {F : Type} {n : ℕ}

/-- One multiplication and one addition per lane, with aligned input views. -/
private def updateLanes (a : Vector F n) (x y : Fin n → F) :
    FreeM (ArithQuery F) (Vector F n) := do
  let z ← FreeM.tabulate n fun i => do
    let t ← doMul (a.get i) (x i)
    doAdd (y i) t
  return Vector.ofFn z

variable (e : Vector F (n - 1)) (d : Vector F n) (f : Vector F (n - 1)) (x y : Vector F n)

/-- Compute y + Ax without padding either off-diagonal. Passes over the
superdiagonal and subdiagonal leave the last and first entries unchanged, respectively. -/
def tridiagonalGaxpy : FreeM (ArithQuery F) (Vector F n) := do
  let main ← updateLanes d x.get y.get
  let upper ← updateLanes f (fun i => x[i.val + 1]'(by omega))
    (fun i => main[i.val]'(by omega))
  let partialSum := fun i : Fin n =>
    if h : i.val + 1 < n then upper[i.val]'(by omega) else main[i.val]
  let lower ← updateLanes e (fun i => x[i.val]'(by omega))
    (fun i => partialSum ⟨i.val + 1, by omega⟩)
  return Vector.ofFn fun i =>
    if h : 0 < i.val then lower[i.val - 1]'(by omega) else partialSum i

/-- Each stored entry contributes one product and one addition. -/
theorem tridiagonalGaxpy_cost (o : {ι : Type} → ArithQuery F ι → ι) (a b : ℕ) :
    (tridiagonalGaxpy e d f x y).cost o (weight a b) =
      (n + (n - 1) + (n - 1)) * (a + b) := by
  simp only [tridiagonalGaxpy, updateLanes, FreeM.cost_bind, FreeM.cost_tabulate,
    doMul, doAdd, FreeM.cost_lift, weight, FreeM.cost_pure, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.add_zero, Nat.add_mul,
    Nat.add_comm b a, Nat.add_assoc]

/-- The compact update agrees with the dense matrix action. -/
theorem tridiagonalGaxpy_eq [Semiring F] :
    (tridiagonalGaxpy e d f x y).eval evalAddMul =
      Vector.ofFn (y.get + (tridiagonal (fun i => f[i]?.getD 0) (fun i => d[i]?.getD 0)
        (fun i => e[i]?.getD 0) n).mulVec x.get) := by
  have hx : x.get = fun i : Fin n => x[i.val]?.getD 0 := by
    funext i
    simp [Vector.get]
  simp only [tridiagonalGaxpy, updateLanes, FreeM.eval_bind, FreeM.eval_tabulate,
    doMul, doAdd, FreeM.eval_lift, evalAddMul, FreeM.eval_pure]
  apply congrArg Vector.ofFn
  funext i
  conv_rhs => rw [Pi.add_apply, hx, tridiagonal_mulVec _ _ _ (fun j => x[j]?.getD 0)]
  by_cases h : 0 < i.val
  · have hi : i.val - 1 < n - 1 := by omega
    have hj : i.val - 1 < n := by omega
    have he : i.val - 1 + 1 = i.val := by omega
    have he2 : i.val - 1 + 2 = i.val + 1 := by omega
    by_cases hu : i.val + 1 < n
    · have hf : i.val < n - 1 := by omega
      simp [Vector.get, h, hi, hj, he, he2, hu, hf, add_assoc]
    · simp [Vector.get, h, hi, hj, he, he2, hu, add_assoc]
  · by_cases hu : i.val + 1 < n
    · have hf : i.val < n - 1 := by omega
      simp [Vector.get, h, hu, hf, add_assoc]
    · simp [Vector.get, h, hu]

end Cslib.LinearAlgebra
