/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Arith.BulkOps
public import CslibFrontier.Algorithms.Lean.Query.Arith.MatMul
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-!
# Powers of a rank-one matrix

[GolubVanLoan2013], P1.1.3, p. 13. For positive exponent, contract the inner
vectors once, power that scalar by binary digits, then scale one vector before
forming the outer product. Arithmetic queries exclude digit extraction and storage.
-/

public section

namespace Cslib.Query

open Matrix ArithQuery

variable {S : Type} {n : ℕ} (x y : Fin n → S)

/-- Return the identity for exponent zero. For exponent k+1 only the scalar
power depends on the number of binary digits of k. -/
def rankOnePower [Zero S] [One S] : ℕ → FreeM (ArithQuery S) (Matrix (Fin n) (Fin n) S)
  | 0 => pure 1
  | k + 1 => do
    let t ← schoolbookDot n y x
    let p ← bulkPow 2 k.size t (fun _ : Fin 1 => k)
    let z ← FreeM.tabulate n fun j => doMul (p 0) (y j)
    FreeM.tabulateMatrix n n fun i j => doMul (x i) (z j)

/-- Exact correctness of the arithmetic program, including empty vectors. -/
theorem eval_rankOnePower [CommRing S] (k : ℕ) :
    (rankOnePower x y k).eval honest = (vecMulVec x y) ^ k := by
  cases k with
  | zero => simp [rankOnePower]
  | succ k =>
    have he : (vecMulVec x y) ^ (k + 1) = vecMulVec x ((y ⬝ᵥ x) ^ k • y) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ _ (k + 1), ih, vecMulVec_smul, Matrix.smul_mul,
          vecMulVec_mul_vecMulVec, pow_succ, mul_smul, vecMulVec_smul, vecMulVec_smul,
          vecMulVec_smul]
    rw [he, rankOnePower, FreeM.eval_bind, eval_schoolbookDot honest (fun _ _ => rfl)
      (fun _ _ => rfl), FreeM.eval_bind, eval_bulkPow (by decide : 0 < 2) _ _
      (fun _ => Nat.lt_size_self k), FreeM.eval_bind, FreeM.eval_tabulate,
      FreeM.eval_tabulateMatrix]
    ext i j
    simp only [Matrix.of_apply, doMul, FreeM.eval_lift, honest, vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul, dotProduct]

variable (oracle : {ι : Type} → ArithQuery S ι → ι)

/-- Exact weighted costs. Binary powering takes three multiplication queries per digit. -/
theorem cost_rankOnePower [Zero S] [One S] (a b k : ℕ) :
    (rankOnePower x y k).cost oracle (weight a b) =
      if k = 0 then 0 else (n - 1) * a + (n ^ 2 + 2 * n + 3 * (k - 1).size) * b := by
  cases k with
  | zero => simp [rankOnePower]
  | succ k =>
    simp only [rankOnePower, FreeM.cost_bind, cost_schoolbookDot, cost_bulkPow,
      FreeM.cost_tabulate, FreeM.cost_tabulateMatrix, doMul, FreeM.cost_lift,
      weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    ring

/-- A quadratic unit-cost bound whenever the scalar exponent fits in n² bits. -/
theorem cost_rankOnePower_le [Zero S] [One S] (k : ℕ) (hk : (k - 1).size ≤ n ^ 2) :
    (rankOnePower x y k).cost oracle (weight 1 1) ≤ 7 * n ^ 2 := by
  rw [cost_rankOnePower]
  split
  · exact Nat.zero_le _
  · rw [mul_one, mul_one]
    have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
    omega

end Cslib.Query
