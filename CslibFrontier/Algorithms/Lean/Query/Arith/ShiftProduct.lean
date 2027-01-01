/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Arith.MatMul
import Mathlib.Tactic.Ring

/-!
# A column of a product of shifted matrices

[GolubVanLoan2013], P1.1.1, p. 13. Apply the rightmost factor first,
subtracting a shift only on the diagonal. No matrix products are needed.
-/

public section

namespace Cslib.Query

open Matrix

variable {S : Type} {n : ℕ} (A : Matrix (Fin n) (Fin n) S)

/-- Apply the product to a vector. The recursive result is the action of the suffix. -/
@[expose] def shiftProductMulVec [Zero S] (v : Fin n → S) :
    List S → FreeM (ArithQuery S) (Fin n → S)
  | [] => pure v
  | x :: xs => do
    let w ← shiftProductMulVec v xs
    FreeM.tabulate n fun i => do
      let d ← ArithQuery.doSub (A i i) x
      schoolbookDot n (fun j => if i = j then d else A i j) w

theorem eval_shiftProductMulVec [Ring S] (v : Fin n → S) (xs : List S) :
    (shiftProductMulVec A v xs).eval ArithQuery.honest =
      (xs.map fun x => A - x • (1 : Matrix (Fin n) (Fin n) S)).prod *ᵥ v := by
  induction xs with
  | nil => simp [shiftProductMulVec]
  | cons x xs ih =>
    rw [shiftProductMulVec, FreeM.eval_bind, ih, FreeM.eval_tabulate, List.map_cons,
      List.prod_cons, ← mulVec_mulVec]
    funext i
    rw [FreeM.eval_bind, FreeM.eval_lift, eval_schoolbookDot _ (fun _ _ => rfl) (fun _ _ => rfl)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j
      simp [ArithQuery.honest]
    · simp [h]

/-- At index zero in a positive dimension this gives the requested first column. -/
theorem eval_shiftProduct_column [Ring S] (j : Fin n) (xs : List S) :
    (shiftProductMulVec A (Pi.single j 1) xs).eval ArithQuery.honest =
      (xs.map fun x => A - x • (1 : Matrix (Fin n) (Fin n) S)).prod.col j := by
  rw [eval_shiftProductMulVec, mulVec_single_one]

theorem cost_shiftProductMulVec [Zero S] (oracle : {ι : Type} → ArithQuery S ι → ι)
    (a b : ℕ) (v : Fin n → S) (xs : List S) :
    (shiftProductMulVec A v xs).cost oracle (ArithQuery.weight a b) =
      xs.length * n ^ 2 * (a + b) := by
  induction xs with
  | nil => simp [shiftProductMulVec]
  | cons x xs ih =>
    rw [shiftProductMulVec, FreeM.cost_bind, ih, FreeM.cost_tabulate]
    simp only [FreeM.cost_bind, ArithQuery.doSub, FreeM.cost_lift, cost_schoolbookDot,
      ArithQuery.weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      List.length_cons]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one]
      ring

end Cslib.Query
