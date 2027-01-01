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
import Mathlib.Tactic.Ring

/-!
# Low-rank correction to a power

[GolubVanLoan2013], P1.2.10, p. 21. Two sequences of matrix-vector products
give factors for the correction. Only the left sequence needs the update.
-/

public section

namespace Cslib.Query

open Matrix ArithQuery

variable {S : Type} {n : ℕ}

private def powers (step : (Fin n → S) → FreeM (ArithQuery S) (Fin n → S)) :
    (k : ℕ) → (Fin n → S) → FreeM (ArithQuery S) (Matrix (Fin n) (Fin k) S)
  | 0, _ => pure (Matrix.of fun _ i => Fin.elim0 i)
  | 1, x => pure (Matrix.of fun i _ => x i)
  | k + 2, x => do
    let y ← step x
    let T ← powers step (k + 1) y
    pure (Matrix.of fun i => Fin.cons (x i) (T i))

private theorem eval_powers [CommRing S]
    (step : (Fin n → S) → FreeM (ArithQuery S) (Fin n → S))
    (M : Matrix (Fin n) (Fin n) S) (h : ∀ x, (step x).eval honest = M *ᵥ x)
    (k : ℕ) (x : Fin n → S) (i : Fin n) (j : Fin k) :
    (powers step k x).eval honest i j = (M ^ j.val *ᵥ x) i := by
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    match k with
    | 0 => exact Fin.elim0 j
    | 1 => simp [powers, Subsingleton.elim j 0]
    | k + 2 =>
      rw [powers, FreeM.eval_bind, h, FreeM.eval_bind, FreeM.eval_pure, of_apply]
      cases j using Fin.cases with
      | zero => simp
      | succ j => rw [Fin.cons_succ, ih (k + 1) (by omega), Fin.val_succ, pow_succ, mulVec_mulVec]

variable (A : Matrix (Fin n) (Fin n) S) (u v : Fin n → S)

private def updated [Zero S] (x : Fin n → S) := do
  let c ← schoolbookDot n v x
  FreeM.tabulate n fun i => do
    doAdd (← schoolbookDot n (A i) x) (← doMul (u i) c)

/-- Compute the two factors of the correction, reversing the second sequence. -/
def powerUpdate [Zero S] (k : ℕ) : FreeM (ArithQuery S)
    (Matrix (Fin n) (Fin k) S × Matrix (Fin n) (Fin k) S) := do
  let X ← powers (updated A u v) k u
  let Y ← powers (fun x => FreeM.tabulate n fun i => schoolbookDot n (Aᵀ i) x) k v
  pure (X, Y.submatrix id Fin.rev)

private theorem telescoping [CommRing S] (k : ℕ) :
    (A + vecMulVec u v) ^ k = A ^ k + ∑ j : Fin k,
      vecMulVec ((A + vecMulVec u v) ^ j.val *ᵥ u) (v ᵥ* A ^ j.rev.val) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, mul_add, add_mul, pow_succ' A, add_assoc, Finset.mul_sum,
      Fin.sum_univ_succ, vecMulVec_mul]
    simp only [Fin.val_rev, Fin.val_zero, Nat.add_sub_cancel, pow_zero, one_mulVec]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_vecMulVec, mulVec_mulVec, Fin.val_succ, pow_succ']
    simp

/-- The update works for arbitrary exponents, including the empty factor pair. -/
theorem eval_powerUpdate [CommRing S] (k : ℕ) :
    let P := (powerUpdate A u v k).eval honest
    (A + vecMulVec u v) ^ k = A ^ k + P.1 * P.2ᵀ := by
  have dot (a b : Fin n → S) : (schoolbookDot n a b).eval honest = a ⬝ᵥ b :=
    eval_schoolbookDot honest (fun _ _ => rfl) (fun _ _ => rfl) _ _ _
  have hu (x : Fin n → S) : (updated A u v x).eval honest = (A + vecMulVec u v) *ᵥ x := by
    rw [updated, FreeM.eval_bind, FreeM.eval_tabulate, add_mulVec, vecMulVec_mulVec]
    funext i
    simp only [FreeM.eval_bind, doAdd, doMul, FreeM.eval_lift,
      dot]
    rfl
  have hv (x : Fin n → S) :
      (FreeM.tabulate n fun i => schoolbookDot n (Aᵀ i) x).eval honest = Aᵀ *ᵥ x := by
    rw [FreeM.eval_tabulate]
    funext i
    exact eval_schoolbookDot honest (fun _ _ => rfl) (fun _ _ => rfl) _ _ _
  simp only [powerUpdate, FreeM.eval_bind, FreeM.eval_pure]
  rw [telescoping]
  congr 1
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [transpose_apply, submatrix_apply, eval_powers _ _ hu, eval_powers _ _ hv,
    ← transpose_pow, mulVec_transpose]
  rfl

private theorem cost_powers (step : (Fin n → S) → FreeM (ArithQuery S) (Fin n → S))
    (oracle : {ι : Type} → ArithQuery S ι → ι) (a b c : ℕ)
    (h : ∀ x, (step x).cost oracle (weight a b) = c) (k : ℕ) (x : Fin n → S) :
    (powers step k x).cost oracle (weight a b) = (k - 1) * c := by
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    match k with
    | 0 | 1 => simp [powers]
    | k + 2 =>
      rw [powers, FreeM.cost_bind, h, FreeM.cost_bind, ih (k + 1) (by omega),
        FreeM.cost_pure, Nat.add_zero, Nat.succ_sub_one, Nat.succ_sub_one, Nat.succ_mul, add_comm]

/-- Each pair of steps uses two dense products, one dot and one scaled addition. -/
theorem cost_powerUpdate [Zero S] (oracle : {ι : Type} → ArithQuery S ι → ι)
    (a b k : ℕ) :
    (powerUpdate A u v k).cost oracle (weight a b) =
      (k - 1) * ((2 * n + 1) * (n * b + (n - 1) * a) + n * (a + b)) := by
  let d := n * b + (n - 1) * a
  have hu (x : Fin n → S) : (updated A u v x).cost oracle (weight a b) =
      d + n * (d + (b + a)) := by
    simp only [d, updated, FreeM.cost_bind, cost_schoolbookDot, FreeM.cost_tabulate, doAdd, doMul,
      FreeM.cost_lift, weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hv (x : Fin n → S) :
      (FreeM.tabulate n fun i => schoolbookDot n (Aᵀ i) x).cost oracle (weight a b) = n * d := by
    simp only [d, FreeM.cost_tabulate, cost_schoolbookDot, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [powerUpdate, FreeM.cost_bind, cost_powers _ _ _ _ _ hu, FreeM.cost_bind,
    cost_powers _ _ _ _ _ hv, FreeM.cost_pure]
  unfold d
  ring

end Cslib.Query
