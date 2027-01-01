/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.GaxpyCholesky
public import CslibFrontier.Algorithms.LinearAlgebra.VectorFold
public import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Query cost of gaxpy Cholesky

[GolubVanLoan2013], §4.2.5, Algorithm 4.2.1, p. 164. Each active entry
subtracts products in increasing column order. One square root is shared
across all divisions in the column. Tests and data movement are uncharged.
-/

public section

namespace Cslib.Query

/-- Scalar arithmetic with an additional query for the positive square root. -/
inductive CholeskyQuery (K : Type) : Type → Type where
  /-- A scalar arithmetic operation. -/
  | flop (q : FlopQuery K K) : CholeskyQuery K K
  /-- The square root of the pivot residual. -/
  | sqrt (x : K) : CholeskyQuery K K

/-- Exact real arithmetic for the checked recurrence. -/
@[expose] noncomputable def CholeskyQuery.honest {ι : Type} : CholeskyQuery ℝ ι → ι
  | .flop q => FlopQuery.honest q
  | .sqrt x => Real.sqrt x

/-- Separate prices for additive operations, multiplication, division and square roots. -/
@[expose] def CholeskyQuery.weight {K : Type} (a m d s : ℕ) {ι : Type} :
    CholeskyQuery K ι → ℕ
  | .flop q => FlopQuery.weight a m d q
  | .sqrt _ => s

end Cslib.Query

namespace Cslib.LinearAlgebra

open Matrix Finset Query CholeskyQuery

variable {n : ℕ} {K : Type}

private def subtractTerm (A : Matrix (Fin n) (Fin n) K) (i j : Fin n)
    (r : K) (k : Fin n) : FreeM (CholeskyQuery K) K := do
  let p ← FreeM.lift (CholeskyQuery.flop (.arith (.mul (A i k) (A j k))))
  FreeM.lift (.flop (.arith (.sub r p)))

private def residuals (A : Matrix (Fin n) (Fin n) K) (j : Fin n) :=
  FreeM.tabulate n fun i =>
    if j ≤ i then ((Iio j).sort (· ≤ ·)).foldlM (subtractTerm A i j) (A i j)
    else pure (A i j)

private def divideColumn (j : Fin n) (v : Fin n → K) (r : K) :=
  FreeM.tabulate n fun i =>
    if j ≤ i then FreeM.lift (CholeskyQuery.flop (.div (v i) r)) else pure (v i)

/-- Issue one query per arithmetic operation. A nonpositive residual stops
the computation before the square root and divisions. -/
def gaxpyCholeskyCounted [Zero K] [LT K] [DecidableLT K] (A : Matrix (Fin n) (Fin n) K) :
    (k : ℕ) → k ≤ n → FreeM (CholeskyQuery K) (Option (Matrix (Fin n) (Fin n) K))
  | 0, _ => pure (some A)
  | k + 1, hk => do
    let some B ← gaxpyCholeskyCounted A k (Nat.le_of_succ_le hk) | return none
    let j : Fin n := ⟨k, hk⟩
    let v ← residuals B j
    if 0 < v j then
      let r ← FreeM.lift (CholeskyQuery.sqrt (v j))
      let w ← divideColumn j v r
      return some (Matrix.of fun i l => if l = j ∧ j ≤ i then w i else B i l)
    else return none

private theorem residuals_eval (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) (hi : j ≤ i) :
    (residuals A j).eval honest i = choleskyResidual A j i := by
  have step (l : List (Fin n)) (b : ℝ) :
      (l.foldlM (subtractTerm A i j) b).eval honest =
        b - (l.map fun k => A i k * A j k).sum := by
    induction l generalizing b with
    | nil => simp
    | cons k l ih =>
      rw [List.foldlM_cons, FreeM.eval_bind, ih, List.map_cons, List.sum_cons, ← sub_sub]
      rfl
  simp only [residuals, FreeM.eval_tabulate, hi, ite_true, step, choleskyResidual]
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

/-- Honest evaluation agrees with the exact checked algorithm at every prefix,
including those where a guard fails. -/
theorem gaxpyCholeskyCounted_eq (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) :
    (gaxpyCholeskyCounted A k hk).eval honest = gaxpyCholesky A k hk := by
  induction k with
  | zero => rw [gaxpyCholeskyCounted, FreeM.eval_pure, gaxpyCholesky_zero]
  | succ k ih =>
    rw [gaxpyCholeskyCounted, FreeM.eval_bind, ih, gaxpyCholesky_succ]
    cases gaxpyCholesky A k (Nat.le_of_succ_le hk) with
    | none => rfl
    | some B =>
      simp only [Option.bind_eq_bind, Option.bind_some, FreeM.eval_bind,
        residuals_eval B _ _ le_rfl]
      split
      · simp only [FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_lift, honest,
          divideColumn, FreeM.eval_tabulate, Option.pure_def, Option.some.injEq]
        ext i l
        by_cases h : (⟨k, hk⟩ : Fin n) ≤ i
        · simp [h, FreeM.eval_lift, honest, FlopQuery.honest, residuals_eval B _ _ h]
        · simp [h]
      · rfl

variable (o : {ι : Type} → CholeskyQuery K ι → ι) (a m d s : ℕ)

private theorem residuals_cost (A : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    (residuals A j).cost o (weight a m d s) = (n - j.val) * (j.val * (a + m)) := by
  rw [residuals, FreeM.cost_tabulate]
  calc
    _ = ∑ i : Fin n, if j ≤ i then j.val * (a + m) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      split
      · rw [FreeM.cost_foldlM o _ _ (a + m), length_sort, Fin.card_Iio, smul_eq_mul]
        intro r k
        simp [subtractTerm, weight, FlopQuery.weight, ArithQuery.weight, add_comm]
      · simp
    _ = _ := by
      rw [← sum_filter, show univ.filter (fun i => j ≤ i) = Ici j by ext; simp,
        sum_const, Fin.card_Ici, smul_eq_mul]

private theorem divideColumn_cost (j : Fin n) (v : Fin n → K) (r : K) :
    (divideColumn j v r).cost o (weight a m d s) = (n - j.val) * d := by
  rw [divideColumn, FreeM.cost_tabulate]
  calc
    _ = ∑ i : Fin n, if j ≤ i then d else 0 := by
      refine sum_congr rfl fun i _ => ?_
      split <;> simp [weight, FlopQuery.weight]
    _ = _ := by
      rw [← sum_filter, show univ.filter (fun i => j ≤ i) = Ici j by ext; simp,
        sum_const, Fin.card_Ici, smul_eq_mul]

variable [Zero K] [LT K] [DecidableLT K] (A : Matrix (Fin n) (Fin n) K)

/-- The jth column, numbered from zero, forms n−j residuals with j products and
subtractions each, then uses one square root and n−j divisions. -/
theorem gaxpyCholeskyCounted_cost (k : ℕ) (hk : k ≤ n)
    (h : ((gaxpyCholeskyCounted A k hk).eval o).isSome) :
    (gaxpyCholeskyCounted A k hk).cost o (weight a m d s) =
      ∑ j ∈ range k, ((n - j) * (j * (a + m) + d) + s) := by
  induction k with
  | zero => simp [gaxpyCholeskyCounted]
  | succ k ih =>
    rw [gaxpyCholeskyCounted, FreeM.eval_bind] at h
    rw [gaxpyCholeskyCounted, FreeM.cost_bind]
    cases he : (gaxpyCholeskyCounted A k (Nat.le_of_succ_le hk)).eval o with
    | none => simp [he] at h
    | some B =>
      specialize ih (Nat.le_of_succ_le hk) (by simp [he])
      by_cases hp : 0 < (residuals B ⟨k, hk⟩).eval o ⟨k, hk⟩
      · simp only [FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure, ih, residuals_cost,
          hp, ite_true, weight, divideColumn_cost, sum_range_succ]
        congr 1
        ring
      · simp [he, FreeM.eval_bind, hp] at h

private theorem cost_sum (k : ℕ) (hk : k ≤ n) :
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

/-- Exact weighted count with denominators cleared. Each of the two inner
operations occurs (n³−n)/6 times, alongside n(n+1)/2 divisions and n roots. -/
theorem gaxpyCholeskyCounted_total
    (h : ((gaxpyCholeskyCounted A n le_rfl).eval o).isSome) :
    6 * (gaxpyCholeskyCounted A n le_rfl).cost o (weight a m d s) + n * (a + m) =
      n ^ 3 * (a + m) + 3 * n * (n + 1) * d + 6 * n * s := by
  rw [gaxpyCholeskyCounted_cost o a m d s A n le_rfl h]
  have ht := cost_sum a m d s n (le_refl n)
  generalize (∑ j ∈ range n, ((n - j) * (j * (a + m) + d) + s)) = w at ht ⊢
  ring_nf at ht ⊢
  omega

/-- On a positive definite input the leading arithmetic term is n³/3.
The textbook flop convention excludes roots. Assigning each root price s
adds exactly n s to this count. -/
theorem gaxpyCholeskyCounted_flops {B : Matrix (Fin n) (Fin n) ℝ} (hb : B.PosDef) :
    6 * (gaxpyCholeskyCounted B n le_rfl).cost honest (weight 1 1 1 s) =
      2 * n ^ 3 + 3 * n ^ 2 + n + 6 * n * s := by
  obtain ⟨P, hp, _⟩ := gaxpyCholesky_full hb
  have ht := gaxpyCholeskyCounted_total honest 1 1 1 s B
    (by rw [gaxpyCholeskyCounted_eq, hp]; rfl)
  ring_nf at ht ⊢
  omega

private example (B : Matrix (Fin 0) (Fin 0) ℝ) :
    (gaxpyCholeskyCounted B 0 le_rfl).cost honest (weight 1 1 1 1) = 0 := by
  simp [gaxpyCholeskyCounted]

-- A rejected first column issues no square-root or division queries.
private example :
    let t := gaxpyCholeskyCounted (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 le_rfl
    t.eval honest = none ∧ t.cost honest (weight 1 1 1 1) = 0 := by
  have h : Iio (0 : Fin 1) = ∅ := by ext i; simp
  simp [gaxpyCholeskyCounted, residuals, FreeM.eval_tabulate, FreeM.cost_tabulate, h]

end Cslib.LinearAlgebra
