/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.GaxpyCholesky
public import CslibFrontier.Algorithms.LinearAlgebra.GaxpyResidual
public import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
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
    let v ← gaxpyResiduals flop B j (B j)
    if 0 < v j then
      let r ← FreeM.lift (CholeskyQuery.sqrt (v j))
      let w ← divideColumn j v r
      return some (Matrix.of fun i l => if l = j ∧ j ≤ i then w i else B i l)
    else return none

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
      have hr (j i : Fin n) (hi : j ≤ i) :
          (gaxpyResiduals flop B j (B j)).eval honest i = choleskyResidual B j i :=
        gaxpyResiduals_eval flop honest (fun _ => rfl) B j (B j) i hi
      simp only [Option.bind_eq_bind, Option.bind_some, FreeM.eval_bind,
        hr _ _ le_rfl]
      split
      · simp only [FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_lift, honest,
          divideColumn, FreeM.eval_tabulate, Option.pure_def, Option.some.injEq]
        ext i l
        by_cases h : (⟨k, hk⟩ : Fin n) ≤ i
        · simp [h, FreeM.eval_lift, honest, FlopQuery.honest, hr _ _ h]
        · simp [h]
      · rfl

variable (o : {ι : Type} → CholeskyQuery K ι → ι) (a m d s : ℕ)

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
      by_cases hp : 0 < (gaxpyResiduals flop B ⟨k, hk⟩ (B ⟨k, hk⟩)).eval o ⟨k, hk⟩
      · simp only [FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure, ih,
          gaxpyResiduals_cost flop o (weight a m d s) a m d (fun _ => rfl),
          hp, ite_true, weight, divideColumn_cost, sum_range_succ]
        congr 1
        ring
      · simp [he, FreeM.eval_bind, hp] at h

/-- Exact weighted count with denominators cleared. Each of the two inner
operations occurs (n³−n)/6 times, alongside n(n+1)/2 divisions and n roots. -/
theorem gaxpyCholeskyCounted_total
    (h : ((gaxpyCholeskyCounted A n le_rfl).eval o).isSome) :
    6 * (gaxpyCholeskyCounted A n le_rfl).cost o (weight a m d s) + n * (a + m) =
      n ^ 3 * (a + m) + 3 * n * (n + 1) * d + 6 * n * s := by
  rw [gaxpyCholeskyCounted_cost o a m d s A n le_rfl h]
  have ht := gaxpyColumnCost_sum a m d s n (le_refl n)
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
  simp [gaxpyCholeskyCounted, gaxpyResiduals_eval flop honest (fun _ => rfl) _ _ _ _ le_rfl,
    h, gaxpyResiduals_cost flop honest (weight 1 1 1 1) 1 1 1 (fun _ => rfl)]

end Cslib.LinearAlgebra
