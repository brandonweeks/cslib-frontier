/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.GaxpyLDL
public import CslibFrontier.Algorithms.LinearAlgebra.GaxpyResidual
import Mathlib.Tactic.Ring

/-!
# Query cost of gaxpy LDLᵀ

[GolubVanLoan2013], §4.1.2, Algorithm 4.1.1, p. 158. Cache each scaled
row once per column. Prices cover arithmetic only, excluding pivot tests,
indexing and data movement.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Finset Query FlopQuery GershgorinAndMMatrix

variable {n : ℕ} {K : Type}

private def scaleRow (B : Matrix (Fin n) (Fin n) K) (j : Fin n) :=
  FreeM.tabulate n fun t =>
    if t < j then FreeM.lift (FlopQuery.arith (.mul (B j t) (B t t))) else pure (B j t)

private def scaleBelow (j : Fin n) (v : Fin n → K) :=
  FreeM.tabulate n fun i =>
    if j < i then FreeM.lift (FlopQuery.div (v i) (v j)) else pure (v i)

/-- Arithmetic queries for the checked prefix. Only pivots with entries
below the diagonal must pass the nonzero test. -/
def gaxpyLDLCounted [Zero K] [DecidableEq K] (A : Matrix (Fin n) (Fin n) K) :
    (k : ℕ) → k ≤ n → FreeM (FlopQuery K) (Option (Matrix (Fin n) (Fin n) K))
  | 0, _ => pure (some A)
  | k + 1, hk => do
    let some B ← gaxpyLDLCounted A k (Nat.le_of_succ_le hk) | return none
    let j : Fin n := ⟨k, hk⟩
    let v ← scaleRow B j
    let r ← gaxpyResiduals id B j v
    if k + 1 < n ∧ r j = 0 then return none
    let w ← scaleBelow j r
    return some (Matrix.of fun i l => if l = j ∧ j ≤ i then w i else B i l)

private theorem scaled_eval [Field K] (B : Matrix (Fin n) (Fin n) K)
    (j i : Fin n) (hi : j ≤ i) :
    (gaxpyResiduals id B j ((scaleRow B j).eval honest)).eval honest i =
      ldlResidual B j i := by
  rw [gaxpyResiduals_eval id honest (fun _ => rfl) _ _ _ _ hi]
  unfold ldlResidual
  congr 1
  refine sum_congr rfl fun t ht => ?_
  simp [scaleRow, FreeM.eval_tabulate, mem_Iio.mp ht, honest, ArithQuery.honest]

/-- Every prefix agrees, including an early exit for a zero divisor. -/
theorem gaxpyLDLCounted_eq [Field K] [DecidableEq K] (A : Matrix (Fin n) (Fin n) K)
    (k : ℕ) (hk : k ≤ n) :
    (gaxpyLDLCounted A k hk).eval honest = gaxpyLDL A k hk := by
  induction k with
  | zero => rw [gaxpyLDLCounted, FreeM.eval_pure, gaxpyLDL_zero]
  | succ k ih =>
    rw [gaxpyLDLCounted, FreeM.eval_bind, ih, gaxpyLDL_succ]
    cases gaxpyLDL A k (Nat.le_of_succ_le hk) with
    | none => rfl
    | some B =>
      simp only [Option.bind_eq_bind, Option.bind_some, FreeM.eval_bind,
        scaled_eval B _ _ le_rfl]
      split
      · rfl
      · simp only [FreeM.eval_bind, FreeM.eval_pure, scaleBelow, FreeM.eval_tabulate,
          Option.pure_def, Option.some.injEq]
        ext i l
        generalize (⟨k, hk⟩ : Fin n) = j
        rcases lt_trichotomy i j with h | h | h
        · simp [show ¬ j ≤ i from h.not_ge]
        · subst i
          simp [scaled_eval B _ _ le_rfl]
        · simp [h.le, h, h.ne', honest, scaled_eval B _ _ h.le, scaled_eval B _ _ le_rfl]

variable (o : {ι : Type} → FlopQuery K ι → ι) (a m d : ℕ)

private theorem scaleRow_cost (B : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    (scaleRow B j).cost o (weight a m d) = j.val * m := by
  rw [scaleRow, FreeM.cost_tabulate]
  calc
    _ = ∑ i : Fin n, if i < j then m else 0 := by
      refine sum_congr rfl fun i _ => ?_
      split <;> simp [weight, ArithQuery.weight]
    _ = _ := by
      rw [← sum_filter, show univ.filter (fun i => i < j) = Iio j by ext; simp,
        sum_const, Fin.card_Iio, smul_eq_mul]

private theorem scaleBelow_cost (j : Fin n) (v : Fin n → K) :
    (scaleBelow j v).cost o (weight a m d) = (n - 1 - j.val) * d := by
  rw [scaleBelow, FreeM.cost_tabulate]
  calc
    _ = ∑ i : Fin n, if j < i then d else 0 := by
      refine sum_congr rfl fun i _ => ?_
      split <;> simp [weight]
    _ = _ := by
      rw [← sum_filter, show univ.filter (fun i => j < i) = Ioi j by ext; simp,
        sum_const, Fin.card_Ioi, smul_eq_mul]

variable [Zero K] [DecidableEq K] (A : Matrix (Fin n) (Fin n) K)

/-- Column j, indexed from zero, adds j scaled-row products and n−1−j
divisions to the cost of updating n−j residuals. -/
theorem gaxpyLDLCounted_cost (k : ℕ) (hk : k ≤ n)
    (h : ((gaxpyLDLCounted A k hk).eval o).isSome) :
    (gaxpyLDLCounted A k hk).cost o (weight a m d) =
      ∑ j ∈ range k, ((n - j) * (j * (a + m)) + (j * m + (n - 1 - j) * d)) := by
  induction k with
  | zero => simp [gaxpyLDLCounted]
  | succ k ih =>
    rw [gaxpyLDLCounted, FreeM.eval_bind] at h
    rw [gaxpyLDLCounted, FreeM.cost_bind]
    cases he : (gaxpyLDLCounted A k (Nat.le_of_succ_le hk)).eval o with
    | none => simp [he] at h
    | some B =>
      specialize ih (Nat.le_of_succ_le hk) (by simp [he])
      simp only [he, FreeM.eval_bind] at h
      simp only [FreeM.cost_bind, ih, scaleRow_cost,
        gaxpyResiduals_cost id o (weight a m d) a m d (fun _ => rfl), sum_range_succ]
      split
      · next hp => simp [hp] at h
      · simp only [FreeM.cost_bind, scaleBelow_cost, FreeM.cost_pure]
        ring

private theorem scaling_sum (k : ℕ) (hk : k ≤ n) :
    2 * (∑ j ∈ range k, (j * m + (n - 1 - j) * d)) + k * (k + 1) * d + k * m =
      k ^ 2 * m + 2 * n * k * d := by
  induction k with
  | zero => simp
  | succ k ih =>
    specialize ih (Nat.le_of_succ_le hk)
    have he := congrArg (fun r => r * d) (show n - 1 - k + k + 1 = n by omega)
    rw [sum_range_succ]
    generalize (∑ j ∈ range k, (j * m + (n - 1 - j) * d)) = v at ih ⊢
    ring_nf at he ih ⊢
    omega

private theorem mul_pred (n : ℕ) : n * (n - 1) + n = n * n := by
  cases n <;> simp [mul_add]

/-- Each residual operation occurs (n³−n)/6 times, with n(n−1)/2
extra multiplications and as many divisions. -/
theorem gaxpyLDLCounted_total (h : ((gaxpyLDLCounted A n le_rfl).eval o).isSome) :
    6 * (gaxpyLDLCounted A n le_rfl).cost o (weight a m d) + n * (a + m) =
      n ^ 3 * (a + m) + 3 * n * (n - 1) * (m + d) := by
  rw [gaxpyLDLCounted_cost o a m d A n le_rfl h, sum_add_distrib]
  have hr := gaxpyColumnCost_sum a m 0 0 n (le_refl n)
  simp only [add_zero] at hr
  have hs := scaling_sum m d n (le_refl n)
  have he := mul_pred n
  have hm := congrArg (fun r => r * (m + d)) he
  generalize (∑ j ∈ range n, (n - j) * (j * (a + m))) = w at hr ⊢
  generalize (∑ j ∈ range n, (j * m + (n - 1 - j) * d)) = v at hs ⊢
  ring_nf at hr hs hm ⊢
  omega

/-- For symmetric input with all proper leading minors nonzero, LDLᵀ costs
(n³+3n²−4n)/3 flops. Twice this count equals the full LU count plus
5n(n−1)/2, so the leading cubic term is halved. -/
theorem gaxpyLDLCounted_flops {F : Type} [Field F] [DecidableEq F]
    {B : Matrix (Fin n) (Fin n) F} (hs : B.IsSymm)
    (hm : ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor B k ≠ 0) :
    let w := (gaxpyLDLCounted B n le_rfl).cost honest (weight 1 1 1)
    3 * w + 4 * n = n ^ 3 + 3 * n ^ 2 ∧
      4 * w + 5 * n = 2 * (packedLUCounted B).cost honest (weight 1 1 1) + 5 * n ^ 2 := by
  obtain ⟨P, hp, _⟩ := gaxpyLDL_spec hs hm
  have ht := gaxpyLDLCounted_total honest 1 1 1 B
    (by rw [gaxpyLDLCounted_eq, hp]; rfl)
  obtain ⟨_, _, _, _, hu⟩ := packedLUCounted_flops B hm
  have he := mul_pred n
  dsimp only
  ring_nf at ht hu he ⊢
  omega

private example : (gaxpyLDLCounted (0 : Matrix (Fin 1) (Fin 1) ℚ) 1 le_rfl).eval honest =
    some 0 := by
  rw [gaxpyLDLCounted_eq, gaxpyLDL_succ, gaxpyLDL_zero]
  simp [ldlResidual, ← Matrix.of_zero, funext_iff]

private example : (gaxpyLDLCounted (0 : Matrix (Fin 2) (Fin 2) ℚ) 2 le_rfl).eval honest =
    none := by
  rw [gaxpyLDLCounted_eq, gaxpyLDL_succ, gaxpyLDL_succ, gaxpyLDL_zero]
  simp [ldlResidual]

end Cslib.LinearAlgebra
