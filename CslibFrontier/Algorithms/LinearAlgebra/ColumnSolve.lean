/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
import Mathlib.Order.Interval.Finset.Fin
public import CslibFrontier.Algorithms.LinearAlgebra.UpperSolve

/-!
# Column-oriented triangular solves

Algorithms 3.1.3 and 3.1.4 of [GolubVanLoan2013], pp. 107–108.
After k columns the unsolved entries hold residuals for the trailing subsystem.
-/

public section

namespace Cslib.LinearAlgebra

open Finset Query FlopQuery

variable {F : Type} [Field F] {n : ℕ} (L : Matrix (Fin n) (Fin n) F)

/-- The solved prefix is unchanged. Each remaining row has the contribution
of the first k columns subtracted from its original right hand side. -/
def columnResidual (k : ℕ) (x : Fin n → F) (i : Fin n) : F :=
  if i.val < k then x i else
    x i - ∑ j ∈ univ.filter (fun j : Fin n => j.val < k), L i j * x j

private theorem columnResidual_step (k : ℕ) (hk : k < n) (x : Fin n → F) :
    let j : Fin n := ⟨k, hk⟩
    let y := columnResidual L k x
    let d := y j / L j j
    (fun i => if i = j then d else if j < i then y i - L i j * d else y i) =
      columnResidual L (k + 1)
        (Function.update x j ((x j - ∑ t ∈ Iio j, L j t * x t) / L j j)) := by
  set j : Fin n := ⟨k, hk⟩
  have h₁ : univ.filter (fun t : Fin n => t.val < k) = Iio j := by
    ext t
    simp [j, Fin.lt_def]
  have h₂ : univ.filter (fun t : Fin n => t.val < k + 1) = insert j (Iio j) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_Iio, Fin.lt_def, Fin.ext_iff, j]
    omega
  dsimp only
  funext i
  rcases lt_trichotomy i j with h | h | h
  · simp [columnResidual, h.ne, not_lt_of_ge h.le, show i.val < k from h,
      show i.val < k + 1 from Nat.lt_succ_of_lt h]
  · subst i
    simp [columnResidual, h₁, j]
  · have h₃ (v : F) : (∑ t ∈ Iio j, L i t * Function.update x j v t) =
        ∑ t ∈ Iio j, L i t * x t := by
      exact sum_congr rfl fun t ht => by rw [Function.update_of_ne (mem_Iio.mp ht).ne]
    have hi : k + 1 ≤ i.val := h
    change (if i = j then _ else if j < i then _ else _) = _
    simp only [columnResidual, h.ne', h, h₁, h₂, h₃, ite_false, ite_true, not_lt.mpr hi,
      not_lt.mpr (Nat.le_of_succ_le hi), sum_insert (notMem_Iio_self), Function.update_self,
      Function.update_of_ne h.ne', show ¬j.val < k from Nat.lt_irrefl k]
    ring

section
variable {K : Type} [Zero K] [DecidableEq K] (A : Matrix (Fin n) (Fin n) K) (c : Fin n → K)

private def updateColumn (j : Fin n) (x : Fin n → K) (z : K) :=
  FreeM.tabulate n fun i => do
    if j < i then
      let p ← FreeM.lift (FlopQuery.arith (.mul (A i j) z))
      FreeM.lift (.arith (.sub (x i) p))
    else return if i = j then z else x i

/-- Divide the pivot residual once, then update only rows strictly below it. -/
def forwardSubstituteColumns : (k : ℕ) → k ≤ n → FreeM (FlopQuery K) (Option (Fin n → K))
  | 0, _ => pure (some c)
  | k + 1, hk => do
    let some x ← forwardSubstituteColumns k (Nat.le_of_succ_le hk) | return none
    let j : Fin n := ⟨k, hk⟩
    if A j j = 0 then return none
    let z ← FreeM.lift (FlopQuery.div (x j) (A j j))
    return some (← updateColumn A j x z)

/-- Algorithm 3.1.4 processes columns in reverse order. -/
def backSubstituteColumns :=
  Option.map (fun x => x ∘ Fin.rev) <$>
    forwardSubstituteColumns (A.submatrix Fin.revPerm Fin.revPerm) (c ∘ Fin.rev) n le_rfl

variable (o : {ι : Type} → FlopQuery K ι → ι) (a m d : ℕ)

omit [Zero K] [DecidableEq K] in
private theorem update_cost (j : Fin n) (x : Fin n → K) (z : K) :
    (updateColumn A j x z).cost o (weight a m d) = (n - (j.val + 1)) * (a + m) := by
  rw [updateColumn, FreeM.cost_tabulate]
  calc
    _ = ∑ i : Fin n, if j < i then a + m else 0 := by
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [weight, ArithQuery.weight, Nat.add_comm]
    _ = _ := by
      rw [← sum_filter, show univ.filter (fun i => j < i) = Ioi j by ext; simp,
        sum_const, Fin.card_Ioi, smul_eq_mul, Nat.sub_sub, Nat.add_comm 1]

/-- Each pivot costs a division and each updated entry one product and one subtraction. -/
theorem forwardSubstituteColumns_cost (k : ℕ) (h : k ≤ n)
    (hp : ∀ i : Fin n, i.val < k → A i i ≠ 0) :
    (forwardSubstituteColumns A c k h).cost o (weight a m d) =
      (n.choose 2 - (n - k).choose 2) * (a + m) + k * d ∧
      (forwardSubstituteColumns A c k h).eval o ≠ none := by
  induction k with
  | zero => simp [forwardSubstituteColumns]
  | succ k ih =>
    obtain ⟨hc, hs⟩ := ih (Nat.le_of_succ_le h) (fun i hi => hp i (by omega))
    obtain ⟨s, he⟩ := Option.ne_none_iff_exists'.mp hs
    have ht : n.choose 2 - (n - k).choose 2 + (n - (k + 1)) =
        n.choose 2 - (n - (k + 1)).choose 2 := by
      have hle := Nat.choose_le_choose 2 (Nat.sub_le n k)
      have heq : (n - k).choose 2 =
          (n - (k + 1)).choose 2 + (n - (k + 1)) := by
        conv_lhs => rw [show n - k = n - (k + 1) + 1 by omega]
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
      omega
    simp only [forwardSubstituteColumns, FreeM.cost_bind, FreeM.eval_bind, hc, he,
      hp ⟨k, h⟩ (by simp), ite_false, update_cost, FreeM.cost_lift, weight, FreeM.cost_pure,
      FreeM.eval_pure, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
    rw [← ht]
    ring

/-- Reversed column traversal has the same weighted cost as reversed row traversal. -/
theorem backSubstituteColumns_cost (hp : ∀ i, A i i ≠ 0) :
    (backSubstituteColumns A c).cost o (weight a m d) =
      (checkedBackSubstitute A c).cost o (weight a m d) := by
  have hr (i : Fin n) (_ : i.val < n) :
      (A.submatrix Fin.revPerm Fin.revPerm) i i ≠ 0 := hp _
  simp only [backSubstituteColumns, checkedBackSubstitute, FreeM.cost_map,
    (forwardSubstituteColumns_cost _ (c ∘ Fin.rev) o a m d n le_rfl hr).1,
    forwardSubstituteCounted_cost _ (c ∘ Fin.rev) o a m d n le_rfl hr]
  simp

end

variable [DecidableEq F] (b : Fin n → F)

/-- Before column k the unsolved suffix stores exactly the residual. -/
theorem forwardSubstituteColumns_eq (k : ℕ) (h : k ≤ n) :
    (forwardSubstituteColumns L b k h).eval honest =
      (forwardSubstituteRows L b k h).map (columnResidual L k) := by
  induction k with
  | zero =>
    have hr : columnResidual L 0 b = b := by funext i; simp [columnResidual]
    simp [forwardSubstituteColumns, forwardSubstituteRows_zero, hr]
  | succ k ih =>
    rw [forwardSubstituteColumns, FreeM.eval_bind, ih, forwardSubstituteRows_succ]
    cases forwardSubstituteRows L b k (Nat.le_of_succ_le h) with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      split_ifs
      · rfl
      simp only [FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_lift, honest, updateColumn,
        FreeM.eval_tabulate, Option.map_some, Option.pure_def]
      rw [← columnResidual_step L k h x]
      congr 1
      funext i
      split_ifs <;> simp_all only [FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_lift,
        honest, ArithQuery.honest]
      grind

/-- Full traversal has exactly the row solver's outcome. -/
theorem forwardSubstituteColumns_full :
    (forwardSubstituteColumns L b n le_rfl).eval honest =
      (forwardSubstituteCounted L b n le_rfl).eval honest := by
  have hr : columnResidual L n = id := by
    funext x i
    simp [columnResidual]
  simp [forwardSubstituteColumns_eq, forwardSubstituteCounted_eq, hr]

/-- Reversing both axes preserves the upper solver's outcome. -/
theorem backSubstituteColumns_eq :
    (backSubstituteColumns L b).eval honest = (checkedBackSubstitute L b).eval honest := by
  simp only [backSubstituteColumns, checkedBackSubstitute, FreeM.eval_map,
    forwardSubstituteColumns_full]

end Cslib.LinearAlgebra
