/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.UpperSolve

/-!
# Column-oriented triangular solves

Algorithms 3.1.3 and 3.1.4 of [GolubVanLoan2013], pp. 107–108.
After k columns the unsolved entries hold residuals for the trailing subsystem.
-/

public section

namespace Cslib.LinearAlgebra

open Finset

variable {F : Type*} [Field F] {n : ℕ} (L : Matrix (Fin n) (Fin n) F)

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

variable [DecidableEq F] (b : Fin n → F)

/-- Divide the pivot residual once, then update only rows strictly below it. -/
def forwardSubstituteColumns : (k : ℕ) → k ≤ n → Option (FlopCount (Fin n → F))
  | 0, _ => some ⟨b, 0, 0, 0⟩
  | k + 1, hk => do
    let s ← forwardSubstituteColumns k (Nat.le_of_succ_le hk)
    let j : Fin n := ⟨k, hk⟩
    if L j j = 0 then none else
      let d := s.value j / L j j
      let r := n - (k + 1)
      return ⟨fun i => if i = j then d else if j < i then s.value i - L i j * d else s.value i,
        s.muls + r, s.adds + r, s.divs + 1⟩

/-- Before column k the unsolved suffix stores exactly the residual. The counts
exclude the strictly lower part of the unprocessed trailing block. -/
theorem forwardSubstituteColumns_eq (k : ℕ) (h : k ≤ n) :
    forwardSubstituteColumns L b k h = (forwardSubstituteRows L b k h).map fun x =>
      let c := n.choose 2 - (n - k).choose 2
      ⟨columnResidual L k x, c, c, k⟩ := by
  induction k with
  | zero =>
    have hr : columnResidual L 0 b = b := by funext i; simp [columnResidual]
    simp [forwardSubstituteColumns, forwardSubstituteRows_zero, hr]
  | succ k ih =>
    rw [forwardSubstituteColumns, ih, forwardSubstituteRows_succ]
    cases forwardSubstituteRows L b k (Nat.le_of_succ_le h) with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, pure]
      split_ifs
      · rfl
      have hc : n.choose 2 - (n - k).choose 2 + (n - (k + 1)) =
          n.choose 2 - (n - (k + 1)).choose 2 := by
        have hle := Nat.choose_le_choose 2 (Nat.sub_le n k)
        have he : (n - k).choose 2 =
            (n - (k + 1)).choose 2 + (n - (k + 1)) := by
          conv_lhs => rw [show n - k = n - (k + 1) + 1 by omega]
          rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
        omega
      rw [hc, columnResidual_step L k h x, Option.map_some]

/-- Full traversal has exactly the row solver's outcome and operation counts. -/
theorem forwardSubstituteColumns_full :
    forwardSubstituteColumns L b n le_rfl = forwardSubstituteCounted L b n le_rfl := by
  have hr (x : Fin n → F) : columnResidual L n x = x := by
    funext i
    simp [columnResidual]
  simp [forwardSubstituteColumns_eq, forwardSubstituteCounted_eq, hr]

/-- Algorithm 3.1.4 processes columns in reverse order. -/
def backSubstituteColumns : Option (FlopCount (Fin n → F)) :=
  (forwardSubstituteColumns (L.submatrix Fin.revPerm Fin.revPerm) (b ∘ Fin.rev)
    n le_rfl).map fun s => { s with value := s.value ∘ Fin.rev }

/-- Reversing both axes also preserves the upper solver's success and count. -/
theorem backSubstituteColumns_eq :
    backSubstituteColumns L b = checkedBackSubstitute L b := by
  rw [backSubstituteColumns, forwardSubstituteColumns_full, checkedBackSubstitute_eq_reverse]

end Cslib.LinearAlgebra
