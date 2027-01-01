/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.PackedLU
import CslibFrontier.Algorithms.LinearAlgebra.SymmetricLDL
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PivotDominance
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Column dominance in unpivoted elimination

[GolubVanLoan2013], §4.1.1, Theorem 4.1.1, p. 155. The stronger column-sum
estimate also addresses the norm question of P4.1.3, pp. 158–159.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Finset Cslib.ForMathlib.Matrix

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

/-- Weak column dominance persists on the trailing matrix at a nonzero pivot. -/
theorem columnDominant_schur (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (hp : A 0 0 ≠ 0) (hd : ∀ j, ∑ i ∈ univ.erase j, |A i j| ≤ |A j j|) :
    let B := Matrix.of fun i j : Fin n => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ
    ∀ j, (∑ i ∈ univ.erase j, |B i j| ≤ |B j j|) ∧
      ∑ i, |B i j| ≤ ∑ i, |A i j.succ| := by
  intro B j
  have h := schur_row_sum_le Aᵀ hp (hd 0) j
  simp only [transpose_apply] at h
  have he (i : Fin n) : A 0 j.succ * (A 0 0)⁻¹ * A i.succ 0 =
      A i.succ 0 / A 0 0 * A 0 j.succ := by rw [div_eq_mul_inv]; ac_rfl
  simp only [he] at h
  have ht := abs_sub_abs_le_abs_sub (A j.succ j.succ) (A j.succ 0 / A 0 0 * A 0 j.succ)
  refine ⟨(le_sub_iff_add_le.mpr (h.trans (hd j.succ))).trans ht, ?_⟩
  rw [← add_sum_erase univ (fun i => |B i j|) (mem_univ j),
    ← add_sum_erase univ (fun i => |A i j.succ|) (mem_univ j.succ)]
  simp only [B, of_apply]
  linarith [abs_sub (A j.succ j.succ) (A j.succ 0 / A 0 0 * A 0 j.succ)]

variable [DecidableEq F]

private theorem column_sum (A : Matrix (Fin n) (Fin n) F) (ha : A.det ≠ 0)
    (hd : ∀ j, ∑ i ∈ univ.erase j, |A i j| ≤ |A j j|) :
    ∃ P, packedLU A = some P ∧ (∀ j, ∑ i, |packedLower P i j| ≤ 2) ∧
      ∀ j, |P j j| ≤ ∑ i, |A i j| := by
  induction n with
  | zero => exact ⟨A, packedLU_zero A, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ n ih =>
    have hp : A 0 0 ≠ 0 := by
      intro hz
      apply ha
      apply det_eq_zero_of_column_eq_zero 0
      intro i
      by_cases hi : i = 0
      · exact hi.symm ▸ hz
      have h := (single_le_sum (f := fun i => |A i 0|) (fun _ _ => abs_nonneg _)
        (mem_erase.mpr ⟨hi, mem_univ _⟩)).trans (hd 0)
      simpa [hz] using h
    let B := Matrix.of fun i j : Fin n => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ
    have hb : B.det ≠ 0 := by
      rw [det_eq_pivot_mul_schur A hp] at ha
      simpa only [B, div_eq_mul_inv] using right_ne_zero_of_mul ha
    have hc := columnDominant_schur A hp hd
    obtain ⟨P, he, hs, hu⟩ := ih B hb (fun j => (hc j).1)
    rw [packedLU_succ, ite_eq_right (fun h => hp h.2), he, Option.map_some]
    refine ⟨_, rfl, fun j => ?_, fun j => ?_⟩
    swap
    · cases j using Fin.cases with
      | zero => exact single_le_sum (f := fun i => |A i 0|) (fun _ _ => abs_nonneg _) (mem_univ 0)
      | succ j => exact (hu j).trans (hc j).2
    cases j using Fin.cases with
    | zero =>
      have h : ∑ i : Fin n, |A i.succ 0| ≤ |A 0 0| := by
        linarith [hd 0, Fin.sum_univ_succ (fun i => |A i 0|),
          add_sum_erase univ (fun i => |A i 0|) (mem_univ 0)]
      have he := (div_le_one (abs_pos.mpr hp)).mpr h
      simpa [Fin.sum_univ_succ, packedLower, abs_div, div_eq_mul_inv, ← Finset.sum_mul] using
        (show 1 + (∑ i : Fin n, |A i.succ 0|) / |A 0 0| ≤ 2 by linarith)
    | succ j =>
      rw [Fin.sum_univ_succ]
      simpa [packedLower, (Fin.succ_ne_zero j).symm] using hs j

/-- Theorem 4.1.1 and the column-sum bound of P4.1.3. -/
theorem packedLU_of_columnDominant (A : Matrix (Fin n) (Fin n) F) (ha : A.det ≠ 0)
    (hd : ∀ j, ∑ i ∈ univ.erase j, |A i j| ≤ |A j j|) :
    ∃ P, packedLU A = some P ∧ packedLower P * packedUpper P = A ∧
      (∀ j, |P j j| ≤ 2 * |A j j|) ∧ (∀ j, ∑ i, |packedLower P i j| ≤ 2) ∧
      ∀ i j, |packedLower P i j| ≤ 1 := by
  obtain ⟨P, hp, hs, hu⟩ := column_sum A ha hd
  obtain ⟨_, he, _, hm⟩ := packedLU_spec A P hp
  have hu' (j : Fin n) : |P j j| ≤ 2 * |A j j| := by
    linarith [hu j, hd j, add_sum_erase univ (fun i => |A i j|) (mem_univ j)]
  refine ⟨P, hp, hm, hu', hs, fun i j => ?_⟩
  by_cases hij : i = j
  · simp [hij, he]
  have h := add_sum_erase univ (fun i => |packedLower P i j|) (mem_univ j)
  rw [he, abs_one] at h
  have hi := single_le_sum (s := univ.erase j) (f := fun i => |packedLower P i j|)
    (fun _ _ => abs_nonneg _) (mem_erase.mpr ⟨hij, mem_univ _⟩)
  linarith [hs j]

/-- Both constants are attained together by a symmetric indefinite input. -/
theorem packedLU_columnDominant_sharp :
    ∃ A P : Matrix (Fin 2) (Fin 2) ℚ, A.IsSymm ∧ A.det ≠ 0 ∧
      (∀ j, ∑ i ∈ univ.erase j, |A i j| ≤ |A j j|) ∧ packedLU A = some P ∧
      (∑ i, |packedLower P i 0|) = 2 ∧ |P 1 1| = 2 * |A 1 1| := by
  refine ⟨!![1, 1; 1, -1], !![1, 1; 1, -2], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · norm_num [det_fin_two]
  · intro j
    rw [← sub_eq_iff_eq_add'.mpr (add_sum_erase univ
      (fun i => |(!![(1 : ℚ), 1; 1, -1]) i j|) (mem_univ j)).symm]
    fin_cases j <;> norm_num [Fin.sum_univ_two]
  · rw [packedLU_succ, ite_eq_right (by simp), packedLU_succ,
      ite_eq_right (by simp), packedLU_zero]
    simp only [Option.map_some, Option.some.injEq]
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · norm_num [Fin.sum_univ_two, packedLower]
  · norm_num

omit [DecidableEq F] in
/-- P4.1.3 for any supplied unit lower and diagonal factors. The maximum
absolute column sum of L is at most two. -/
theorem ldlt_columnDominant_bounds {A L : Matrix (Fin n) (Fin n) F} {d : Fin n → F}
    (ha : A.det ≠ 0) (hc : ∀ j, ∑ i ∈ univ.erase j, |A i j| ≤ |A j j|)
    (hl : L.IsLowerTriangular) (hd : ∀ i, L i i = 1) (he : A = L * diagonal d * Lᵀ) :
    (∀ j, |d j| ≤ 2 * |A j j|) ∧ (∀ j, ∑ i, |L i j| ≤ 2) ∧ ∀ i j, |L i j| ≤ 1 := by
  classical
  obtain ⟨P, hp, _, hu, hs, hm⟩ := packedLU_of_columnDominant A ha hc
  have hsym : A.IsSymm := by
    rw [he]
    change _ᵀ = _
    rw [transpose_mul, transpose_transpose, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  obtain ⟨Q, hq, _, _, _, huniq⟩ :=
    packedLU_ldlt hsym ((packedLU_isSome_iff A).mp (by rw [hp]; rfl))
  obtain rfl := Option.some.inj (hp.symm.trans hq)
  obtain ⟨rfl, rfl⟩ := huniq L d hl hd he
  exact ⟨hu, hs, hm⟩

end Cslib.LinearAlgebra
