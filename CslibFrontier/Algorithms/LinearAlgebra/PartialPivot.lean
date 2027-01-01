/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.PackedLU
public import CslibFrontier.Algorithms.Sorting.TracedArgmax
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Order.Field.Basic
import CslibFrontier.Algorithms.LinearAlgebra.LUUniqueness

/-!
# Partial pivoting

[GolubVanLoan2013], §3.4.3, Algorithm 3.4.1, p. 128. The recursive permutation
acts on the stored multipliers too. A zero active column skips elimination.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Equiv

/-- Packed factors with the row permutation in gather order and pivot comparisons. -/
structure PivotLU (F : Type*) (n : ℕ) where
  /-- Row i of the permuted input comes from this original row. -/
  rows : Perm (Fin n)
  /-- Strict lower multipliers and the upper triangle. -/
  packed : Matrix (Fin n) (Fin n) F
  /-- Magnitude comparisons in pivot searches. -/
  comparisons : ℕ

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

private def scales (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (p : Fin (n + 1)) :=
  Vector.ofFn fun i : Fin n =>
    if A p 0 = 0 then 0 else A (swap 0 p i.succ) 0 / A p 0

private def reduce (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (p : Fin (n + 1)) (c : Vector F n) : Matrix (Fin n) (Fin n) F :=
  let B := Vector.ofFn fun i : Fin n => Vector.ofFn fun j : Fin n =>
    if A p 0 = 0 then A (swap 0 p i.succ) j.succ
    else A (swap 0 p i.succ) j.succ - c[i] * A p j.succ
  Matrix.of fun i j => B[i][j]

private def assemble (r : Fin (n + 1) → F) (p : Fin (n + 1)) (c : Vector F n)
    (w : ℕ) (Q : PivotLU F n) : PivotLU F (n + 1) :=
  ⟨Perm.decomposeFin.symm (p, Q.rows),
    Matrix.of (Fin.cons r fun i => Fin.cons (c[Q.rows i]) (Q.packed i)), w + Q.comparisons⟩

private theorem assemble_mul (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (p : Fin (n + 1)) (hp : ∀ i, |A i 0| ≤ |A p 0|) (w : ℕ) (Q : PivotLU F n)
    (h : packedLower Q.packed * packedUpper Q.packed =
      (reduce A p (scales A p)).submatrix Q.rows id) :
    let P := assemble (A p) p (scales A p) w Q
    packedLower P.packed * packedUpper P.packed = A.submatrix P.rows id := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero =>
    simp [packedLower, packedUpper, assemble, fun k : Fin n => (Fin.succ_ne_zero k).symm]
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      by_cases hz : A p 0 = 0
      · have ha : A (swap 0 p (Q.rows i).succ) 0 = 0 :=
          abs_nonpos_iff.mp (by simpa [hz] using hp (swap 0 p (Q.rows i).succ))
        simp [packedLower, packedUpper, assemble, scales, hz, ha]
      · simp [packedLower, packedUpper, assemble, scales, hz, div_mul_cancel₀ _ hz]
    | succ j =>
      have ht := congrArg (fun M : Matrix (Fin n) (Fin n) F => M i j) h
      simp only [Matrix.mul_apply, packedLower, packedUpper, assemble, of_apply, Fin.cons_succ,
        Fin.cons_zero, Fin.succ_pos, not_lt_zero, ite_true, ite_false, Fin.succ_lt_succ_iff,
        Fin.succ_inj, Fin.getElem_fin, submatrix_apply, id_eq,
        Perm.decomposeFin_symm_apply_succ] at ht ⊢
      rw [ht]
      by_cases hz : A p 0 = 0 <;> simp [reduce, scales, hz]

private theorem assemble_bound (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (p : Fin (n + 1)) (hp : ∀ i, |A i 0| ≤ |A p 0|) (w : ℕ) (Q : PivotLU F n)
    (h : ∀ i j, |packedLower Q.packed i j| ≤ 1) :
    let P := assemble (A p) p (scales A p) w Q
    ∀ i j, |packedLower P.packed i j| ≤ 1 := by
  intro P i j
  cases i using Fin.cases with
  | zero =>
    by_cases hj : (0 : Fin (n+1)) = j <;> simp [packedLower, hj]
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      by_cases hz : A p 0 = 0
      · simp [P, packedLower, assemble, scales, hz]
      · simpa [P, packedLower, assemble, scales, hz, abs_div] using
          (div_le_one (abs_pos.mpr hz)).mpr (hp (swap 0 p (Q.rows i).succ))
    | succ j => simpa [P, packedLower, assemble] using h i j

/-- Eliminate each nonzero column after swapping a maximum-magnitude entry to
the diagonal. The comparisons count excludes equality tests and absolute values. -/
def partialPivotLU : {m : ℕ} → Matrix (Fin m) (Fin m) F → FlopCount (PivotLU F m)
  | 0, A => ⟨⟨1, A, 0⟩, 0, 0, 0⟩
  | m + 1, A =>
    let s := tracedArgmax (fun i => |A i 0|) (0 :: (List.finRange m).map Fin.succ)
    let p := s.1.getD 0
    let c := scales A p
    let t := partialPivotLU (reduce A p c)
    let d := if A p 0 = 0 then 0 else m
    ⟨assemble (A p) p c s.2 t.value, t.muls + d ^ 2, t.adds + d ^ 2, t.divs + d⟩

/-- Equation (3.4.3) and the multiplier bound, including all-zero active columns. -/
theorem partialPivotLU_spec (A : Matrix (Fin n) (Fin n) F) :
    let P := (partialPivotLU A).value
    packedLower P.packed * packedUpper P.packed = A.submatrix P.rows id ∧
      ∀ i j, |packedLower P.packed i j| ≤ 1 := by
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let s := tracedArgmax (fun i => |A i 0|) (0 :: (List.finRange n).map Fin.succ)
    let p := s.1.getD 0
    have hp (i) : |A i 0| ≤ |A p 0| := by
      apply tracedArgmax_max (fun i => |A i 0|) 0 ((List.finRange n).map Fin.succ)
      cases i using Fin.cases <;> simp
    have ht := ih (reduce A p (scales A p))
    rw [partialPivotLU]
    exact ⟨assemble_mul A p hp s.2 _ ht.1, assemble_bound A p hp s.2 _ ht.2⟩

omit [IsStrictOrderedRing F] in
theorem partialPivotLU_comparisons (A : Matrix (Fin n) (Fin n) F) :
    (partialPivotLU A).value.comparisons = n * (n - 1) / 2 := by
  rw [← Finset.sum_range_id]
  induction n with
  | zero => simp [partialPivotLU]
  | succ n ih =>
    rw [partialPivotLU, Finset.sum_range_succ]
    simp only [assemble, ih, tracedArgmax_eq, List.length_map, List.length_finRange, add_comm]

omit [IsStrictOrderedRing F] in
/-- Per nonzero pivot with r rows below it, the update costs r divisions and
r² each of products and subtractions. Zero columns skip all three. -/
theorem partialPivotLU_counts (A : Matrix (Fin n) (Fin n) F) :
    let s := partialPivotLU A
    let d := fun i : Fin n => if s.value.packed i i = 0 then 0 else n - 1 - i.val
    s.divs = ∑ i, d i ∧ s.muls = ∑ i, (d i) ^ 2 ∧ s.adds = s.muls := by
  induction n with
  | zero => simp [partialPivotLU]
  | succ n ih =>
    let s := tracedArgmax (fun i => |A i 0|) (0 :: (List.finRange n).map Fin.succ)
    let p := s.1.getD 0
    obtain ⟨hd, hm, ha⟩ := ih (reduce A p (scales A p))
    rw [partialPivotLU]
    dsimp only
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [assemble, of_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
      Nat.succ_sub_one, Nat.sub_zero,
      show ∀ i : Fin n, n - (i.val + 1) = n - 1 - i.val by intros; omega]
    unfold p s at hd hm ha
    rw [ha, hd, hm]
    exact ⟨add_comm _ _, add_comm _ _, rfl⟩

omit [IsStrictOrderedRing F] in
private theorem full_cost (A : Matrix (Fin n) (Fin n) F)
    (h : ∀ i, (partialPivotLU A).value.packed i i ≠ 0) :
    let t := partialPivotLU A
    6 * (t.muls + t.adds + t.divs) + 3 * n ^ 2 + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp [partialPivotLU]
  | succ n ih =>
    rw [partialPivotLU] at h ⊢
    let s := tracedArgmax (fun i => |A i 0|) (0 :: (List.finRange n).map Fin.succ)
    let p := s.1.getD 0
    have hz : A p 0 ≠ 0 := by simpa [assemble, p, s] using h 0
    have ht := ih (reduce A p (scales A p)) (fun i => by
      simpa [assemble, p, s] using h i.succ)
    unfold p s at hz ht
    simp only [hz, ite_false]
    linarith

/-- The cubic work polynomial for a nonsingular input, without any leading-minor
hypothesis. Search comparisons and row swaps are outside the scalar count. -/
theorem partialPivotLU_flops (A : Matrix (Fin n) (Fin n) F) (ha : A.det ≠ 0) :
    let t := partialPivotLU A
    6 * (t.muls + t.adds + t.divs) + 3 * n ^ 2 + n = 4 * n ^ 3 := by
  let P := (partialPivotLU A).value
  have hd := congrArg Matrix.det (partialPivotLU_spec A).1
  rw [det_mul_of_unitLower_upper (packedLower_isLowerTriangular _)
    (fun i => by simp [packedLower]) (packedUpper_isUpperTriangular _), det_permute] at hd
  have hv : ∏ i, packedUpper P.packed i i ≠ 0 := by
    unfold P
    rw [hd]
    exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign (partialPivotLU A).value.rows).ne_zero) ha
  apply full_cost
  intro i
  simpa [packedUpper, P] using Finset.prod_ne_zero_iff.mp hv i (Finset.mem_univ _)

omit [IsStrictOrderedRing F] in
theorem partialPivotLU_zero (A : Matrix (Fin 0) (Fin 0) F) :
    partialPivotLU A = ⟨⟨1, A, 0⟩, 0, 0, 0⟩ := by rw [partialPivotLU]

omit [IsStrictOrderedRing F] in
/-- The pivot comes first in the row permutation. Remaining rows undergo the
same trailing permutation in the first column as in the reduced matrix. -/
theorem partialPivotLU_succ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    let s := tracedArgmax (fun i => |A i 0|) (0 :: (List.finRange n).map Fin.succ)
    let p := s.1.getD 0
    let c := fun i : Fin n => if A p 0 = 0 then 0 else A (swap 0 p i.succ) 0 / A p 0
    let B := Matrix.of fun i j : Fin n =>
      if A p 0 = 0 then A (swap 0 p i.succ) j.succ
      else A (swap 0 p i.succ) j.succ - c i * A p j.succ
    let t := partialPivotLU B
    let d := if A p 0 = 0 then 0 else n
    partialPivotLU A =
      ⟨⟨Perm.decomposeFin.symm (p, t.value.rows),
        Matrix.of (Fin.cons (A p) fun i => Fin.cons (c (t.value.rows i)) (t.value.packed i)),
        s.2 + t.value.comparisons⟩, t.muls + d ^ 2, t.adds + d ^ 2, t.divs + d⟩ := by
  rw [partialPivotLU]
  simp only [reduce, scales, assemble, Fin.getElem_fin, Vector.getElem_ofFn]

end Cslib.LinearAlgebra
