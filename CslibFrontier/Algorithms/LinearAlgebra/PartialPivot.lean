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

open Matrix Equiv Query FlopQuery

/-- Packed factors with the row permutation in gather order and pivot comparisons. -/
structure PivotLU (F : Type*) (n : ℕ) where
  /-- Row i of the permuted input comes from this original row. -/
  rows : Perm (Fin n)
  /-- Strict lower multipliers and the upper triangle. -/
  packed : Matrix (Fin n) (Fin n) F
  /-- Magnitude comparisons in pivot searches. -/
  comparisons : ℕ

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

private def scales (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (p : Fin (n + 1)) :=
  fun i : Fin n => if A p 0 = 0 then 0 else A (swap 0 p i.succ) 0 / A p 0

private def reduce (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (p : Fin (n + 1)) (c : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j =>
    if A p 0 = 0 then A (swap 0 p i.succ) j.succ
    else A (swap 0 p i.succ) j.succ - c i * A p j.succ

private def assemble (r : Fin (n + 1) → F) (p : Fin (n + 1)) (c : Fin n → F)
    (w : ℕ) (Q : PivotLU F n) : PivotLU F (n + 1) :=
  ⟨Perm.decomposeFin.symm (p, Q.rows),
    Matrix.of (Fin.cons r fun i => Fin.cons (c (Q.rows i)) (Q.packed i)), w + Q.comparisons⟩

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
        Fin.succ_inj, submatrix_apply, id_eq,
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

section
variable {K : Type} [Zero K] [LinearOrder K]

private def scaleQueries (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (p : Fin (n + 1)) :=
  FreeM.tabulate n fun i =>
    if A p 0 = 0 then pure 0 else FreeM.lift (FlopQuery.div (A (swap 0 p i.succ) 0) (A p 0))

private def reduceQueries (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (p : Fin (n + 1)) (c : Fin n → K) :=
  FreeM.tabulateMatrix n n fun i j => do
    if A p 0 = 0 then return A (swap 0 p i.succ) j.succ
    let u ← FreeM.lift (FlopQuery.arith (.mul (c i) (A p j.succ)))
    FreeM.lift (.arith (.sub (A (swap 0 p i.succ) j.succ) u))

/-- Eliminate each nonzero column after swapping a maximum-magnitude entry to
the diagonal. The comparisons count excludes equality tests and absolute values. -/
def partialPivotLU [Neg K] : {m : ℕ} → Matrix (Fin m) (Fin m) K →
    FreeM (FlopQuery K) (PivotLU K m)
  | 0, A => pure ⟨1, A, 0⟩
  | m + 1, A => do
    let s := tracedArgmax (fun i => max (A i 0) (-(A i 0)))
      (0 :: (List.finRange m).map Fin.succ)
    let p := s.1.getD 0
    let c ← scaleQueries A p
    let B ← reduceQueries A p c
    return assemble (A p) p c s.2 (← partialPivotLU B)

end

omit [IsStrictOrderedRing F] in
private theorem scale_eval (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (p : Fin (n + 1)) :
    (scaleQueries A p).eval honest = scales A p := by
  unfold scales
  by_cases h : A p 0 = 0 <;> simp [scaleQueries, FreeM.eval_tabulate, h, honest]

omit [IsStrictOrderedRing F] in
private theorem reduce_eval (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (p : Fin (n + 1)) (c : Fin n → F) :
    (reduceQueries A p c).eval honest = reduce A p c := by
  by_cases h : A p 0 = 0 <;>
    simp [reduceQueries, FreeM.eval_tabulateMatrix, reduce, h, honest, ArithQuery.honest]

omit [IsStrictOrderedRing F] in
private theorem pivot_eval (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    let s := tracedArgmax (fun i => |A i 0|) (0 :: (List.finRange n).map Fin.succ)
    let p := s.1.getD 0
    (partialPivotLU A).eval honest = assemble (A p) p (scales A p) s.2
      ((partialPivotLU (reduce A p (scales A p))).eval honest) := by
  rw [partialPivotLU]
  simp only [FreeM.eval_bind, FreeM.eval_pure, scale_eval, reduce_eval, abs_eq_max_neg]

omit [IsStrictOrderedRing F] in
private theorem pivot_cost (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (a m d : ℕ) :
    let s := tracedArgmax (fun i => |A i 0|) (0 :: (List.finRange n).map Fin.succ)
    let p := s.1.getD 0
    let r := if A p 0 = 0 then 0 else n
    (partialPivotLU A).cost honest (weight a m d) =
      r * d + r ^ 2 * (a + m) +
        (partialPivotLU (reduce A p (scales A p))).cost honest (weight a m d) := by
  rw [partialPivotLU]
  simp only [FreeM.cost_bind, FreeM.cost_pure, scale_eval, reduce_eval, add_zero, abs_eq_max_neg]
  split_ifs with h <;>
    simp [scaleQueries, reduceQueries, FreeM.cost_tabulate, FreeM.cost_tabulateMatrix, h,
      weight, ArithQuery.weight]
  ring

/-- Equation (3.4.3) and the multiplier bound, including all-zero active columns. -/
theorem partialPivotLU_spec (A : Matrix (Fin n) (Fin n) F) :
    let P := ((partialPivotLU A).eval honest)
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
    rw [pivot_eval]
    exact ⟨assemble_mul A p hp s.2 _ ht.1, assemble_bound A p hp s.2 _ ht.2⟩

omit [IsStrictOrderedRing F] in
theorem partialPivotLU_comparisons (A : Matrix (Fin n) (Fin n) F) :
    ((partialPivotLU A).eval honest).comparisons = n * (n - 1) / 2 := by
  rw [← Finset.sum_range_id]
  induction n with
  | zero => simp [partialPivotLU]
  | succ n ih =>
    rw [pivot_eval, Finset.sum_range_succ]
    simp only [assemble, ih, tracedArgmax_eq, List.length_map, List.length_finRange, add_comm]

omit [IsStrictOrderedRing F] in
/-- Per nonzero pivot with r rows below it, the update costs r divisions and
r² each of products and subtractions. Zero columns skip all three. -/
theorem partialPivotLU_counts (A : Matrix (Fin n) (Fin n) F) :
    let P := (partialPivotLU A).eval honest
    let r := fun i : Fin n => if P.packed i i = 0 then 0 else n - 1 - i.val
    ∀ a m d, (partialPivotLU A).cost honest (weight a m d) =
      (∑ i, r i) * d + (∑ i, (r i) ^ 2) * (a + m) := by
  induction n with
  | zero => simp [partialPivotLU]
  | succ n ih =>
    intro P r a m d
    unfold r P
    rw [pivot_eval, pivot_cost, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [assemble, of_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
      Nat.succ_sub_one, Nat.sub_zero, ih,
      show ∀ i : Fin n, n - (i.val + 1) = n - 1 - i.val by intros; omega]
    ring

omit [IsStrictOrderedRing F] in
private theorem full_cost (A : Matrix (Fin n) (Fin n) F)
    (h : ∀ i, ((partialPivotLU A).eval honest).packed i i ≠ 0) :
    6 * (partialPivotLU A).cost honest (weight 1 1 1) + 3 * n ^ 2 + n = 4 * n ^ 3 := by
  induction n with
  | zero => simp [partialPivotLU]
  | succ n ih =>
    rw [pivot_eval] at h
    rw [pivot_cost]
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
    6 * (partialPivotLU A).cost honest (weight 1 1 1) + 3 * n ^ 2 + n = 4 * n ^ 3 := by
  let P := ((partialPivotLU A).eval honest)
  have hd := congrArg Matrix.det (partialPivotLU_spec A).1
  rw [det_mul_of_unitLower_upper (packedLower_isLowerTriangular _)
    (fun i => by simp [packedLower]) (packedUpper_isUpperTriangular _), det_permute] at hd
  have hv : ∏ i, packedUpper P.packed i i ≠ 0 := by
    unfold P
    rw [hd]
    exact mul_ne_zero
      (by exact_mod_cast (Equiv.Perm.sign ((partialPivotLU A).eval honest).rows).ne_zero) ha
  apply full_cost
  intro i
  simpa [packedUpper, P] using Finset.prod_ne_zero_iff.mp hv i (Finset.mem_univ _)

omit [IsStrictOrderedRing F] in
theorem partialPivotLU_zero (A : Matrix (Fin 0) (Fin 0) F) :
    partialPivotLU A = pure ⟨1, A, 0⟩ := by rw [partialPivotLU]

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
    let t := (partialPivotLU B).eval honest
    let r := if A p 0 = 0 then 0 else n
    (partialPivotLU A).eval honest =
      ⟨Perm.decomposeFin.symm (p, t.rows),
        Matrix.of (Fin.cons (A p) fun i => Fin.cons (c (t.rows i)) (t.packed i)),
        s.2 + t.comparisons⟩ ∧
      ∀ a m d, (partialPivotLU A).cost honest (weight a m d) =
        r * d + r ^ 2 * (a + m) + (partialPivotLU B).cost honest (weight a m d) :=
  ⟨pivot_eval A, pivot_cost A⟩

end Cslib.LinearAlgebra
