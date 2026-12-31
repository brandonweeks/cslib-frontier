/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.ForwardSubstitution
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.GershgorinAndMMatrix
public import Mathlib.LinearAlgebra.Matrix.Block
import CslibFrontier.Algorithms.LinearAlgebra.LUUniqueness
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Packed outer product LU

[GolubVanLoan2013], §3.2, Theorem 3.2.1 and Algorithm 3.2.1, pp. 114 and 116.
Store the strict lower part of the unit lower factor below the diagonal of the
upper factor. A zero last pivot requires no division and is accepted.
`packedLUCounted_eq` relates vector tabulation to this exact recurrence, and
`packedLUCounted_flops` derives the finite scalar operation count on success.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix GershgorinAndMMatrix
open Cslib.ForMathlib.Matrix (det_eq_pivot_mul_schur)

variable {F : Type*} [Field F] {n : ℕ}

/-- Extract the unit lower factor, supplying its implicit diagonal. -/
def packedLower (P : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if j < i then P i j else if i = j then 1 else 0

/-- Extract the upper factor, including its diagonal. -/
def packedUpper (P : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if j < i then 0 else P i j

private def trailing (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ

private def packColumn (r : Fin (n + 1) → F) (c : Fin n → F) (P : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (Fin.cons r (fun i => Fin.cons (c i) (P i)))

private def pack (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (P : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  packColumn (A 0) (fun i => A i.succ 0 / A 0 0) P

variable [DecidableEq F]

/-- Eliminate a column by dividing its tail by the pivot, then subtract the
outer product from the trailing block and recurse. Reject only zero pivots
with a nonempty column tail. -/
def packedLU : {m : ℕ} → Matrix (Fin m) (Fin m) F → Option (Matrix (Fin m) (Fin m) F)
  | 0, A => some A
  | m + 1, A =>
    if m ≠ 0 ∧ A 0 0 = 0 then none
    else (packedLU (trailing A)).map (pack A)

omit [DecidableEq F] in
private theorem pack_mul (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (P : Matrix (Fin n) (Fin n) F) (hp : n ≠ 0 → A 0 0 ≠ 0)
    (h : packedLower P * packedUpper P = trailing A) :
    packedLower (pack A P) * packedUpper (pack A P) = A := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero => simp [packedLower, packedUpper, pack, packColumn,
      show ∀ i : Fin n, 0 ≠ i.succ from fun i => (Fin.succ_ne_zero i).symm]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [packedLower, packedUpper, pack, packColumn,
        div_mul_cancel₀ _ (hp (Fin.pos i).ne')]
    | succ j =>
      have hij := congrArg (fun M : Matrix (Fin n) (Fin n) F => M i j) h
      simp only [Matrix.mul_apply, trailing, of_apply] at hij
      simp only [packedLower, packedUpper, pack, packColumn, of_apply, Fin.cons_succ, Fin.cons_zero,
        Fin.succ_lt_succ_iff, Fin.succ_inj, Fin.succ_pos, ite_true, Fin.not_lt_zero,
        ite_false] at hij ⊢
      rw [hij, add_sub_cancel]

omit [DecidableEq F] in
private theorem proper_step (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    (∀ k : Fin (n + 1), k.val + 1 < n + 1 → sylvesterLeadingMinor A k ≠ 0) ↔
      (n ≠ 0 → A 0 0 ≠ 0) ∧
      ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor (trailing A) k ≠ 0 := by
  have hzero : sylvesterLeadingMinor A 0 = A 0 0 := by
    change (A.submatrix (fun r : Fin 1 => (⟨r.val, by omega⟩ : Fin (n + 1)))
      (fun c : Fin 1 => (⟨c.val, by omega⟩ : Fin (n + 1)))).det = _
    rw [Matrix.det_fin_one]
    rfl
  have hstep (k : Fin n) (hp : A 0 0 ≠ 0) :
      sylvesterLeadingMinor A k.succ = A 0 0 * sylvesterLeadingMinor (trailing A) k := by
    let B : Matrix (Fin (k.val + 1 + 1)) (Fin (k.val + 1 + 1)) F :=
      A.submatrix (fun a => ⟨a.val, by omega⟩) (fun b => ⟨b.val, by omega⟩)
    change B.det = _
    rw [det_eq_pivot_mul_schur B hp]
    simp only [trailing, div_eq_mul_inv]
    rfl
  constructor
  · intro h
    have hp : n ≠ 0 → A 0 0 ≠ 0 := fun hn => hzero ▸ h 0 (by simp; omega)
    refine ⟨hp, fun k hk => ?_⟩
    have he := h k.succ (Nat.succ_lt_succ hk)
    rw [hstep k (hp (Fin.pos k).ne')] at he
    exact right_ne_zero_of_mul he
  · rintro ⟨hp, ht⟩ k
    cases k using Fin.cases with
    | zero =>
      rw [hzero]
      intro h
      exact hp (by simp at h; omega)
    | succ k =>
      intro h
      have he := hp (Fin.pos k).ne'
      rw [hstep k he]
      exact mul_ne_zero he (ht k (Nat.lt_of_succ_lt_succ h))

/-- Exactly the proper leading minors control success. A failed test signals
breakdown of this unpivoted algorithm, not necessarily singularity of the input. -/
theorem packedLU_isSome_iff (A : Matrix (Fin n) (Fin n) F) :
    (packedLU A).isSome ↔
      ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0 := by
  induction n with
  | zero => simp [packedLU]
  | succ n ih =>
    rw [proper_step, packedLU]
    by_cases h : n ≠ 0 ∧ A 0 0 = 0
    · simp [h]
    · simp only [h, ite_false, Option.isSome_map, ih]
      exact (and_iff_right (fun hn he => h ⟨hn, he⟩)).symm

/-- The successful packed output contains a unit lower factor and an upper
factor whose product reconstructs the input, even when its last pivot is zero. -/
theorem packedLU_spec (A P : Matrix (Fin n) (Fin n) F) (h : packedLU A = some P) :
    (packedLower P).IsLowerTriangular ∧ (∀ i, packedLower P i i = 1) ∧
      (packedUpper P).IsUpperTriangular ∧ packedLower P * packedUpper P = A := by
  refine ⟨?_, fun i => by simp [packedLower], ?_, ?_⟩
  · intro i j hij
    have ht : i < j := hij
    simp [packedLower, ht.not_gt, ht.ne]
  · intro i j hij
    have ht : j < i := hij
    simp [packedUpper, ht]
  · induction n with
    | zero => exact Subsingleton.elim _ _
    | succ n ih =>
      rw [packedLU] at h
      split at h
      · contradiction
      · rename_i hp
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
        exact pack_mul A Q (fun hn he => hp ⟨hn, he⟩) (ih _ _ hQ)

/-- Theorem 3.2.1 for the actual output of Algorithm 3.2.1. The last pivot may
vanish. The determinant formula still holds, and nonsingularity gives uniqueness
among all unit lower and upper factorizations. -/
theorem packedLU_factorization (A : Matrix (Fin n) (Fin n) F)
    (h : ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0) :
    ∃ P, packedLU A = some P ∧
      (packedLower P).IsLowerTriangular ∧ (∀ i, packedLower P i i = 1) ∧
      (packedUpper P).IsUpperTriangular ∧ packedLower P * packedUpper P = A ∧
      A.det = ∏ i, packedUpper P i i ∧
      (A.det ≠ 0 → ∀ L U : Matrix (Fin n) (Fin n) F,
        L.IsLowerTriangular → (∀ i, L i i = 1) → U.IsUpperTriangular → L * U = A →
        L = packedLower P ∧ U = packedUpper P) := by
  obtain ⟨P, hp⟩ := Option.isSome_iff_exists.mp ((packedLU_isSome_iff A).mpr h)
  obtain ⟨hl, hd, hu, he⟩ := packedLU_spec A P hp
  refine ⟨P, hp, hl, hd, hu, he, ?_, ?_⟩
  · rw [← he, det_mul_of_unitLower_upper hl hd hu]
  · intro hn L U hL hD hU hLU
    exact lu_unique hL hD hU hl hd hu (hLU.trans he.symm) (hLU.symm ▸ hn)

/-- Later columns cannot affect any entry packed into a leading block. -/
theorem packedLU_leadingBlock (A P : Matrix (Fin n) (Fin n) F) (h : packedLU A = some P)
    {m : ℕ} (hm : m ≤ n) :
    packedLU (A.submatrix (Fin.castLE hm) (Fin.castLE hm)) =
      some (P.submatrix (Fin.castLE hm) (Fin.castLE hm)) := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst m
    rw [packedLU]
    exact congrArg some (Subsingleton.elim _ _)
  | succ n ih =>
    cases m with
    | zero =>
      rw [packedLU]
      exact congrArg some (Subsingleton.elim _ _)
    | succ m =>
      rw [packedLU] at h
      split at h
      · contradiction
      · rename_i hp
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
        have ht : ¬(m ≠ 0 ∧ A.submatrix (Fin.castLE hm) (Fin.castLE hm) 0 0 = 0) :=
          fun e => hp ⟨by omega, e.2⟩
        rw [packedLU, ite_eq_right ht]
        have hb := ih _ _ hQ (Nat.le_of_succ_le_succ hm)
        change packedLU (trailing (A.submatrix (Fin.castLE hm) (Fin.castLE hm))) = _ at hb
        rw [hb, Option.map_some]
        congr 1
        ext i j
        cases i using Fin.cases with
        | zero => rfl
        | succ i => cases j using Fin.cases <;> rfl

/-- Equation (3.2.6), P3.2.1. Stop after k.val eliminations, before testing
the next pivot. The last diagonal entry may vanish and later steps may fail. -/
theorem packedLU_pivot_product (A : Matrix (Fin n) (Fin n) F) (k : Fin n)
    (P : Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) F)
    (h : packedLU (A.submatrix (Fin.castLE k.isLt) (Fin.castLE k.isLt)) = some P) :
    sylvesterLeadingMinor A k = ∏ i, P i i := by
  obtain ⟨hl, hd, hu, he⟩ := packedLU_spec _ P h
  change (A.submatrix (Fin.castLE k.isLt) (Fin.castLE k.isLt)).det = _
  rw [← he, det_mul_of_unitLower_upper hl hd hu]
  simp [packedUpper]

/-- The prefix ending at k is defined exactly when all earlier pivots can be used.
No condition on the minor at k or on any larger minor is required. -/
theorem packedLU_leadingBlock_isSome_iff (A : Matrix (Fin n) (Fin n) F) (k : Fin n) :
    (packedLU (A.submatrix (Fin.castLE k.isLt) (Fin.castLE k.isLt))).isSome ↔
      ∀ j : Fin n, j < k → sylvesterLeadingMinor A j ≠ 0 := by
  rw [packedLU_isSome_iff]
  constructor
  · intro h j hj
    exact h ⟨j.val, by omega⟩ (by simp; omega)
  · intro h j hj
    exact h ⟨j.val, by omega⟩ (show j.val < k.val by omega)

/-- Every leading minor is a product of the corresponding diagonal prefix
of the single packed result. -/
theorem packedLU_leadingMinor (A P : Matrix (Fin n) (Fin n) F) (h : packedLU A = some P)
    (k : Fin n) :
    sylvesterLeadingMinor A k =
      ∏ i : Fin (k.val + 1), P (i.castLE k.isLt) (i.castLE k.isLt) :=
  packedLU_pivot_product A k _ (packedLU_leadingBlock A P h k.isLt)

/-- A packed factorization with usable divisors guarantees successful elimination. -/
theorem packedLU_isSome_of_factors (A P : Matrix (Fin n) (Fin n) F)
    (he : packedLower P * packedUpper P = A) (hp : ∀ i : Fin n, i.val + 1 < n → P i i ≠ 0) :
    (packedLU A).isSome := by
  induction n with
  | zero => simp [packedLU]
  | succ n ih =>
    subst A
    have h0 : (packedLower P * packedUpper P) 0 0 = P 0 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, packedLower, packedUpper]
    have hn : n ≠ 0 → P 0 0 ≠ 0 := fun h => hp 0 (by simp [Nat.pos_of_ne_zero h])
    rw [packedLU, ite_eq_right (fun h => hn h.1 (h0.symm.trans h.2)), Option.isSome_map]
    refine ih _ (P.submatrix Fin.succ Fin.succ) ?_ (fun i hi => hp i.succ (Nat.succ_lt_succ hi))
    ext i j
    simp [trailing, Matrix.mul_apply, Fin.sum_univ_succ, packedLower, packedUpper,
      mul_div_cancel_right₀ _ (hn (Fin.pos i).ne'), fun k : Fin n => (Fin.succ_ne_zero k).symm]

/-- Successful elimination uses only nonzero pivots. The last diagonal entry is never a divisor. -/
theorem packedLU_pivot_ne_zero (A P : Matrix (Fin n) (Fin n) F) (h : packedLU A = some P)
    (k : Fin n) (hk : k.val + 1 < n) : P k k ≠ 0 := by
  have hm := (packedLU_isSome_iff A).mp (by simp [h]) k hk
  rw [packedLU_leadingMinor A P h k] at hm
  exact (Finset.prod_ne_zero_iff.mp hm) (Fin.last k.val) (Finset.mem_univ _)

example :
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![1, 2, 3; 2, 4, 7; 3, 5, 3]
    let e := Fin.castLE (show 2 ≤ 3 by decide)
    (packedLU (A.submatrix e e)).isSome ∧
      packedLU A = none := by
    dsimp only
    constructor
    · norm_num [packedLU, trailing, Fin.castLE]
    · norm_num [packedLU, trailing]

/-! ## Materialized arithmetic schedule

Each cell records the scalar operations that produced it. Tabulation saves the computed
cells before reading their values and counters. Index arithmetic, allocations, copies,
tests and the cost of reading an input entry are outside the scalar arithmetic model.
-/

private def tabulate {α : Type*} (f : Fin n → FlopCount α) : FlopCount (Vector α n) :=
  let v := Vector.ofFn f
  ⟨v.map FlopCount.value, ∑ i : Fin n, v[i].muls, ∑ i : Fin n, v[i].adds,
    ∑ i : Fin n, v[i].divs⟩

/-- Outer-product LU with the multipliers and updated trailing matrix saved as vectors.
The strict lower output reads the same multipliers that formed the trailing matrix.
Only successful runs report counts. -/
def packedLUCounted : {m : ℕ} → Matrix (Fin m) (Fin m) F →
    Option (FlopCount (Matrix (Fin m) (Fin m) F))
  | 0, A => some ⟨A, 0, 0, 0⟩
  | m + 1, A => do
    if m ≠ 0 ∧ A 0 0 = 0 then none
    else
      let c := tabulate fun i : Fin m => ⟨A i.succ 0 / A 0 0, 0, 0, 1⟩
      let B := tabulate fun i : Fin m => tabulate fun j : Fin m =>
        ⟨A i.succ j.succ - c.value[i] * A 0 j.succ, 1, 1, 0⟩
      let p ← packedLUCounted (Matrix.of fun i j : Fin m => B.value[i][j])
      return ⟨packColumn (A 0) (fun i => c.value[i]) p.value,
        p.muls + c.muls + B.muls, p.adds + c.adds + B.adds, p.divs + c.divs + B.divs⟩

/-- Materialization preserves both pivot failures and the exact packed matrix.
At each successful pivot with a tail of length `k` there are `k` divisions,
`k²` multiplications and `k²` subtractions. -/
theorem packedLUCounted_eq (A : Matrix (Fin n) (Fin n) F) :
    packedLUCounted A = (packedLU A).map (fun P =>
      ⟨P, ∑ k ∈ Finset.range n, k ^ 2, ∑ k ∈ Finset.range n, k ^ 2,
        ∑ k ∈ Finset.range n, k⟩) := by
  induction n with
  | zero => simp [packedLUCounted, packedLU]
  | succ n ih =>
    rw [packedLUCounted, packedLU]
    split_ifs
    · rfl
    simp only [tabulate, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, add_zero,
      Finset.sum_range_succ, sq, Fin.eta]
    rw [ih, show (Matrix.of fun i j : Fin n =>
      A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ) = trailing A from rfl]
    cases packedLU (trailing A) <;> simp [sq, pack]

/-- Exact operation counts for the computed factors, including a singular last pivot.
The polynomial identity makes the leading term `2n³/3` on p. 116 precise. -/
theorem packedLUCounted_flops (A : Matrix (Fin n) (Fin n) F)
    (h : ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0) :
    ∃ s, packedLUCounted A = some s ∧ packedLower s.value * packedUpper s.value = A ∧
      s.muls = n * (n - 1) * (2 * n - 1) / 6 ∧ s.adds = s.muls ∧
      s.divs = n * (n - 1) / 2 ∧
      6 * (s.muls + s.adds + s.divs) + 3 * n ^ 2 + n = 4 * n ^ 3 := by
  have hs (m : ℕ) :
      6 * (∑ k ∈ Finset.range m, k ^ 2) + 3 * m ^ 2 = 2 * m ^ 3 + m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith
  obtain ⟨P, hp, _, _, _, he, _⟩ := packedLU_factorization A h
  rw [packedLUCounted_eq, hp]
  refine ⟨_, rfl, he, ?_, rfl, Finset.sum_range_id n, ?_⟩
  · change ∑ k ∈ Finset.range n, k ^ 2 = _
    have ht : n * (n - 1) * (2 * n - 1) + 3 * n ^ 2 = 2 * n ^ 3 + n := by
      cases n with
      | zero => rfl
      | succ n =>
        rw [Nat.add_sub_cancel, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
        ring
    have := hs n
    omega
  · change 6 * ((∑ k ∈ Finset.range n, k ^ 2) + (∑ k ∈ Finset.range n, k ^ 2) +
      ∑ k ∈ Finset.range n, k) + 3 * n ^ 2 + n = 4 * n ^ 3
    have hd : (∑ k ∈ Finset.range n, k) * 2 + n = n ^ 2 := by
      rw [Finset.sum_range_id_mul_two, sq]
      cases n with
      | zero => rfl
      | succ n => exact (Nat.mul_succ _ n).symm
    have := hs n
    omega

private example : (packedLUCounted !![(1 : ℚ), 2; 3, 6]).map
    (fun s => s.muls + s.adds + s.divs) = some 3 := by
  decide +kernel

private example : (packedLUCounted !![(0 : ℚ), 1; 1, 0]).isNone := by decide +kernel

private example : (packedLUCounted (0 : Matrix (Fin 0) (Fin 0) ℚ)).map
    (fun s => s.muls + s.adds + s.divs) = some 0 := by
  decide +kernel

private example : (packedLU !![(1 : ℚ), 2; 3, 6]).isSome := by decide +kernel

private example : (packedLU !![(0 : ℚ), 1; 1, 0]).isNone := by decide +kernel

private example : (packedLU (0 : Matrix (Fin 0) (Fin 0) ℚ)).isSome := by decide

end Cslib.LinearAlgebra
