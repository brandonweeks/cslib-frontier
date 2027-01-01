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
public import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
import CslibFrontier.Algorithms.LinearAlgebra.LUUniqueness
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Packed outer product LU

[GolubVanLoan2013], §3.2, Theorem 3.2.1 and Algorithm 3.2.1, pp. 114 and 116.
Store the strict lower part of the unit lower factor below the diagonal of the
upper factor. A zero last pivot requires no division and is accepted.
`packedLUCounted_eq` relates query tabulation to this exact recurrence, and
`packedLUCounted_flops` derives the finite scalar operation count on success.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix GershgorinAndMMatrix
open Cslib.ForMathlib.Matrix (det_eq_pivot_mul_schur)

variable {F : Type*} {n : ℕ}

/-- Extract the unit lower factor, supplying its implicit diagonal. -/
@[expose] def packedLower [Zero F] [One F] (P : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if j < i then P i j else if i = j then 1 else 0

/-- Extract the upper factor, including its diagonal. -/
@[expose] def packedUpper [Zero F] (P : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if j < i then 0 else P i j

theorem packedLower_isLowerTriangular [Zero F] [One F] (P : Matrix (Fin n) (Fin n) F) :
    (packedLower P).IsLowerTriangular := by
  intro i j hij
  have ht : i < j := hij
  simp [packedLower, ht.not_gt, ht.ne]

theorem packedUpper_isUpperTriangular [Zero F] (P : Matrix (Fin n) (Fin n) F) :
    (packedUpper P).IsUpperTriangular := by
  intro i j hij
  have ht : j < i := hij
  simp [packedUpper, ht]

variable [Field F]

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

theorem packedLU_zero (A : Matrix (Fin 0) (Fin 0) F) : packedLU A = some A := by
  rw [packedLU]

/-- Packed elimination keeps the first row and writes the multipliers below the pivot. -/
theorem packedLU_succ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    packedLU A = if n ≠ 0 ∧ A 0 0 = 0 then none else
      (packedLU (Matrix.of fun i j : Fin n =>
        A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ)).map
          (fun P => Matrix.of (Fin.cons (A 0) (fun i => Fin.cons (A i.succ 0 / A 0 0) (P i)))) := by
  rw [packedLU]
  rfl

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
  refine ⟨packedLower_isLowerTriangular P, fun i => by simp [packedLower],
    packedUpper_isUpperTriangular P, ?_⟩
  · induction n with
    | zero => exact Subsingleton.elim _ _
    | succ n ih =>
      rw [packedLU] at h
      split at h
      · contradiction
      · rename_i hp
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
        exact pack_mul A Q (fun hn he => hp ⟨hn, he⟩) (ih _ _ hQ)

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

/-- Theorem 3.2.1 for the actual output of Algorithm 3.2.1. The last pivot may
vanish. The determinant formula still holds, as does uniqueness
among all unit lower and upper factorizations. -/
theorem packedLU_factorization (A : Matrix (Fin n) (Fin n) F)
    (h : ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0) :
    ∃ P, packedLU A = some P ∧
      (packedLower P).IsLowerTriangular ∧ (∀ i, packedLower P i i = 1) ∧
      (packedUpper P).IsUpperTriangular ∧ packedLower P * packedUpper P = A ∧
      A.det = ∏ i, packedUpper P i i ∧
      (∀ L U : Matrix (Fin n) (Fin n) F,
        L.IsLowerTriangular → (∀ i, L i i = 1) → U.IsUpperTriangular → L * U = A →
        L = packedLower P ∧ U = packedUpper P) := by
  obtain ⟨P, hp⟩ := Option.isSome_iff_exists.mp ((packedLU_isSome_iff A).mpr h)
  obtain ⟨hl, hd, hu, he⟩ := packedLU_spec A P hp
  refine ⟨P, hp, hl, hd, hu, he, ?_, ?_⟩
  · rw [← he, det_mul_of_unitLower_upper hl hd hu]
  · intro L U hL hD hU hLU
    have hpiv (j : Fin n) (hj : j.val + 1 < n) : packedUpper P j j ≠ 0 := by
      simpa [packedUpper] using packedLU_pivot_ne_zero A P hp j hj
    obtain ⟨rfl, rfl⟩ := lu_unique hl hd hu hL hD hU (he.trans hLU.symm) hpiv
    exact ⟨rfl, rfl⟩

example :
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![1, 2, 3; 2, 4, 7; 3, 5, 3]
    let e := Fin.castLE (show 2 ≤ 3 by decide)
    (packedLU (A.submatrix e e)).isSome ∧
      packedLU A = none := by
    dsimp only
    constructor
    · norm_num [packedLU, trailing, Fin.castLE]
    · norm_num [packedLU, trailing]

/-! ## Arithmetic query schedule

Tabulate the multipliers once and reuse them in the trailing block and packed output.
Index arithmetic, allocations, copies, tests and input reads are outside the scalar model.
-/

section
open Query FlopQuery

/-- Outer-product elimination issuing every scalar operation as a query. -/
def packedLUCounted {K : Type} [Zero K] [DecidableEq K] :
    {m : ℕ} → Matrix (Fin m) (Fin m) K → FreeM (FlopQuery K) (Option (Matrix (Fin m) (Fin m) K))
  | 0, A => pure (some A)
  | m + 1, A => do
    if m ≠ 0 ∧ A 0 0 = 0 then return none
    let c ← FreeM.tabulate m fun i => FreeM.lift (FlopQuery.div (A i.succ 0) (A 0 0))
    let B ← FreeM.tabulateMatrix m m fun i j => do
      let p ← FreeM.lift (FlopQuery.arith (.mul (c i) (A 0 j.succ)))
      FreeM.lift (.arith (.sub (A i.succ j.succ) p))
    return (← packedLUCounted B).map (packColumn (A 0) c)

/-- At each successful pivot with a tail of length k there are k divisions,
k² multiplications and k² subtractions, independently of oracle answers. -/
theorem packedLUCounted_cost {K : Type} [Zero K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (o : {ι : Type} → FlopQuery K ι → ι) (a m d : ℕ)
    (h : ((packedLUCounted A).eval o).isSome) :
    (packedLUCounted A).cost o (weight a m d) =
      (∑ k ∈ Finset.range n, k ^ 2) * (a + m) + (∑ k ∈ Finset.range n, k) * d := by
  induction n with
  | zero => simp [packedLUCounted]
  | succ n ih =>
    rw [packedLUCounted] at h ⊢
    split_ifs at h ⊢
    · simp at h
    simp only [FreeM.eval_bind, FreeM.eval_pure, Option.isSome_map] at h
    simp only [FreeM.cost_bind, FreeM.cost_pure, add_zero, FreeM.cost_tabulate,
      FreeM.cost_tabulateMatrix, FreeM.cost_lift, weight, ArithQuery.weight,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ih _ h,
      Finset.sum_range_succ]
    ring

variable {K : Type} [Field K] [DecidableEq K]

/-- Honest evaluation preserves both pivot failures and the exact packed matrix. -/
theorem packedLUCounted_eq (A : Matrix (Fin n) (Fin n) K) :
    (packedLUCounted A).eval honest = packedLU A := by
  induction n with
  | zero => simp [packedLUCounted, packedLU]
  | succ n ih =>
    rw [packedLUCounted, packedLU]
    split_ifs
    · rfl
    simp only [FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_tabulate,
      FreeM.eval_tabulateMatrix, FreeM.eval_lift, honest, ArithQuery.honest, ih]
    rfl

/-- Exact operation counts for the computed factors, including a singular last pivot.
The polynomial identity makes the leading term `2n³/3` on p. 116 precise. -/
theorem packedLUCounted_flops (A : Matrix (Fin n) (Fin n) K)
    (h : ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0) :
    ∃ P, (packedLUCounted A).eval honest = some P ∧ packedLower P * packedUpper P = A ∧
      (∀ a m d, (packedLUCounted A).cost honest (weight a m d) =
        n * (n - 1) * (2 * n - 1) / 6 * (a + m) + n * (n - 1) / 2 * d) ∧
      6 * (packedLUCounted A).cost honest (weight 1 1 1) + 3 * n ^ 2 + n = 4 * n ^ 3 := by
  have hs (m : ℕ) :
      6 * (∑ k ∈ Finset.range m, k ^ 2) + 3 * m ^ 2 = 2 * m ^ 3 + m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith
  obtain ⟨P, hp, _, _, _, he, _⟩ := packedLU_factorization A h
  rw [packedLUCounted_eq, hp]
  have hc (a m d : ℕ) := packedLUCounted_cost A honest a m d (by rw [packedLUCounted_eq, hp]; rfl)
  refine ⟨_, rfl, he, ?_, ?_⟩
  · intro a m d
    rw [hc, Finset.sum_range_id]
    suffices (∑ k ∈ Finset.range n, k ^ 2) = n * (n - 1) * (2 * n - 1) / 6 by rw [this]
    have ht : n * (n - 1) * (2 * n - 1) + 3 * n ^ 2 = 2 * n ^ 3 + n := by
      cases n with
      | zero => rfl
      | succ n =>
        rw [Nat.add_sub_cancel, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
        ring
    have := hs n
    omega
  · rw [hc, Nat.mul_one, Nat.mul_two]
    have hd : (∑ k ∈ Finset.range n, k) * 2 + n = n ^ 2 := by
      rw [Finset.sum_range_id_mul_two, sq]
      cases n with
      | zero => rfl
      | succ n => exact (Nat.mul_succ _ n).symm
    have := hs n
    omega

private example : (packedLUCounted !![(1 : ℚ), 2; 3, 6]).cost honest (weight 1 1 1) = 3 := by
  decide +kernel

private example : (packedLUCounted !![(0 : ℚ), 1; 1, 0]).eval honest = none := by
  decide +kernel

private example : (packedLUCounted (0 : Matrix (Fin 0) (Fin 0) ℚ)).cost honest (weight 1 1 1) = 0 :=
  by decide +kernel

end

private example : (packedLU !![(1 : ℚ), 2; 3, 6]).isSome := by decide +kernel

private example : (packedLU !![(0 : ℚ), 1; 1, 0]).isNone := by decide +kernel

private example : (packedLU (0 : Matrix (Fin 0) (Fin 0) ℚ)).isSome := by decide

/-! ## Column-oriented gaxpy LU -/

open Finset

/-- Algorithm 3.2.2 through k columns. The packed zero matrix initially
represents the identity lower factor and a zero upper factor. -/
def gaxpyColumns (A : Matrix (Fin n) (Fin n) F) :
    (k : ℕ) → k ≤ n → Option (Matrix (Fin n) (Fin n) F)
  | 0, _ => some 0
  | k + 1, hk => do
    let B ← gaxpyColumns A k (by omega)
    let j : Fin n := ⟨k, hk⟩
    let z ← forwardSubstituteRows (packedLower B) (fun i => A i j) k (by omega)
    let v := fun i => A i j - ∑ t ∈ Iio j, B i t * z t
    let p := v j
    if k + 1 < n ∧ p = 0 then none
    else return Matrix.of fun i l =>
      if l ≠ j then B i l else if i < j then z i else if i = j then p else v i / p

omit [DecidableEq F] in
private theorem split_last_term (i : Fin n) (f : Fin n → F) (h : ∀ j, i < j → f j = 0) :
    ∑ j, f j = f i + ∑ j ∈ Iio i, f j := by
  rw [← sum_subset (subset_univ (insert i (Iio i))) (fun j _ hj => by
    simp only [mem_insert, mem_Iio, not_or] at hj
    exact h j (lt_of_le_of_ne (le_of_not_gt hj.2) (Ne.symm hj.1))), sum_insert (by simp)]

omit [DecidableEq F] in
private theorem gaxpy_entry (A P : Matrix (Fin n) (Fin n) F)
    (he : packedLower P * packedUpper P = A) (i j : Fin n) :
    A i j = (if j < i then P i j * P j j else P i j) +
      ∑ t ∈ Iio (min i j), P i t * P t j := by
  rw [← he, Matrix.mul_apply, split_last_term (min i j)]
  · congr 1
    · rcases lt_or_ge j i with h | h
      · simp [min_eq_right h.le, packedLower, packedUpper, h]
      · simp [min_eq_left h, packedLower, packedUpper, h.not_gt]
    · apply sum_congr rfl
      intro t ht
      obtain ⟨hi, hj⟩ := lt_min_iff.mp (mem_Iio.mp ht)
      simp [packedLower, packedUpper, hi, hj.not_gt]
  · intro t ht
    rcases min_lt_iff.mp ht with hi | hj
    · simp [packedLower, hi.not_gt, hi.ne]
    · simp [packedUpper, hj]

private theorem gaxpy_prefix (A B : Matrix (Fin n) (Fin n) F) (j : Fin n) :
    ∃ z, forwardSubstituteRows (packedLower B) (fun i => A i j) j.val j.isLt.le = some z ∧
      ∀ i, i < j → z i + ∑ t ∈ Iio i, B i t * z t = A i j := by
  have hl := packedLower_isLowerTriangular B
  have hs := forwardSubstituteRows_spec (packedLower B) (fun i => A i j) hl j.val j.isLt.le
  cases hz : forwardSubstituteRows (packedLower B) (fun i => A i j) j.val j.isLt.le with
  | none =>
    rw [hz] at hs
    obtain ⟨i, _, hi⟩ := hs
    simp [packedLower] at hi
  | some z =>
    rw [hz] at hs
    refine ⟨z, rfl, fun i hi => ?_⟩
    have eq := (hs.1 i hi).2
    change ∑ t, packedLower B i t * z t = A i j at eq
    rw [split_last_term i _ (fun t ht => by simp [packedLower, ht.not_gt, ht.ne])] at eq
    rw [← eq]
    simp only [packedLower, of_apply, lt_self_iff_false, ite_false, ite_true, one_mul]
    congr 1
    exact sum_congr rfl fun t ht => by simp [mem_Iio.mp ht]

/-- The first k columns agree with outer-product elimination. Later columns
are untouched. The reference output exists for nonzero proper leading minors. -/
theorem gaxpyColumns_spec (A P : Matrix (Fin n) (Fin n) F) (h : packedLU A = some P)
    (k : ℕ) (hk : k ≤ n) :
    gaxpyColumns A k hk = some (Matrix.of fun i l => if l.val < k then P i l else 0) := by
  induction k with
  | zero =>
    rw [gaxpyColumns]
    congr 1
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    let B := Matrix.of fun i l : Fin n => if l.val < k then P i l else 0
    have hb (i t : Fin n) (ht : t < j) : B i t = P i t := by
      simp [B, show t.val < k from ht]
    have he := (packedLU_spec A P h).2.2.2
    obtain ⟨z, hz, heq⟩ := gaxpy_prefix A B j
    have hs (i : Fin n) : i < j → z i = P i j := by
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        intro hij
        have eq := heq i hij
        rw [gaxpy_entry A P he i j, min_eq_left hij.le, ite_eq_right hij.not_gt] at eq
        have es : ∑ t ∈ Iio i, B i t * z t = ∑ t ∈ Iio i, P i t * P t j := by
          apply sum_congr rfl
          intro t ht
          have hi := mem_Iio.mp ht
          have hj := hi.trans hij
          rw [hb i t hj, ih t hi hj]
        rw [es] at eq
        exact add_right_cancel eq
    let v := fun i => A i j - ∑ t ∈ Iio j, B i t * z t
    have hv (i : Fin n) (hi : j ≤ i) : v i = if j < i then P i j * P j j else P i j := by
      unfold v
      rw [gaxpy_entry A P he i j, min_eq_right hi, sub_eq_iff_eq_add]
      congr 1
      apply sum_congr rfl
      intro t ht
      rw [hb i t (mem_Iio.mp ht), hs t (mem_Iio.mp ht)]
    have hp : v j = P j j := by simpa using hv j le_rfl
    have hn : ¬(k + 1 < n ∧ v j = 0) :=
      fun e => packedLU_pivot_ne_zero A P h j e.1 (hp.symm.trans e.2)
    rw [gaxpyColumns, ih]
    change (forwardSubstituteRows (packedLower B) (fun i => A i j) j.val j.isLt.le >>= _) = _
    rw [hz]
    simp only [bind, Option.bind]
    rw [ite_eq_right hn]
    apply congrArg some
    change Matrix.of (fun i l => if l ≠ j then B i l else if i < j then z i else
      if i = j then v j else v i / v j) = _
    ext i l
    by_cases hl : l = j
    · subst l
      rcases lt_trichotomy i j with hi | rfl | hi
      · simp [hs i hi, hi, show j.val = k from rfl]
      · simp [hp, show j.val = k from rfl]
      · have hnz := packedLU_pivot_ne_zero A P h j (by omega)
        have hv' : v i = P i j * P j j := by simpa [hi] using hv i hi.le
        simp [hi.not_gt, hi.ne', hv', hp, hnz, show j.val = k from rfl]
    · have hne : l.val ≠ k := fun e => hl (Fin.ext e)
      have eq : l.val ≤ k ↔ l.val < k := by omega
      simp [hl, B, eq]

private theorem gaxpy_sound (A P : Matrix (Fin n) (Fin n) F) (k : ℕ) (hk : k ≤ n)
    (h : gaxpyColumns A k hk = some P) :
    ∀ j : Fin n, j.val < k → (j.val + 1 < n → P j j ≠ 0) ∧
      ∀ i, (packedLower P * packedUpper P) i j = A i j := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    simp only [gaxpyColumns, bind, Option.bind_eq_some_iff] at h
    obtain ⟨B, hb, z, hz, h⟩ := h
    let j : Fin n := ⟨k, hk⟩
    let v := fun i => A i j - ∑ t ∈ Iio j, B i t * z t
    let C := Matrix.of fun i l => if l ≠ j then B i l else if i < j then z i else
      if i = j then v j else v i / v j
    change (if k + 1 < n ∧ v j = 0 then none else some C) = some P at h
    split at h
    · contradiction
    · rename_i hn
      have hh := Option.some.inj h
      subst P
      have old (i t : Fin n) (ht : t < j) : C i t = B i t := by simp [C, ht.ne]
      have top (t : Fin n) (ht : t < j) : C t j = z t := by simp [C, ht]
      have diag : C j j = v j := by simp [C]
      intro l hl
      rcases lt_or_eq_of_le (show l ≤ j from Nat.le_of_lt_succ hl) with hlj | rfl
      · obtain ⟨hp, he⟩ := ih _ _ hb l hlj
        refine ⟨by rwa [old _ _ hlj], fun i => ?_⟩
        rw [← he, gaxpy_entry _ C rfl, gaxpy_entry _ B rfl, old _ _ hlj, old _ _ hlj]
        congr 1
        apply sum_congr rfl
        intro t ht
        rw [old _ _ hlj, old _ _ ((lt_of_lt_of_le (mem_Iio.mp ht) (min_le_right _ _)).trans hlj)]
      · refine ⟨fun hlt => by rw [diag]; exact fun e => hn ⟨hlt, e⟩, fun i => ?_⟩
        rw [gaxpy_entry _ C rfl]
        have es : ∑ t ∈ Iio (min i j), C i t * C t j =
            ∑ t ∈ Iio (min i j), B i t * z t := by
          apply sum_congr rfl
          intro t ht
          have htj := lt_of_lt_of_le (mem_Iio.mp ht) (min_le_right _ _)
          rw [old _ _ htj, top _ htj]
        rw [es, diag]
        rcases lt_or_ge i j with hi | hi
        · obtain ⟨w, hw, he⟩ := gaxpy_prefix A B j
          rw [hz] at hw
          cases hw
          rw [ite_eq_right hi.not_gt, top _ hi, min_eq_left hi.le]
          exact he i hi
        · rw [min_eq_right hi]
          suffices (if j < i then C i j * v j else C i j) = v i by
            rw [this]
            exact sub_add_cancel _ _
          rcases hi.eq_or_lt with rfl | ht
          · simp [diag]
          · have hp : v j ≠ 0 := fun e =>
              hn ⟨Nat.lt_of_le_of_lt (show j.val + 1 ≤ i.val from ht) i.isLt, e⟩
            simp [C, ht, ht.not_gt, ht.ne', hp]

/-- Algorithm 3.2.2 agrees with Algorithm 3.2.1, including breakdown.
Use `packedLU_isSome_iff` for the exact proper leading-minor criterion. -/
theorem gaxpyColumns_eq_packedLU (A : Matrix (Fin n) (Fin n) F) :
    gaxpyColumns A n le_rfl = packedLU A := by
  cases h : packedLU A with
  | none =>
    cases hg : gaxpyColumns A n le_rfl with
    | none => rfl
    | some P =>
      have hs (j : Fin n) := gaxpy_sound A P n le_rfl hg j j.isLt
      have he : packedLower P * packedUpper P = A := by
        ext i j
        exact (hs j).2 i
      have hu := packedLU_isSome_of_factors A P he (fun j => (hs j).1)
      simp [h] at hu
  | some P =>
    rw [gaxpyColumns_spec A P h]
    congr 1
    ext i l
    simp

private example : gaxpyColumns (0 : Matrix (Fin 0) (Fin 0) ℚ) 0 le_rfl = some 0 := rfl

private example : (gaxpyColumns !![(1 : ℚ), 2; 3, 6] 2 le_rfl).isSome := by
  rw [gaxpyColumns_eq_packedLU]
  decide +kernel

private example : (gaxpyColumns !![(0 : ℚ), 1; 1, 0] 2 le_rfl).isNone := by
  rw [gaxpyColumns_eq_packedLU]
  decide +kernel

end Cslib.LinearAlgebra
