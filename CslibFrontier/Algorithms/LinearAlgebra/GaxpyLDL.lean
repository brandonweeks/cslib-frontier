/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.SymmetricLDL
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LDL
import CslibFrontier.Foundations.Algebra.BigOperators.InitialSegment

/-!
# Gaxpy LDLᵀ

[GolubVanLoan2013], §4.1.2, pp. 157–158, Algorithm 4.1.1. The printed LU
existence assumption alone permits a zero divisor. We use the proper leading
minor condition of Theorem 4.1.3 and check each required pivot. A zero final
pivot is allowed. The strict upper triangle retains the original entries.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Finset GershgorinAndMMatrix

variable {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)

/-- Subtract the contributions of earlier columns using the scaled row v. -/
@[expose] def ldlResidual (B : Matrix (Fin n) (Fin n) F) (j i : Fin n) :=
  let v := fun t => B j t * B t t
  B i j - ∑ t ∈ Iio j, B i t * v t

variable [DecidableEq F]

/-- The first k columns. The diagonal stores D and the strict lower triangle stores L. -/
def gaxpyLDL : (k : ℕ) → k ≤ n → Option (Matrix (Fin n) (Fin n) F)
  | 0, _ => some A
  | k + 1, hk => do
    let B ← gaxpyLDL k (Nat.le_of_succ_le hk)
    let j : Fin n := ⟨k, hk⟩
    let d := ldlResidual B j j
    if k + 1 < n ∧ d = 0 then none
    else return Matrix.of fun i l =>
      if l = j ∧ j ≤ i then if i = j then d else ldlResidual B j i / d else B i l

theorem gaxpyLDL_zero (hk : 0 ≤ n) : gaxpyLDL A 0 hk = some A := by
  rw [gaxpyLDL]

/-- One checked column, exposing the update for arithmetic refinements. -/
theorem gaxpyLDL_succ (k : ℕ) (hk : k + 1 ≤ n) :
    gaxpyLDL A (k + 1) hk = (do
    let B ← gaxpyLDL A k (Nat.le_of_succ_le hk)
    let j : Fin n := ⟨k, hk⟩
    let d := ldlResidual B j j
    if k + 1 < n ∧ d = 0 then none
    else return Matrix.of fun i l =>
      if l = j ∧ j ≤ i then if i = j then d else ldlResidual B j i / d else B i l) := by
  rw [gaxpyLDL]

variable {A} {P : Matrix (Fin n) (Fin n) F}

private def prefixLDL (A P : Matrix (Fin n) (Fin n) F) (k : ℕ) :=
  Matrix.of fun i j => if j.val < k ∧ j ≤ i then P i j else A i j

omit [DecidableEq F] in
private theorem residual_eq
    (he : A = packedLower P * diagonal P.diag * (packedLower P)ᵀ)
    (j i : Fin n) (hij : j ≤ i) :
    ldlResidual (prefixLDL A P j.val) j i = packedLower P i j * P j j := by
  have h := congrArg (fun X : Matrix (Fin n) (Fin n) F => X i j) he
  change A i j = (packedLower P * diagonal P.diag * (packedLower P)ᵀ) i j at h
  rw [mul_diagonal_mul_transpose_apply, Cslib.ForMathlib.Finset.sum_eq_add_sum_Iio j _
    (fun t ht => by simp [packedLower, ht.not_gt, ht.ne])] at h
  rw [show packedLower P j j = 1 by simp [packedLower], mul_one, diag_apply] at h
  unfold ldlResidual
  dsimp only
  rw [show prefixLDL A P j.val i j = A i j by simp [prefixLDL], h, add_sub_assoc]
  refine (add_eq_left.mpr (sub_eq_zero.mpr ?_))
  refine sum_congr rfl fun t ht => ?_
  have htj := mem_Iio.mp ht
  have hti := htj.trans_le hij
  simp [prefixLDL, packedLower, htj, hti, htj.le, hti.le, mul_comm, mul_left_comm]

private theorem run_ldl (hp : packedLU A = some P)
    (he : A = packedLower P * diagonal P.diag * (packedLower P)ᵀ)
    (k : ℕ) (hk : k ≤ n) :
    gaxpyLDL A k hk = some (prefixLDL A P k) := by
  induction k with
  | zero =>
    rw [gaxpyLDL_zero]
    congr 1
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    have hj : j.val = k := rfl
    have hd : ldlResidual (prefixLDL A P k) j j = P j j := by
      rw [residual_eq he j j le_rfl]
      simp [packedLower]
    have hn : ¬ (k + 1 < n ∧ P j j = 0) :=
      fun h => packedLU_pivot_ne_zero A P hp j h.1 h.2
    rw [gaxpyLDL_succ, ih]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hd, ite_eq_right hn]
    apply congrArg some
    ext i l
    simp only [of_apply]
    change (if l = j ∧ j ≤ i then if i = j then P j j else
      ldlResidual (prefixLDL A P k) j i / P j j else prefixLDL A P k i l) = _
    split
    · rename_i h
      obtain ⟨rfl, h⟩ := h
      split
      · subst i
        simp [prefixLDL, hj]
      · rename_i hne
        have hlt := lt_of_le_of_ne h (Ne.symm hne)
        rw [residual_eq he j i h, mul_div_cancel_right₀ _ (packedLU_pivot_ne_zero A P hp j
          (by omega))]
        simp [packedLower, prefixLDL, hj, hlt, h]
    · simp only [prefixLDL, of_apply]
      split_ifs <;> first | rfl | omega

/-- Agreement with checked LU on each completed lower column, with untouched
entries preserved throughout the run. -/
theorem gaxpyLDL_prefix (hs : A.IsSymm)
    (hm : ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0) :
    ∃ P, packedLU A = some P ∧
      A = packedLower P * diagonal P.diag * (packedLower P)ᵀ ∧
      ∀ k hk, ∃ B, gaxpyLDL A k hk = some B ∧
        ∀ i j, B i j = if j.val < k ∧ j ≤ i then P i j else A i j := by
  obtain ⟨P, hp, _, _, he, _⟩ := packedLU_ldlt hs hm
  exact ⟨P, hp, he, fun k hk => ⟨_, run_ldl hp he k hk, fun _ _ => rfl⟩⟩

/-- Algorithm 4.1.1 reconstructs the input from its returned lower triangle. -/
theorem gaxpyLDL_spec (hs : A.IsSymm)
    (hm : ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0) :
    ∃ B, gaxpyLDL A n le_rfl = some B ∧ (∀ i j, i < j → B i j = A i j) ∧
      A = packedLower B * diagonal B.diag * (packedLower B)ᵀ := by
  obtain ⟨P, _, he, h⟩ := gaxpyLDL_prefix hs hm
  obtain ⟨B, hb, hB⟩ := h n le_rfl
  have hl : packedLower B = packedLower P := by
    ext i j
    by_cases ht : j < i
    · simp [packedLower, hB, ht, ht.le]
    · simp [packedLower, ht]
  have hd : B.diag = P.diag := by ext; simp [hB]
  refine ⟨B, hb, fun i j hij => by simp [hB, hij.not_ge], ?_⟩
  rw [hl, hd, ← he]

private example : gaxpyLDL (0 : Matrix (Fin 0) (Fin 0) ℚ) 0 le_rfl = some 0 := by
  rw [gaxpyLDL_zero]

-- LU existence alone permits a zero divisor in a nonfinal column.
private example :
    let M : Matrix (Fin 2) (Fin 2) ℚ := 0
    (1 : Matrix (Fin 2) (Fin 2) ℚ) * M = M ∧ gaxpyLDL M 2 le_rfl = none := by
  simp [gaxpyLDL, ldlResidual]

private example : (gaxpyLDL !![(-1 : ℚ), 2; 2, -4] 2 le_rfl).isSome := by
  have hz : Iio (0 : Fin 2) = ∅ := by decide
  simp [gaxpyLDL, ldlResidual, hz]

end Cslib.LinearAlgebra
