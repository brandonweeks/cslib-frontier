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
private theorem lower_entry (P : Matrix (Fin n) (Fin n) F) (j i : Fin n) (hij : j ≤ i) :
    (packedLower P * diagonal P.diag * (packedLower P)ᵀ) i j =
      packedLower P i j * P j j + ∑ t ∈ Iio j, P i t * (P j t * P t t) := by
  rw [mul_diagonal_mul_transpose_apply, Cslib.ForMathlib.Finset.sum_eq_add_sum_Iio j _
    (fun t ht => by simp [packedLower, ht.not_gt, ht.ne])]
  rw [show packedLower P j j = 1 by simp [packedLower], mul_one, diag_apply]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have htj := mem_Iio.mp ht
  have hti := htj.trans_le hij
  simp [packedLower, htj, hti, mul_comm, mul_left_comm]

omit [DecidableEq F] in
private theorem residual_eq
    (he : A = packedLower P * diagonal P.diag * (packedLower P)ᵀ)
    (j i : Fin n) (hij : j ≤ i) :
    ldlResidual (prefixLDL A P j.val) j i = packedLower P i j * P j j := by
  unfold ldlResidual
  dsimp only
  rw [show prefixLDL A P j.val i j = A i j by simp [prefixLDL]]
  apply sub_eq_iff_eq_add.mpr
  rw [he, lower_entry P j i hij]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have htj := mem_Iio.mp ht
  simp [prefixLDL, htj, htj.le, htj.le.trans hij]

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

variable {B : Matrix (Fin n) (Fin n) F}

/-- Successful columns determine the lower entries even before checking symmetry. -/
theorem gaxpyLDL_prefix_entries {k : ℕ} {hk : k ≤ n} (hr : gaxpyLDL A k hk = some B) :
    (∀ j : Fin n, k ≤ j.val → ∀ i, B i j = A i j) ∧
    ∀ j : Fin n, j.val < k → (j.val + 1 < n → B j j ≠ 0) ∧ ∀ i, j ≤ i →
      A i j = packedLower B i j * B j j + ∑ l ∈ Iio j, B i l * (B j l * B l l) := by
  induction k generalizing B with
  | zero =>
    rw [gaxpyLDL_zero, Option.some.injEq] at hr
    subst B
    simp
  | succ k ih =>
    rw [gaxpyLDL_succ] at hr
    cases hs : gaxpyLDL A k (Nat.le_of_succ_le hk) with
    | none => simp [hs] at hr
    | some P =>
      obtain ⟨hu, he⟩ := ih hs
      let p : Fin n := ⟨k, hk⟩
      have hpv : p.val = k := rfl
      let d := ldlResidual P p p
      have hp : ¬ (k + 1 < n ∧ d = 0) := by
        intro h
        simp [hs, h.1, show ldlResidual P ⟨k, hk⟩ ⟨k, hk⟩ = 0 from h.2] at hr
      rw [hs, Option.bind_eq_bind, Option.bind_some, ite_eq_right hp] at hr
      replace hr := Option.some.inj hr
      have hold (i j : Fin n) (hj : j ≠ p) : B i j = P i j := by
        rw [← hr]
        simp [show j ≠ ⟨k, hk⟩ from hj]
      constructor
      · intro j hj i
        rw [hold i j (by omega), hu j (by omega)]
      intro j hj
      have hsum (i : Fin n) : (∑ l ∈ Iio j, B i l * (B j l * B l l)) =
          ∑ l ∈ Iio j, P i l * (P j l * P l l) := by
        refine sum_congr rfl fun l hl => ?_
        have := mem_Iio.mp hl
        have hn : l ≠ p := by omega
        rw [hold i l hn, hold j l hn, hold l l hn]
      by_cases h : j = p
      · subst j
        have hd : B p p = d := by rw [← hr]; simp [p, d]
        rw [hd]
        refine ⟨fun h z => hp ⟨h, z⟩, fun i hi => ?_⟩
        rw [hsum, ← sub_eq_iff_eq_add, ← hu p le_rfl]
        change ldlResidual P p i = _
        rcases hi.eq_or_lt with rfl | hlt
        · simp [packedLower, d]
        · have hn : d ≠ 0 := fun hz => hp ⟨by omega, hz⟩
          have hb : B i p = ldlResidual P p i / d := by
            rw [← hr]
            simp [p, d, show (⟨k, hk⟩ : Fin n) ≤ i from hi,
              show i ≠ ⟨k, hk⟩ from hlt.ne']
          simp [packedLower, hlt, hb, div_mul_cancel₀ _ hn]
      · obtain ⟨hd, hi⟩ := he j (by omega)
        rw [hold j j h]
        refine ⟨hd, fun i hij => ?_⟩
        rw [hsum, hi i hij]
        simp [packedLower, hold i j h]

/-- Reconstruction from the returned triangle, with all divisors certified. -/
theorem gaxpyLDL_reconstruct (hs : A.IsSymm) (hr : gaxpyLDL A n le_rfl = some B) :
    A = packedLower B * diagonal B.diag * (packedLower B)ᵀ ∧
    ∀ j : Fin n, j.val + 1 < n → B j j ≠ 0 := by
  have hp := (gaxpyLDL_prefix_entries hr).2
  refine ⟨?_, fun j => (hp j j.isLt).1⟩
  have hl (i j : Fin n) (h : j ≤ i) :
      A i j = (packedLower B * diagonal B.diag * (packedLower B)ᵀ) i j := by
    rw [lower_entry B j i h, (hp j j.isLt).2 i h]
  ext i j
  rcases le_total j i with h | h
  · exact hl i j h
  · rw [hs.apply j i, hl j i h, mul_diagonal_mul_transpose_apply,
      mul_diagonal_mul_transpose_apply]
    exact sum_congr rfl fun k _ => by ac_rfl

/-- Algorithm 4.1.1 reconstructs the input from its returned lower triangle. -/
theorem gaxpyLDL_spec (hs : A.IsSymm)
    (hm : ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0) :
    ∃ B, gaxpyLDL A n le_rfl = some B ∧ (∀ i j, i < j → B i j = A i j) ∧
      A = packedLower B * diagonal B.diag * (packedLower B)ᵀ := by
  obtain ⟨P, _, _, h⟩ := gaxpyLDL_prefix hs hm
  obtain ⟨B, hb, hB⟩ := h n le_rfl
  exact ⟨B, hb, fun i j hij => by simp [hB, hij.not_ge], (gaxpyLDL_reconstruct hs hb).1⟩

/-- The checked gaxpy process succeeds exactly when every proper leading minor
is nonzero. The final diagonal entry need not be invertible. -/
theorem gaxpyLDL_isSome_iff (hs : A.IsSymm) :
    (gaxpyLDL A n le_rfl).isSome ↔
      ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0 := by
  constructor
  · intro h
    obtain ⟨B, hb⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨he, hd⟩ := gaxpyLDL_reconstruct hs hb
    let Q := Matrix.of fun i j => if i < j then B i i * B j i else B i j
    have hl : packedLower Q = packedLower B := by
      ext i j
      by_cases h : j < i
      · simp [packedLower, Q, h, h.not_gt]
      · simp [packedLower, h]
    have hu : packedUpper Q = diagonal B.diag * (packedLower B)ᵀ := by
      ext i j
      rcases lt_trichotomy i j with h | rfl | h
      · simp [packedUpper, packedLower, Q, h, h.not_gt]
      · simp [packedUpper, packedLower, Q]
      · simp [packedUpper, packedLower, h, h.not_gt, h.ne]
    apply (packedLU_isSome_iff A).mp
    apply packedLU_isSome_of_factors A Q
    · rw [hl, hu, ← Matrix.mul_assoc, ← he]
    · intro i hi
      simpa [Q] using hd i hi
  · intro hm
    obtain ⟨B, hb, _⟩ := gaxpyLDL_spec hs hm
    simp [hb]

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
