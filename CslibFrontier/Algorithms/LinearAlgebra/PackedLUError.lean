/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.PackedLU
import CslibFrontier.Algorithms.LinearAlgebra.DotProductError
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Componentwise backward error for packed outer-product LU

[GolubVanLoan2013], §3.3.1, Theorem 3.3.1, pp. 122–123.
This scalar induction step retains a finite product of relative error factors.
-/

public section

namespace Cslib.LinearAlgebra

/-- One rounded product and subtraction increase the exponent of the
entrywise growth factor by two. The nonnegative z bounds trailing work. -/
private theorem roundedSchur_step {u a b δ ε r z : ℝ} {k : ℕ} (hu : 0 ≤ u)
    (hd : |δ| ≤ u) (he : |ε| ≤ u) (hz : 0 ≤ z)
    (hr : |r - (a - b * (1 + δ)) * (1 + ε)| ≤ ((1 + u) ^ (2 * k) - 1) *
      (|(a - b * (1 + δ)) * (1 + ε)| + z)) :
    |b + r - a| ≤ ((1 + u) ^ (2 * (k + 1)) - 1) * (|a| + (|b| + z)) := by
  let t := (a - b * (1 + δ)) * (1 + ε)
  have hδ : |1 + δ| ≤ 1 + u := by
    simpa only [abs_one] using (abs_add_le 1 δ).trans (add_le_add_right hd |(1 : ℝ)|)
  have hs : |a - b * (1 + δ)| ≤ (1 + u) * (|a| + |b|) := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left hδ (abs_nonneg b), mul_nonneg hu (abs_nonneg a)]
  have hl : |b + t - a| ≤ ((1 + u) ^ 2 - 1) * (|a| + |b|) := by
    rw [show b + t - a = (a - b * (1 + δ)) * ε - b * δ by unfold t; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    linarith only [mul_le_mul hs he (abs_nonneg _) ((abs_nonneg _).trans hs),
      mul_le_mul_of_nonneg_left hd (abs_nonneg b), mul_nonneg hu (abs_nonneg a)]
  have ht : |t| ≤ (1 + u) ^ 2 * (|a| + |b|) := by
    rw [show t = (b + t - a) + (a - b) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hl, abs_sub a b])
  have hone : 1 ≤ 1 + u := le_add_of_nonneg_right hu
  have hb : |t| + z ≤ (1 + u) ^ 2 * (|a| + (|b| + z)) := by
    linarith only [ht, mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hone) hz]
  have hrec := hr.trans (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (one_le_pow₀ hone)))
  rw [show b + r - a = (b + t - a) + (r - t) by ring, Nat.mul_add, Nat.mul_one, pow_add]
  apply (abs_add_le _ _).trans
  linarith only [hl, hrec, mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hone) hz]

open Matrix

/-- Local relative errors indexed by pivot, then row and (for trailing updates) column. -/
structure LUErrors (n : ℕ) where
  /-- Scaling the pivot column. -/
  division : Fin n → Fin n → ℝ
  /-- Forming the outer product. -/
  product : Fin n → Fin n → Fin n → ℝ
  /-- Subtracting the outer product. -/
  subtraction : Fin n → Fin n → Fin n → ℝ

variable {n : ℕ} {u : ℝ}

/-- Only operations strictly below or southeast of a pivot need an error bound. -/
@[expose] def LUErrors.Bounded (e : LUErrors n) (u : ℝ) : Prop :=
  ∀ k i, k < i → |e.division k i| ≤ u ∧
    ∀ j, k < j → |e.product k i j| ≤ u ∧ |e.subtraction k i j| ≤ u

private def suffix (e : LUErrors (n + 1)) : LUErrors n :=
  ⟨fun k i => e.division k.succ i.succ, fun k i j => e.product k.succ i.succ j.succ,
    fun k i j => e.subtraction k.succ i.succ j.succ⟩

private noncomputable def multiplier (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (e : LUErrors (n + 1)) (i : Fin n) :=
  A i.succ 0 / A 0 0 * (1 + e.division 0 i.succ)

private noncomputable def schurStep (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (e : LUErrors (n + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (A i.succ j.succ - multiplier A e i * A 0 j.succ * (1 + e.product 0 i.succ j.succ)) *
      (1 + e.subtraction 0 i.succ j.succ)

/-- Algorithm 3.2.1 in a local relative-error model. The final pivot is never a divisor. -/
noncomputable def roundedLU :
    {m : ℕ} → Matrix (Fin m) (Fin m) ℝ → LUErrors m → Option (Matrix (Fin m) (Fin m) ℝ)
  | 0, A, _ => some A
  | m + 1, A, e =>
    if m ≠ 0 ∧ A 0 0 = 0 then none
    else (roundedLU (schurStep A e) (suffix e)).map fun Q =>
      Matrix.of (Fin.cons (A 0) (fun i => Fin.cons (multiplier A e i) (Q i)))

private theorem bound_tail {e : LUErrors (n + 1)} (h : e.Bounded u) :
    (suffix e).Bounded u := by
  intro k i hi
  have ht := h k.succ i.succ (Fin.succ_lt_succ_iff.mpr hi)
  exact ⟨ht.1, fun j hj => ht.2 j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩

/-- Finite form of (3.3.1)–(3.3.2). The entrywise residual is bounded using the
actual computed factors. No bound on the size of the factors is assumed. -/
theorem roundedLU_backward (A P : Matrix (Fin n) (Fin n) ℝ) (e : LUErrors n)
    (hu : 0 ≤ u) (he : e.Bounded u) (h : roundedLU A e = some P) (i j : Fin n) :
    |(packedLower P * packedUpper P) i j - A i j| ≤
      ((1 + u) ^ (2 * (n - 1)) - 1) *
        (|A i j| + ∑ l, |packedLower P i l * packedUpper P l j|) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [roundedLU] at h
    split at h
    · contradiction
    rename_i hp
    obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Nat.succ_sub_one]
    have hone : 1 ≤ 1 + u := le_add_of_nonneg_right hu
    cases i using Fin.cases with
    | zero =>
      have hz (k : Fin n) : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp only [packedLower, packedUpper, of_apply, not_lt_zero, ite_false, ite_true,
        Fin.cons_zero, hz, one_mul, zero_mul, Finset.sum_const_zero, add_zero, sub_self, abs_zero]
      exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hone)) (by positivity)
    | succ i =>
      have hb := he 0 i.succ (Fin.succ_pos i)
      have hn := i.pos
      cases j using Fin.cases with
      | zero =>
        simp only [packedLower, packedUpper, of_apply, Fin.succ_pos, ite_true, Fin.cons_succ,
          Fin.cons_zero, lt_self_iff_false, ite_false, mul_zero, Finset.sum_const_zero, add_zero,
          abs_zero]
        have ha : A 0 0 ≠ 0 := fun ha => hp ⟨hn.ne', ha⟩
        rw [multiplier, mul_right_comm, div_mul_cancel₀ _ ha, mul_add, mul_one,
          add_sub_cancel_left, abs_mul]
        rw [mul_comm]
        apply mul_le_mul _ (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
          (sub_nonneg.mpr (one_le_pow₀ hone))
        exact hb.1.trans (by linarith [pow_le_pow_right₀ hone (show 1 ≤ 2 * n by omega)])
      | succ j =>
        have ht := ih _ _ _ (bound_tail he) hQ i j
        rw [Matrix.mul_apply] at ht
        have hδ := hb.2 j.succ (Fin.succ_pos j)
        simp only [packedLower, packedUpper, schurStep, of_apply, Fin.succ_pos, ite_true,
          Fin.cons_succ, Fin.cons_zero, not_lt_zero, ite_false, Fin.succ_lt_succ_iff,
          Fin.succ_inj] at ht ⊢
        have hstep := roundedSchur_step hu hδ.1 hδ.2
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) ht
        rwa [Nat.sub_add_cancel hn] at hstep

theorem roundedLU_zero (A : Matrix (Fin 0) (Fin 0) ℝ) (e : LUErrors 0) :
    roundedLU A e = some A := by rw [roundedLU]

/-- One elimination step with explicit local errors and the shifted error schedule. -/
theorem roundedLU_succ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (e : LUErrors (n + 1)) :
    let c := fun i : Fin n => A i.succ 0 / A 0 0 * (1 + e.division 0 i.succ)
    let B := Matrix.of fun i j : Fin n =>
      (A i.succ j.succ - c i * A 0 j.succ * (1 + e.product 0 i.succ j.succ)) *
        (1 + e.subtraction 0 i.succ j.succ)
    roundedLU A e = if n ≠ 0 ∧ A 0 0 = 0 then none else
      (roundedLU B ⟨fun k i => e.division k.succ i.succ,
        fun k i j => e.product k.succ i.succ j.succ,
        fun k i j => e.subtraction k.succ i.succ j.succ⟩).map fun Q =>
          Matrix.of (Fin.cons (A 0) (fun i => Fin.cons (c i) (Q i))) := by
  dsimp only
  rw [roundedLU]
  rfl

/-- The all-zero schedule agrees with exact elimination, including breakdown. -/
theorem roundedLU_exact (A : Matrix (Fin n) (Fin n) ℝ) :
    roundedLU A ⟨0, 0, 0⟩ = packedLU A := by
  induction n with
  | zero => rw [roundedLU_zero, packedLU_zero]
  | succ n ih =>
    rw [roundedLU_succ, packedLU_succ]
    simp only [Pi.zero_apply, add_zero, mul_one]
    exact congrArg (fun t : Option (Matrix (Fin n) (Fin n) ℝ) =>
      if n ≠ 0 ∧ A 0 0 = 0 then none else
      t.map fun Q => Matrix.of (Fin.cons (A 0) (fun i => Fin.cons (A i.succ 0 / A 0 0) (Q i))))
      (ih (Matrix.of fun i j => A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ))

/-- The leading coefficient in (3.3.2) with a finite quadratic remainder. -/
theorem roundedLU_backward_quadratic (A P : Matrix (Fin n) (Fin n) ℝ) (e : LUErrors n)
    (hu : 0 ≤ u) (he : e.Bounded u) (h : roundedLU A e = some P)
    (hs : ((2 * (n - 1) : ℕ) : ℝ) * u ≤ 0.01) (i j : Fin n) :
    let t := ((2 * (n - 1) : ℕ) : ℝ) * u
    |(packedLower P * packedUpper P) i j - A i j| ≤
      (t + t ^ 2) * (|A i j| + ∑ l, |packedLower P i l * packedUpper P l j|) := by
  refine (roundedLU_backward A P e hu he h i j).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · have hb := relativeError_prod_quadratic (fun _ : Fin (2 * (n - 1)) => u)
      (fun _ => (abs_of_nonneg hu).le) hs
    simpa using (le_abs_self _).trans hb
  · exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private example (e : LUErrors 2) : roundedLU !![0, 1; 1, 0] e = none := by
  simp [roundedLU]

private example (e : LUErrors 1) : (roundedLU !![0] e).isSome := by
  simp [roundedLU]

private example : (LUErrors.mk (n := 2) 0 0 0).Bounded 0 := by
  intro k i _
  simp

-- A rounded multiplier can change the final pivot even on a singular input.
private example :
    let e : LUErrors 2 := ⟨fun _ _ => 1 / 100, 0, 0⟩
    e.Bounded (1 / 100) ∧
      (roundedLU !![1, 1; 1, 1] e).map (fun P => P (Fin.succ 0) (Fin.succ 0)) =
        some (-1 / 100) := by
  constructor
  · intro k i _
    norm_num
  · norm_num [roundedLU, schurStep, multiplier, suffix]

/-! ## Input rounding (P3.3.1, printed p. 125) -/

variable (A B P : Matrix (Fin n) (Fin n) ℝ) (e : LUErrors n)

/-- One componentwise input rounding adds one factor of 1 + u. The run
uses B, while its residual and the bound are relative to the original A. -/
theorem roundedLU_input_backward (hu : 0 ≤ u)
    (hin : ∀ i j, |B i j - A i j| ≤ u * |A i j|) (he : e.Bounded u)
    (h : roundedLU B e = some P) (i j : Fin n) :
    |(packedLower P * packedUpper P) i j - A i j| ≤
      ((1 + u) ^ (2 * (n - 1) + 1) - 1) *
        (|A i j| + ∑ l, |packedLower P i l * packedUpper P l j|) := by
  let z := ∑ l, |packedLower P i l * packedUpper P l j|
  have hz : 0 ≤ z := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb : |B i j| + z ≤ (1 + u) * (|A i j| + z) := by
    have ht := abs_add_le (B i j - A i j) (A i j)
    rw [sub_add_cancel] at ht
    linarith only [ht, hin i j, mul_nonneg hu hz]
  have ht := (roundedLU_backward B P e hu he h i j).trans
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right hu))))
  apply (abs_sub_le _ (B i j) _).trans
  rw [pow_succ]
  linarith only [ht, hin i j, mul_nonneg hu hz]

/-- The exponent in the input bound is at most 3(n−1) from order two onward. -/
theorem roundedLU_input_three (hn : 2 ≤ n) (hu : 0 ≤ u)
    (hin : ∀ i j, |B i j - A i j| ≤ u * |A i j|) (he : e.Bounded u)
    (h : roundedLU B e = some P) (i j : Fin n) :
    |(packedLower P * packedUpper P) i j - A i j| ≤
      ((1 + u) ^ (3 * (n - 1)) - 1) *
        (|A i j| + ∑ l, |packedLower P i l * packedUpper P l j|) := by
  apply (roundedLU_input_backward A B P e hu hin he h i j).trans
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right hu) (by omega)) _)
    (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))

/-- P3.3.1 with a finite quadratic remainder under a small-error hypothesis. -/
theorem roundedLU_input_quadratic (hn : 2 ≤ n) (hu : 0 ≤ u)
    (hin : ∀ i j, |B i j - A i j| ≤ u * |A i j|) (he : e.Bounded u)
    (h : roundedLU B e = some P) (hs : ((3 * (n - 1) : ℕ) : ℝ) * u ≤ 0.01)
    (i j : Fin n) :
    let t := ((3 * (n - 1) : ℕ) : ℝ) * u
    |(packedLower P * packedUpper P) i j - A i j| ≤
      (t + t ^ 2) * (|A i j| + ∑ l, |packedLower P i l * packedUpper P l j|) := by
  refine (roundedLU_input_three A B P e hn hu hin he h i j).trans
    (mul_le_mul_of_nonneg_right ?_ (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ =>
      abs_nonneg _)))
  have hb := relativeError_prod_quadratic (fun _ : Fin (3 * (n - 1)) => u)
    (fun _ => (abs_of_nonneg hu).le) hs
  simpa using (le_abs_self _).trans hb

-- At order one the input error alone can equal u, while 3(n−1)u vanishes.
private example (hu : 0 < u) :
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![1 + u]
    (∀ i j, |B i j - (1 : ℝ)| ≤ u * |(1 : ℝ)|) ∧
      (LUErrors.mk (n := 1) 0 0 0).Bounded u ∧
      roundedLU B ⟨0, 0, 0⟩ = some B ∧
      |(packedLower B * packedUpper B) 0 0 - 1| = u := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [abs_of_pos hu]
  · intro k i h
    omega
  · rw [roundedLU, ite_eq_right (by simp), roundedLU, Option.map_some]
    congr 1
    ext i j
    rw [show i = 0 by omega]
    rfl
  · simp [packedLower, packedUpper, Matrix.mul_apply, abs_of_pos hu]

private example (e : LUErrors 0) :
    roundedLU (0 : Matrix (Fin 0) (Fin 0) ℝ) e = some 0 := roundedLU_zero _ _

end Cslib.LinearAlgebra
