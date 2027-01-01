/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.DotProductError
public import Mathlib.LinearAlgebra.Matrix.Block
import CslibFrontier.Algorithms.LinearAlgebra.ForwardSubstitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Componentwise backward error for forward substitution

[GolubVanLoan2013], §3.1.1, Algorithm 3.1.1 and (3.1.1), p. 106. The explicit
quadratic remainder below is an original bound under the local relative-error
model (2.7.6). It does not certify that any particular format stays in range.
-/

public section

namespace Cslib.LinearAlgebra

open Finset Matrix

variable {n : ℕ}

/-- Local relative errors in each row. Prefix indices exclude unaccessed matrix
entries. The first addition and the first row's subtraction are ignored. -/
structure ForwardErrors (n : ℕ) where
  /-- Rounding each product. -/
  product : (i : Fin n) → Fin i.val → ℝ
  /-- Rounding each accumulation. -/
  addition : (i : Fin n) → Fin i.val → ℝ
  /-- Subtracting the dot product from the right-hand side. -/
  subtraction : Fin n → ℝ
  /-- Dividing by the pivot. -/
  division : Fin n → ℝ

variable (L : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (e : ForwardErrors n)

private noncomputable def nextValue (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  let s := roundedDot (fun j : Fin i.val => L i (j.castLE i.isLt.le))
    (fun j => x (j.castLE i.isLt.le)) (e.product i) (e.addition i)
  let r := if i.val = 0 then x i else (x i - s) * (1 + e.subtraction i)
  r / L i i * (1 + e.division i)

private noncomputable def rows : (k : ℕ) → k ≤ n → Fin n → ℝ
  | 0, _ => b
  | k + 1, h =>
    let x := rows k (Nat.le_of_succ_le h)
    Function.update x ⟨k, h⟩ (nextValue L e x ⟨k, h⟩)

/-- Row-oriented substitution in the local relative-error model. Each row reads
only earlier solution components and its untouched right-hand side. Correctness
requires nonzero pivots. -/
noncomputable def roundedForward : Fin n → ℝ := rows L b e n le_rfl

/-- Each computed row uses exactly the previously solved prefix of the final vector. -/
theorem roundedForward_apply (i : Fin n) :
    roundedForward L b e i =
      let s := roundedDot (fun j : Fin i.val => L i (j.castLE i.isLt.le))
        (fun j => roundedForward L b e (j.castLE i.isLt.le)) (e.product i) (e.addition i)
      let r := if i.val = 0 then b i else (b i - s) * (1 + e.subtraction i)
      r / L i i * (1 + e.division i) := by
  have stable (k : ℕ) (hk : k ≤ n) (j : Fin n) (hj : j.val < k) :
      roundedForward L b e j = rows L b e k hk j := by
    unfold roundedForward
    suffices ∀ m (hm : m ≤ n), k ≤ m → rows L b e m hm j = rows L b e k hk j from
      this n le_rfl hk
    intro m hm h
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih =>
      rw [rows, Function.update_of_ne (show j ≠ ⟨m, hm⟩ by
        simp only [ne_eq, Fin.ext_iff]
        omega)]
      exact ih _
  have untouched (k : ℕ) (hk : k ≤ n) (h : k ≤ i.val) : rows L b e k hk i = b i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [rows, Function.update_of_ne (show i ≠ ⟨k, hk⟩ by
        simp only [ne_eq, Fin.ext_iff]
        omega)]
      exact ih _ (by omega)
  have hp : (fun j : Fin i.val => roundedForward L b e (j.castLE i.isLt.le)) =
      fun j => rows L b e i.val i.isLt.le (j.castLE i.isLt.le) :=
    funext fun j => stable _ _ _ j.isLt
  rw [stable _ i.isLt i (Nat.lt_succ_self _), rows, Function.update_self, hp]
  unfold nextValue
  rw [untouched _ _ le_rfl]

private theorem singleInvError {u a : ℝ} (hu : 0 ≤ u) (hs : u ≤ 1 / 100) (ha : |a| ≤ u) :
    |(1 + a)⁻¹ - 1| ≤ u + 8 * u ^ 2 := by
  have h : 0 < 1 + a := by linarith [(abs_le.mp ha).1]
  rw [← one_div, div_sub_one h.ne', abs_div, abs_of_pos h, div_le_iff₀ h,
    show 1 - (1 + a) = -a by ring, abs_neg]
  refine ha.trans ?_
  nlinarith [(abs_le.mp ha).1, mul_le_mul_of_nonneg_left (abs_le.mp ha).1
    (show 0 ≤ u + 8 * u ^ 2 by positivity), mul_le_mul_of_nonneg_right hs (sq_nonneg u)]

private theorem invError {u a b : ℝ} (hu : 0 ≤ u) (hs : u ≤ 1 / 100)
    (ha : |a| ≤ u) (hb : |b| ≤ u) :
    |((1 + a) * (1 + b))⁻¹ - 1| ≤ 2 * u + 8 * u ^ 2 := by
  have hl : (1 - u) * (1 - u) ≤ (1 + a) * (1 + b) :=
    mul_le_mul (by linarith [(abs_le.mp ha).1]) (by linarith [(abs_le.mp hb).1])
      (by linarith) (by linarith [(abs_le.mp ha).1])
  have h : 0 < (1 + a) * (1 + b) := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hl
  rw [← one_div, div_sub_one h.ne', abs_div, abs_of_pos h, div_le_iff₀ h,
    show 1 - (1 + a) * (1 + b) = -(a + b + a * b) by ring, abs_neg]
  calc
    _ ≤ |a + b| + |a * b| := abs_add_le _ _
    _ ≤ 2 * u + u ^ 2 := by
      rw [abs_mul, sq, two_mul]
      exact add_le_add ((abs_add_le _ _).trans (add_le_add ha hb))
        (mul_le_mul ha hb (abs_nonneg _) hu)
    _ ≤ (2 * u + 8 * u ^ 2) * ((1 - u) * (1 - u)) := by
      nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg u), sq_nonneg (u ^ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

private theorem pivotAdjustment (i : Fin n) {u : ℝ} (hu : 0 ≤ u) (hn : n * u ≤ 0.01)
    (hi : L i i ≠ 0) (hs : i.val ≠ 0 → |e.subtraction i| ≤ u) (hd : |e.division i| ≤ u) :
    ∃ d : ℝ, |d - 1| ≤ n * u + 8 * (n * u) ^ 2 ∧
      L i i * d * roundedForward L b e i =
        b i - roundedDot (fun j : Fin i.val => L i (j.castLE i.isLt.le))
          (fun j => roundedForward L b e (j.castLE i.isLt.le)) (e.product i) (e.addition i) := by
  have hun : u ≤ n * u := le_mul_of_one_le_left hu (by exact_mod_cast i.pos)
  have hsmall : u ≤ 1 / 100 := by linarith
  have hsq := pow_le_pow_left₀ hu hun 2
  have hd' : 0 < 1 + e.division i := by linarith [(abs_le.mp hd).1]
  by_cases hz : i.val = 0
  · refine ⟨(1 + e.division i)⁻¹, by linarith [singleInvError hu hsmall hd], ?_⟩
    have hempty (x y δ ε : Fin i.val → ℝ) : roundedDot x y δ ε = 0 := by
      revert x y δ ε
      rw [hz]
      intros
      apply roundedDot_empty
    rw [roundedForward_apply]
    simp only [hempty, hz, ite_true, sub_zero]
    field_simp
  · have htwo : 2 * u ≤ n * u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ n by omega)) hu
    obtain hs := hs hz
    have hs' : 0 < 1 + e.subtraction i := by linarith [(abs_le.mp hs).1]
    refine ⟨((1 + e.subtraction i) * (1 + e.division i))⁻¹,
      by linarith [invError hu hsmall hs hd], ?_⟩
    rw [roundedForward_apply]
    simp only [hz, ite_false]
    field_simp

/-- A finite version of (3.1.1). For errors bounded on active operations the computed
solution solves a nearby system, with structural zeros preserved by the bound. -/
theorem roundedForward_backward (hL : L.IsLowerTriangular) (hd : L.det ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) (hn : n * u ≤ 0.01)
    (hp : ∀ i j, |e.product i j| ≤ u)
    (ha : ∀ (i : Fin n) (j : Fin i.val), j.val ≠ 0 → |e.addition i j| ≤ u)
    (hs : ∀ i : Fin n, i.val ≠ 0 → |e.subtraction i| ≤ u) (hv : ∀ i, |e.division i| ≤ u) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, (L + E) *ᵥ roundedForward L b e = b ∧
      ∀ i j, |E i j| ≤ (n * u + 8 * (n * u) ^ 2) * |L i j| := by
  let x := roundedForward L b e
  have hsize (i : Fin n) : (i.val : ℝ) * u ≤ n * u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hu
  choose w hw hb using fun i : Fin n =>
    roundedDot_backward (fun j : Fin i.val => L i (j.castLE i.isLt.le))
      (fun j => x (j.castLE i.isLt.le)) (e.product i) (e.addition i)
      (hp i) (ha i) ((hsize i).trans hn)
  choose d hd' he using fun i =>
    pivotAdjustment L b e i hu hn (hL.det_ne_zero_iff.mp hd i) (hs i) (hv i)
  let c (i j : Fin n) := if h : j < i then w i ⟨j.val, h⟩ else d i
  refine ⟨Matrix.of fun i j => L i j * (c i j - 1), ?_, ?_⟩
  · funext i
    change ∑ j, (L i j + L i j * (c i j - 1)) * x j = b i
    simp only [mul_sub, mul_one, add_sub_cancel]
    rw [← sum_subset (subset_univ (insert i (Iio i))) (fun j _ hj => by
      have hij : i < j := by
        simp only [mem_insert, mem_Iio, not_or] at hj
        exact lt_of_le_of_ne (le_of_not_gt hj.2) (Ne.symm hj.1)
      rw [hL (i := i) (j := j) hij, zero_mul, zero_mul]), sum_insert (by simp)]
    have hrow := he i
    rw [hw i] at hrow
    rw [show c i i = d i by simp [c], show L i i * d i * x i = _ from hrow]
    rw [add_comm, ← eq_sub_iff_add_eq, sub_sub_cancel]
    refine sum_bij (fun j hj => (⟨j.val, (mem_Iio.mp hj : j < i)⟩ : Fin i.val))
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val i.val) h)) ?_ ?_
    · exact fun j _ => ⟨j.castLE i.isLt.le, mem_Iio.mpr j.isLt, rfl⟩
    · intro j hj
      simp only [c, mem_Iio.mp hj, dite_true]
      rfl
  · intro i j
    rw [Matrix.of_apply, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    unfold c
    split
    · rename_i h
      have hi := hsize i
      have hsq := pow_le_pow_left₀ (by positivity) hi 2
      linarith [hb i ⟨j.val, h⟩, sq_nonneg ((n : ℝ) * u)]
    · exact hd' i

private example :
    let e : ForwardErrors 1 := ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 1/200⟩
    roundedForward !![(2 : ℝ)] ![6] e 0 = 603 / 200 := by
  norm_num [roundedForward, rows, nextValue]

private example (L : Matrix (Fin 0) (Fin 0) ℝ) (b : Fin 0 → ℝ) (e : ForwardErrors 0) :
    roundedForward L b e = b := by rfl

-- With no rounding the numerical procedure agrees with the exact checked solver.
private example {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hL : L.IsLowerTriangular) (hd : L.det ≠ 0) :
    forwardSubstitute L b =
      some (roundedForward L b ⟨fun _ _ => 0, fun _ _ => 0, 0, 0⟩) := by
  let e : ForwardErrors n := ⟨fun _ _ => 0, fun _ _ => 0, 0, 0⟩
  obtain ⟨E, he, hb⟩ := roundedForward_backward L b e hL hd (u := 0) le_rfl
    (by norm_num) (by simp [e]) (by simp [e]) (by simp [e]) (by simp [e])
  have hzero : E = 0 := by
    ext i j
    simpa using hb i j
  rw [hzero, add_zero] at he
  have hs := forwardSubstitute_spec L b hL
  cases hx : forwardSubstitute L b with
  | none => rw [hx] at hs; exact (hd hs).elim
  | some x =>
    rw [hx] at hs
    exact congrArg some ((hs.2 _).mp he).symm

end Cslib.LinearAlgebra
