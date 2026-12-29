/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Plotkin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import CslibFrontier.Foundations.Data.Code.JohnsonConstructions
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FunProp

/-!
# The integer-refined Johnson bound

The column frequencies in a finite code are integers. Affine lower
bounds for their squares yield the refined Johnson bound.
-/

public section

namespace Cslib.Code

open Finset

/-- The refined Johnson function [Roth2006], Problem 4.27, pp. 129–131,
for code size `M`, alphabet size `q`, and relative radius `θ`. -/
noncomputable def refinedJohnsonBound (M q : ℕ) (θ : ℝ) : ℝ :=
  let x := (M : ℝ) * θ
  let ρ : ℝ := (⌈x⌉ : ℤ)
  let σ : ℝ := (⌈x / ((q : ℝ) - 1)⌉ : ℤ)
  (((M : ℝ) - ρ - σ + 1) * x + ρ * (ρ - 1) / 2 +
    ((q : ℝ) - 1) * σ * (σ - 1) / 2) / ((M : ℝ) * ((M : ℝ) - 1) / 2)

private theorem sq_ge_affine_int (z c : ℤ) :
    (2 * (c : ℝ) - 1) * z - c * (c - 1) ≤ (z : ℝ) ^ 2 := by
  have hz : 0 ≤ (z - c) * (z - c + 1) := by
    by_cases h : c ≤ z
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hz' : 0 ≤ ((z : ℝ) - c) * ((z : ℝ) - c + 1) := by exact_mod_cast hz
  nlinarith only [hz']

variable {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A]

private theorem sum_pair_hammingDist_le_affine
    (C : Finset (ι → A)) (w : ι → A) (ρ σ : ℤ) :
    (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ)) ≤
      2 * ((C.card : ℝ) - ρ - σ + 1) * (∑ x ∈ C, (hammingDist x w : ℝ)) +
      Fintype.card ι * ((ρ : ℝ) * (ρ - 1) + ((Fintype.card A : ℝ) - 1) * σ * (σ - 1)) := by
  classical
  let M : ℝ := C.card
  let q : ℝ := Fintype.card A
  let N (i : ι) : ℕ := #{x ∈ C | x i ≠ w i}
  let f (i : ι) (a : A) : ℕ := #{x ∈ C | x i = a}
  have hM (i : ι) : (f i (w i) : ℝ) = M - N i := by
    have h := card_filter_add_card_filter_not (s := C) (fun x => x i = w i)
    have hn : f i (w i) + N i = C.card := h
    have hc : (f i (w i) : ℝ) + N i = (C.card : ℝ) := by exact_mod_cast hn
    change (f i (w i) : ℝ) + N i = M at hc
    linarith
  have hf (i : ι) : (∑ a ∈ univ.erase (w i), (f i a : ℝ)) = N i := by
    have hn : ∑ a : A, f i a = C.card :=
      (card_eq_sum_card_fiberwise (s := C) (t := (univ : Finset A))
        (f := fun x => x i) (fun _ _ => mem_univ _)).symm
    have h : (∑ a : A, (f i a : ℝ)) = (C.card : ℝ) := by exact_mod_cast hn
    change (∑ a : A, (f i a : ℝ)) = M at h
    rw [← add_sum_erase _ _ (mem_univ (w i)), hM] at h
    linarith
  have hcard (i : ι) : ((univ.erase (w i)).card : ℝ) = q - 1 := by
    rw [card_erase_of_mem (mem_univ (w i)), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨w i⟩), Nat.cast_one]
  have hσ (i : ι) : (2 * (σ : ℝ) - 1) * N i - (q - 1) * σ * (σ - 1) ≤
      ∑ a ∈ univ.erase (w i), (f i a : ℝ) ^ 2 := by
    have h := sum_le_sum (s := univ.erase (w i)) (fun a _ => sq_ge_affine_int (f i a : ℤ) σ)
    simp only [Int.cast_natCast, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      hf, hcard] at h
    linarith
  have hcol (i : ι) : M ^ 2 - (∑ a : A, (f i a : ℝ) ^ 2) ≤
      2 * (M - ρ - σ + 1) * N i + ((ρ : ℝ) * (ρ - 1) + (q - 1) * σ * (σ - 1)) := by
    rw [← add_sum_erase _ _ (mem_univ (w i)), hM]
    have hρ := sq_ge_affine_int (N i : ℤ) ρ
    push_cast at hρ
    nlinarith only [hρ, hσ i]
  have hsumN : (∑ i, (N i : ℝ)) = ∑ x ∈ C, (hammingDist x w : ℝ) := by
    exact_mod_cast (show (∑ i, N i) = ∑ x ∈ C, hammingDist x w by
      simp only [N, hammingDist, card_filter, sum_comm (s := univ) (t := C)])
  have hdist : (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ)) =
      ∑ i, (M ^ 2 - (∑ a : A, (f i a : ℝ) ^ 2)) := by
    have hn := sum_dist_add_sum_column_card_sq (C := C) (T := (univ : Finset ι))
      (fun _ _ _ _ i hi => False.elim (hi (mem_univ i)))
    rw [card_univ] at hn
    have hr : (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ)) + ∑ i, ∑ a : A, (f i a : ℝ) ^ 2 =
        (Fintype.card ι : ℝ) * (C.card : ℝ) ^ 2 := by exact_mod_cast hn
    change _ = (Fintype.card ι : ℝ) * M ^ 2 at hr
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    linarith only [hr]
  rw [hdist]
  have h := sum_le_sum (s := (univ : Finset ι)) (fun i _ => hcol i)
  rw [sum_add_distrib, ← mul_sum, hsumN, sum_const, card_univ, nsmul_eq_mul] at h
  exact h

/-- Roth's refined Johnson upper bound, Problem 4.27(2), p. 130, with the
blocklength multiplied through. Every codeword is within relative radius
`θ` of the center `w`. -/
theorem le_card_mul_refinedJohnsonBound {C : Finset (ι → A)} (hM : 1 < C.card)
    (hq : 1 < Fintype.card A) {d : ℕ} (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → A)))
    (w : ι → A) {θ : ℝ} (hθ : θ ≤ 1 - 1 / Fintype.card A)
    (hw : ∀ x ∈ C, (hammingDist x w : ℝ) ≤ Fintype.card ι * θ) :
    (d : ℝ) ≤ Fintype.card ι * refinedJohnsonBound C.card (Fintype.card A) θ := by
  classical
  let M : ℝ := C.card
  let q : ℝ := Fintype.card A
  let x := M * θ
  let ρ : ℤ := ⌈x⌉
  let σ : ℤ := ⌈x / (q - 1)⌉
  have hM' : 1 < M := Nat.one_lt_cast.mpr hM
  have hq' : 1 < q := Nat.one_lt_cast.mpr hq
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq'
  have hθ' : θ * q ≤ q - 1 := by
    have h := mul_le_mul_of_nonneg_right hθ hq0.le
    rwa [sub_mul, one_mul, div_mul_cancel₀ _ hq0.ne'] at h
  have hx : x + x / (q - 1) ≤ M := by
    have ht := mul_le_mul_of_nonneg_left hθ' (zero_le_one.trans hM'.le)
    have hd' : x / (q - 1) ≤ M - x := by
      apply (div_le_iff₀ hq1).mpr
      dsimp only [x]
      nlinarith only [ht]
    linarith only [hd']
  have hsInt : ρ + σ ≤ (C.card : ℤ) + 1 := by
    have h1 := Int.ceil_add_ceil_le x (x / (q - 1))
    have h2 : ⌈x + x / (q - 1)⌉ ≤ (C.card : ℤ) :=
      Int.ceil_le.mpr (by simpa only [Int.cast_natCast] using hx)
    exact h1.trans (by omega)
  have hs : 0 ≤ M - ρ - σ + 1 := by
    have hs' := (Int.cast_le (R := ℝ)).mpr hsInt
    push_cast at hs'
    change (ρ : ℝ) + σ ≤ M + 1 at hs'
    linarith
  have hsum : (∑ a ∈ C, (hammingDist a w : ℝ)) ≤ Fintype.card ι * x := by
    simpa only [x, M, sum_const, nsmul_eq_mul, mul_left_comm] using sum_le_sum hw
  have hlo := card_mul_card_sub_one_mul_le_sum_sum_hammingDist hd
  have hlo' : M * (M - 1) * d ≤ ∑ a ∈ C, ∑ b ∈ C, (hammingDist a b : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hlo
    push_cast [Nat.cast_sub (Nat.one_le_of_lt hM)] at h
    exact h
  have hm0 : 0 ≤ 2 * (M - ρ - σ + 1) := mul_nonneg (by norm_num) hs
  have hbound := (hlo'.trans (sum_pair_hammingDist_le_affine C w ρ σ)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hsum hm0) _)
  have hm : 0 < M * (M - 1) / 2 := by positivity
  let B := (M - ρ - σ + 1) * x + (ρ : ℝ) * (ρ - 1) / 2 + (q - 1) * σ * (σ - 1) / 2
  change (d : ℝ) ≤ Fintype.card ι * (B / (M * (M - 1) / 2))
  rw [← mul_div_assoc (Fintype.card ι : ℝ) B, le_div_iff₀ hm]
  dsimp only [B]
  nlinarith only [hbound]

/-- At an integral balanced radius, the refined Johnson function reduces to the
ordinary Johnson expression, [Roth2006], Problem 4.27(3), p. 130. -/
theorem refinedJohnsonBound_eq_of_mul_eq {M q : ℕ} (hM : 1 < M) (hq : 1 < q)
    {θ : ℝ} {z : ℤ} (hz : (M : ℝ) * θ = ((q : ℝ) - 1) * z) :
    refinedJohnsonBound M q θ = (M : ℝ) / (M - 1) *
      (2 * θ - (q : ℝ) / (q - 1) * θ ^ 2) := by
  have hM' : 1 < (M : ℝ) := by exact_mod_cast hM
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hq1 : ((q : ℝ) - 1) ≠ 0 := ne_of_gt (sub_pos.mpr hq')
  have hc : (⌈(M : ℝ) * θ⌉ : ℝ) = (M : ℝ) * θ := by
    rw [hz, show ((q : ℝ) - 1) * z = (((q : ℤ) - 1) * z : ℤ) by push_cast; rfl,
      Int.ceil_intCast]
  have hs : (⌈(M : ℝ) * θ / ((q : ℝ) - 1)⌉ : ℝ) = z := by
    rw [hz, mul_comm, mul_div_cancel_right₀ _ hq1, Int.ceil_intCast]
  simp only [refinedJohnsonBound, hc, hs]
  have hz' : (z : ℝ) = (M : ℝ) * θ / ((q : ℝ) - 1) :=
    (eq_div_iff hq1).mpr (by linarith only [hz])
  rw [hz']
  field_simp [ne_of_gt (show 0 < (M : ℝ) by positivity), ne_of_gt (sub_pos.mpr hM'), hq1]
  ring

open Finset Set

private theorem sum_range_natCast_mul_two (r : ℕ) :
    (∑ j ∈ range r, (j : ℝ)) * 2 = (r : ℝ) * ((r : ℝ) - 1) := by
  cases r with
  | zero => simp
  | succ r =>
    have h := congrArg (fun t : ℕ => (t : ℝ)) (sum_range_id_mul_two (r + 1))
    push_cast [Nat.cast_sub (by omega : 1 ≤ r + 1)] at h
    simpa only [Nat.cast_succ, add_sub_cancel_right] using h

private theorem sum_hinge_on_cell {N r : ℕ} (hrN : r ≤ N) {x : ℝ}
    (hlo : (r : ℝ) - 1 ≤ x) (hhi : x ≤ r) :
    (∑ j ∈ range N, max 0 (x - j)) = (r : ℝ) * x - (r : ℝ) * ((r : ℝ) - 1) / 2 := by
  have htrim := sum_subset (f := fun j : ℕ => max 0 (x - j)) (range_mono hrN)
    (by
      intro j _ hj
      have hrj : (r : ℝ) ≤ j := by exact_mod_cast le_of_not_gt (fun h => hj (mem_range.mpr h))
      exact max_eq_left (sub_nonpos.mpr (hhi.trans hrj)))
  have hsum := sum_range_natCast_mul_two r
  have hterm (j : ℕ) (hj : j ∈ range r) : max 0 (x - j) = x - j := by
    have hjr : (j : ℝ) + 1 ≤ r := by exact_mod_cast mem_range.mp hj
    exact max_eq_right (sub_nonneg.mpr (by linarith))
  rw [← htrim, sum_congr rfl hterm, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  linarith

private theorem sum_hinge_eq {N : ℕ} {x : ℝ} (hx₀ : 0 ≤ x) (hxN : x ≤ N) :
    (∑ j ∈ range N, max 0 (x - j)) =
      (⌈x⌉ : ℤ) * x - (⌈x⌉ : ℤ) * ((⌈x⌉ : ℤ) - 1) / 2 := by
  have hc : (↑⌈x⌉₊ : ℤ) = ⌈x⌉ := Int.natCast_ceil_eq_ceil hx₀
  rw [← hc]
  push_cast
  exact sum_hinge_on_cell (Nat.ceil_le.mpr hxN)
    (by linarith [Nat.ceil_lt_add_one hx₀]) (Nat.le_ceil _)

private theorem refinedJohnsonBound_eq_hinges {M q : ℕ} (hq : 1 < q) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    refinedJohnsonBound M q θ =
      (((M : ℝ) + 1) * ((M : ℝ) * θ) -
        (∑ j ∈ range M, max 0 ((M : ℝ) * θ - j)) -
        ((q : ℝ) - 1) * (∑ j ∈ range M, max 0 ((M : ℝ) * θ / ((q : ℝ) - 1) - j))) /
      ((M : ℝ) * ((M : ℝ) - 1) / 2) := by
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) - 1 := by linarith
  have hx₀ : 0 ≤ (M : ℝ) * θ := mul_nonneg hM hθ.1
  have hxM : (M : ℝ) * θ ≤ M := mul_le_of_le_one_right hM hθ.2
  have hy₀ : 0 ≤ (M : ℝ) * θ / ((q : ℝ) - 1) := div_nonneg hx₀ hden.le
  have hyM : (M : ℝ) * θ / ((q : ℝ) - 1) ≤ M :=
    (div_le_iff₀ hden).mpr (hxM.trans (le_mul_of_one_le_right hM (by linarith)))
  rw [sum_hinge_eq hx₀ hxM, sum_hinge_eq hy₀ hyM]
  unfold refinedJohnsonBound
  field_simp
  ring

/-- Roth's refined Johnson bound is continuous on its defining interval. -/
theorem continuousOn_refinedJohnsonBound (M : ℕ) {q : ℕ} (hq : 1 < q) :
    ContinuousOn (refinedJohnsonBound M q) (Icc (0 : ℝ) 1) := by
  apply ContinuousOn.congr _ (fun θ hθ => refinedJohnsonBound_eq_hinges hq hθ)
  apply Continuous.continuousOn
  fun_prop

private theorem sum_hinge_convex (M : ℕ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => ∑ j ∈ range M, max 0 (x - j)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => max_le ?_ ?_
  · positivity
  · have h₁ := mul_le_mul_of_nonneg_left (le_max_right 0 (x - j)) ha
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right 0 (y - j)) hb
    have h : (a + b) * (j : ℝ) = j := by rw [hab, one_mul]
    nlinarith only [h, h₁, h₂]

/-- Roth's refined Johnson bound is concave on its defining interval. -/
theorem concaveOn_refinedJohnsonBound {M q : ℕ} (hM : 1 < M) (hq : 1 < q) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (refinedJohnsonBound M q) := by
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hden : 0 < (M : ℝ) * ((M : ℝ) - 1) / 2 := by positivity
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  rw [refinedJohnsonBound_eq_hinges hq hx, refinedJohnsonBound_eq_hinges hq hy,
    refinedJohnsonBound_eq_hinges hq hz]
  have h := (sum_hinge_convex M).2 (mem_univ ((M : ℝ) * x)) (mem_univ ((M : ℝ) * y)) ha hb hab
  have h' := (sum_hinge_convex M).2 (mem_univ ((M : ℝ) * x / ((q : ℝ) - 1)))
    (mem_univ ((M : ℝ) * y / ((q : ℝ) - 1))) ha hb hab
  simp only [smul_eq_mul] at h h' ⊢
  rw [show a * ((M : ℝ) * x) + b * ((M : ℝ) * y) = (M : ℝ) * (a * x + b * y) by ring] at h
  rw [show a * ((M : ℝ) * x / ((q : ℝ) - 1)) + b * ((M : ℝ) * y / ((q : ℝ) - 1)) =
    (M : ℝ) * (a * x + b * y) / ((q : ℝ) - 1) by ring] at h'
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hden]
  nlinarith only [h, mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hq'.le)]

private noncomputable def johnsonAffine (M q r s : ℕ) (θ : ℝ) : ℝ :=
  (((M : ℝ) - r - s + 1) * ((M : ℝ) * θ) +
    (r : ℝ) * ((r : ℝ) - 1) / 2 + ((q : ℝ) - 1) * s * ((s : ℝ) - 1) / 2) /
    ((M : ℝ) * ((M : ℝ) - 1) / 2)

private theorem refinedJohnsonBound_eq_johnsonAffine {M q r s : ℕ} (hq : 1 < q)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hr : r ≤ M) (hs : s ≤ M)
    (hx : (M : ℝ) * θ ∈ Icc ((r : ℝ) - 1) (r : ℝ))
    (hy : (M : ℝ) * θ / ((q : ℝ) - 1) ∈ Icc ((s : ℝ) - 1) (s : ℝ)) :
    refinedJohnsonBound M q θ = johnsonAffine M q r s θ := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [refinedJohnsonBound_eq_hinges hq hθ, sum_hinge_on_cell hr hx.1 hx.2,
    sum_hinge_on_cell hs hy.1 hy.2]
  unfold johnsonAffine
  field_simp
  ring

private theorem mem_johnsonSubcell {q r : ℕ} (hq : 1 < q) {x : ℝ}
    (hx : x ∈ Icc ((r : ℝ) - 1) (r : ℝ)) :
    x / ((q : ℝ) - 1) ∈ Icc ((⌈(r : ℝ) / ((q : ℝ) - 1)⌉₊ : ℝ) - 1)
      (⌈(r : ℝ) / ((q : ℝ) - 1)⌉₊ : ℝ) := by
  let s := ⌈(r : ℝ) / ((q : ℝ) - 1)⌉₊
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) - 1 := sub_pos.mpr hq'
  have hr0 : 0 ≤ (r : ℝ) / ((q : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) hden.le
  refine ⟨?_, (div_le_div_of_nonneg_right hx.2 hden.le).trans (Nat.le_ceil _)⟩
  apply (le_div_iff₀ hden).2
  have hlt : ((s : ℝ) - 1) * ((q : ℝ) - 1) < r := by
    have h := Nat.ceil_lt_add_one hr0
    exact (lt_div_iff₀ hden).1 (by dsimp only [s]; linarith)
  have hZ : ((s : ℤ) - 1) * ((q : ℤ) - 1) < r := by exact_mod_cast hlt
  have hZ' : ((s : ℤ) - 1) * ((q : ℤ) - 1) ≤ (r : ℤ) - 1 := by omega
  exact (show ((s : ℝ) - 1) * ((q : ℝ) - 1) ≤ (r : ℝ) - 1 by exact_mod_cast hZ').trans hx.1

private theorem johnsonSubcell_index_le {q r : ℕ} (hq : 1 < q) :
    ⌈(r : ℝ) / ((q : ℝ) - 1)⌉₊ ≤ r := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact Nat.ceil_le.mpr
    ((div_le_iff₀ (by linarith : 0 < (q : ℝ) - 1)).mpr
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)))

private theorem refinedJohnsonBound_eq_johnsonAffine_on_cell {M q r : ℕ} (hM : 0 < M)
    (hq : 1 < q) (hr₀ : 1 ≤ r) (hr : r ≤ M)
    {θ : ℝ} (hθ : θ ∈ Icc (((r : ℝ) - 1) / M) ((r : ℝ) / M)) :
    refinedJohnsonBound M q θ = johnsonAffine M q r ⌈(r : ℝ) / ((q : ℝ) - 1)⌉₊ θ := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hr₀' : (1 : ℝ) ≤ r := by exact_mod_cast hr₀
  have hx : (M : ℝ) * θ ∈ Icc ((r : ℝ) - 1) (r : ℝ) :=
    ⟨by simpa only [mul_comm θ] using (div_le_iff₀ hM').mp hθ.1,
      by simpa only [mul_comm θ] using (le_div_iff₀ hM').mp hθ.2⟩
  have hy : θ ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_nonneg (sub_nonneg.mpr hr₀') hM'.le).trans hθ.1,
      hθ.2.trans ((div_le_one hM').mpr (Nat.cast_le.mpr hr))⟩
  exact refinedJohnsonBound_eq_johnsonAffine hq hy hr
    ((johnsonSubcell_index_le hq).trans hr) hx (mem_johnsonSubcell hq hx)

private theorem johnsonAffine_sub {M q r s : ℕ} (hM : 1 < M) (x y : ℝ) :
    johnsonAffine M q r s y - johnsonAffine M q r s x =
      2 * (1 - ((r : ℝ) + s - 2) / ((M : ℝ) - 1)) * (y - x) := by
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  unfold johnsonAffine
  field_simp [ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans hM'), ne_of_gt (sub_pos.mpr hM')]
  ring

/-- On each closed cell of width 1/M, Roth's refined Johnson bound is affine
with the stated slope [Roth2006], Problem 4.27(4b), p. 131. The ceiling in
the slope combines the two ceilings of the definition. -/
theorem refinedJohnsonBound_sub_of_mem_cell {M q r : ℕ} (hM : 1 < M) (hq : 1 < q)
    (hr₀ : 1 ≤ r) (hr : r ≤ M) {x y : ℝ}
    (hx : x ∈ Icc (((r : ℝ) - 1) / M) ((r : ℝ) / M))
    (hy : y ∈ Icc (((r : ℝ) - 1) / M) ((r : ℝ) / M)) :
    refinedJohnsonBound M q y - refinedJohnsonBound M q x =
      2 * (1 - (((⌈(r : ℝ) * q / ((q : ℝ) - 1)⌉ : ℤ) : ℝ) - 2) / ((M : ℝ) - 1)) *
        (y - x) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hc : (r : ℝ) * q / ((q : ℝ) - 1) = (r : ℝ) / ((q : ℝ) - 1) + r := by
    field_simp
    ring
  rw [refinedJohnsonBound_eq_johnsonAffine_on_cell (by omega : 0 < M) hq hr₀ hr hy,
    refinedJohnsonBound_eq_johnsonAffine_on_cell (by omega : 0 < M) hq hr₀ hr hx,
    johnsonAffine_sub hM, hc, Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast,
    ← Int.natCast_ceil_eq_ceil (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hq'.le)),
    Int.cast_natCast]
  ring

private theorem affine_le_sum_hinge {r M : ℕ} (hr : r ≤ M) (x : ℝ) :
    (r : ℝ) * x - (r : ℝ) * ((r : ℝ) - 1) / 2 ≤ ∑ j ∈ range M, max 0 (x - j) := by
  have hsum := sum_range_natCast_mul_two r
  calc
    _ = ∑ j ∈ range r, (x - j : ℝ) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith
    _ ≤ ∑ j ∈ range r, max 0 (x - j) := sum_le_sum fun _ _ => le_max_right _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hr) fun _ _ _ => le_max_left _ _

private theorem refinedJohnsonBound_le_johnsonAffine {M q r s : ℕ} (hM : 1 < M)
    (hq : 1 < q) (hr : r ≤ M) (hs : s ≤ M) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    refinedJohnsonBound M q θ ≤ johnsonAffine M q r s θ := by
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hdM : 0 < (M : ℝ) * ((M : ℝ) - 1) / 2 := by positivity
  have hdq : 0 < (q : ℝ) - 1 := sub_pos.mpr hq'
  rw [refinedJohnsonBound_eq_hinges hq hθ]
  unfold johnsonAffine
  rw [div_le_div_iff_of_pos_right hdM]
  have hx := affine_le_sum_hinge hr ((M : ℝ) * θ)
  have hy := affine_le_sum_hinge hs ((M : ℝ) * θ / ((q : ℝ) - 1))
  have heq : ((q : ℝ) - 1) * ((M : ℝ) * θ / ((q : ℝ) - 1)) = (M : ℝ) * θ := by
    field_simp
  have hh := mul_le_mul_of_nonneg_left hy hdq.le
  have heqs := congrArg (fun z => (s : ℝ) * z) heq
  nlinarith only [hx, hh, heqs]

private theorem refinedJohnsonBound_eq_johnsonAffine_ceil {M q : ℕ} (hq : 1 < q)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    refinedJohnsonBound M q θ =
      johnsonAffine M q ⌈(M : ℝ) * θ⌉₊ ⌈(M : ℝ) * θ / ((q : ℝ) - 1)⌉₊ θ := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hx : 0 ≤ (M : ℝ) * θ := mul_nonneg (Nat.cast_nonneg _) hθ.1
  have hy : 0 ≤ (M : ℝ) * θ / ((q : ℝ) - 1) := div_nonneg hx (sub_nonneg.mpr hq'.le)
  unfold refinedJohnsonBound johnsonAffine
  dsimp only
  rw [← Int.natCast_ceil_eq_ceil hx, ← Int.natCast_ceil_eq_ceil hy]
  push_cast
  rfl

private theorem refinedJohnsonCeil_le {M q : ℕ} (hq : 1 < q) {θ : ℝ}
    (hθ : θ ≤ 1) :
    ⌈(M : ℝ) * θ⌉₊ ≤ M ∧ ⌈(M : ℝ) * θ / ((q : ℝ) - 1)⌉₊ ≤ M := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hx : (M : ℝ) * θ ≤ M := mul_le_of_le_one_right hM hθ
  exact ⟨Nat.ceil_le.mpr hx, Nat.ceil_le.mpr
    ((div_le_iff₀ (by linarith : 0 < (q : ℝ) - 1)).mpr
      (hx.trans (le_mul_of_one_le_right hM (by linarith))))⟩

/-- The refined Johnson function is strictly increasing below the left endpoint
of the plateau specified in Roth's Problem 4.27(4). -/
theorem strictMonoOn_refinedJohnsonBound {M q : ℕ} (hM : 1 < M) (hq : 1 < q) :
    StrictMonoOn (refinedJohnsonBound M q)
      (Ioo 0 (1 - (⌈(M : ℝ) / q⌉₊ : ℝ) / M)) := by
  intro x hx y hy hxy
  let c := ⌈(M : ℝ) / q⌉₊
  let r := ⌈(M : ℝ) * y⌉₊
  let s := ⌈(M : ℝ) * y / ((q : ℝ) - 1)⌉₊
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hM0 : 0 < (M : ℝ) := by positivity
  have hq0 : 0 < (q : ℝ) := by positivity
  have hMθ : (M : ℝ) * y < M - c := by
    calc
      _ < (M : ℝ) * (1 - (c : ℝ) / M) := mul_lt_mul_of_pos_left hy.2 hM0
      _ = _ := by field_simp
  have hcM : c ≤ M := by
    apply (Nat.cast_le (α := ℝ)).mp
    linarith [mul_nonneg hM0.le hy.1.le]
  have hr : r ≤ M - c := Nat.ceil_le.mpr (by rw [Nat.cast_sub hcM]; exact hMθ.le)
  have hs : s ≤ c := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (sub_pos.mpr hq')).2
    have h := (div_le_iff₀ hq0).mp (Nat.le_ceil ((M : ℝ) / q))
    linarith
  have hx' : x ∈ Icc (0 : ℝ) 1 :=
    ⟨hx.1.le, hx.2.le.trans (sub_le_self _ (by positivity))⟩
  have hy' : y ∈ Icc (0 : ℝ) 1 :=
    ⟨hy.1.le, hy.2.le.trans (sub_le_self _ (by positivity))⟩
  rw [refinedJohnsonBound_eq_johnsonAffine_ceil hq hy']
  change _ < johnsonAffine M q r s y
  refine (refinedJohnsonBound_le_johnsonAffine (r := r) (s := s) hM hq
    (by omega) (by omega) hx').trans_lt ?_
  apply sub_pos.mp
  rw [johnsonAffine_sub hM]
  have hrs : (r : ℝ) + s ≤ M := by
    exact_mod_cast (by omega : r + s ≤ M)
  apply mul_pos _ (sub_pos.mpr hxy)
  apply mul_pos (by norm_num)
  exact sub_pos.mpr ((div_lt_one (sub_pos.mpr hM')).mpr (by linarith))

/-- The refined Johnson function is strictly decreasing above the right
endpoint of the plateau specified in Roth's Problem 4.27(4). -/
theorem strictAntiOn_refinedJohnsonBound {M q : ℕ} (hM : 1 < M) (hq : 1 < q) :
    StrictAntiOn (refinedJohnsonBound M q)
      (Ioo (1 - (⌊(M : ℝ) / q⌋₊ : ℝ) / M) 1) := by
  intro x hx y hy hxy
  let f := ⌊(M : ℝ) / q⌋₊
  let r := ⌈(M : ℝ) * x⌉₊
  let s := ⌈(M : ℝ) * x / ((q : ℝ) - 1)⌉₊
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hM0 : 0 < (M : ℝ) := by positivity
  have hq0 : 0 < (q : ℝ) := by positivity
  have hMθ : (M : ℝ) - f < (M : ℝ) * x := by
    calc
      _ = (M : ℝ) * (1 - (f : ℝ) / M) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left hx.1 hM0
  have hf₀ : 0 ≤ (M : ℝ) / q := by positivity
  have hf : (f : ℝ) * q ≤ M := (le_div_iff₀ hq0).mp (Nat.floor_le hf₀)
  have hfM : (f : ℝ) ≤ M := (le_mul_of_one_le_right (Nat.cast_nonneg _) hq'.le).trans hf
  have hr : M - f < r := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_sub (Nat.cast_le.mp hfM)]
    exact hMθ.trans_le (Nat.le_ceil _)
  have hs : f < s := by
    apply (Nat.cast_lt (α := ℝ)).mp
    refine ((lt_div_iff₀ (sub_pos.mpr hq')).mpr ?_).trans_le (Nat.le_ceil _)
    linarith
  have hx' : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(sub_nonneg.mpr ((div_le_one hM0).mpr hfM)).trans hx.1.le, hx.2.le⟩
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hx'.1.trans hxy.le, hy.2.le⟩
  obtain ⟨hrM, hsM⟩ := refinedJohnsonCeil_le hq hx'.2
  rw [refinedJohnsonBound_eq_johnsonAffine_ceil hq hx']
  refine (refinedJohnsonBound_le_johnsonAffine hM hq hrM hsM hy').trans_lt ?_
  apply sub_neg.mp
  rw [johnsonAffine_sub hM]
  have hrs : (M : ℝ) + 2 ≤ (r : ℝ) + s := by
    exact_mod_cast (by have := (Nat.cast_le (α := ℝ)).mp hfM; omega : M + 2 ≤ r + s)
  apply mul_neg_of_neg_of_pos _ (sub_pos.mpr hxy)
  apply mul_neg_of_pos_of_neg (by norm_num)
  exact sub_neg.mpr ((one_lt_div (sub_pos.mpr hM')).mpr (by linarith))

/-- The refined Johnson function is constant between the two rounded rate
thresholds of Roth's Problem 4.27(4). If the thresholds coincide, the open
interval is empty. -/
theorem refinedJohnsonBound_eq_of_mem_flat_interval {M q : ℕ} (hM : 1 < M) (hq : 1 < q)
    {x y : ℝ}
    (hx : x ∈ Ioo (1 - (⌈(M : ℝ) / q⌉₊ : ℝ) / M)
      (1 - (⌊(M : ℝ) / q⌋₊ : ℝ) / M))
    (hy : y ∈ Ioo (1 - (⌈(M : ℝ) / q⌉₊ : ℝ) / M)
      (1 - (⌊(M : ℝ) / q⌋₊ : ℝ) / M)) :
    refinedJohnsonBound M q x = refinedJohnsonBound M q y := by
  let f := ⌊(M : ℝ) / q⌋₊
  let c := ⌈(M : ℝ) / q⌉₊
  let r := M - f
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hM0 : 0 < (M : ℝ) := by positivity
  have hq0 : 0 < (q : ℝ) := by positivity
  have hf₀ : 0 ≤ (M : ℝ) / q := by positivity
  have hflo : (f : ℝ) ≤ (M : ℝ) / q := Nat.floor_le hf₀
  have hfhi : (M : ℝ) / q < (f : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfc : f ≤ c := by
    exact_mod_cast hflo.trans (Nat.le_ceil ((M : ℝ) / q))
  have hfc' : c ≤ f + 1 := Nat.ceil_le.mpr (by push_cast; exact hfhi.le)
  change x ∈ Ioo (1 - (c : ℝ) / M) (1 - (f : ℝ) / M) at hx
  have hfne : f ≠ c := by
    intro h
    rw [h] at hx
    exact lt_asymm hx.1 hx.2
  have hceq : c = f + 1 := by omega
  have hceq' : (c : ℝ) = (f : ℝ) + 1 := by exact_mod_cast hceq
  have hflt : (f : ℝ) < (M : ℝ) / q := by
    refine lt_of_le_of_ne hflo ?_
    intro h
    have hh := congrArg Nat.ceil h
    rw [Nat.ceil_natCast] at hh
    exact hfne hh
  have hfM : f ≤ M := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact hflo.trans <| (div_le_self (Nat.cast_nonneg _) hq'.le)
  have hcM : c ≤ M := Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) hq'.le)
  have hrcast : (r : ℝ) = (M : ℝ) - f := Nat.cast_sub hfM
  have hleft : (q : ℝ) * f + 1 ≤ M := by
    have h : q * f < M := by
      exact_mod_cast (by simpa [mul_comm] using (lt_div_iff₀ hq0).mp hflt :
        (q : ℝ) * f < M)
    exact_mod_cast Nat.succ_le_of_lt h
  have hright : (M : ℝ) + 1 ≤ (q : ℝ) * c := by
    have h : M < q * c := by
      exact_mod_cast (by simpa [mul_comm, hceq'] using (div_lt_iff₀ hq0).mp hfhi :
        (M : ℝ) < (q : ℝ) * c)
    exact_mod_cast Nat.succ_le_of_lt h
  have hl (θ : ℝ) (hθ : θ ∈ Ioo (1 - (c : ℝ) / M) (1 - (f : ℝ) / M)) :
      refinedJohnsonBound M q θ = johnsonAffine M q r c θ := by
    have hθ₀ : 0 ≤ θ :=
      (sub_nonneg.mpr ((div_le_one hM0).mpr (Nat.cast_le.mpr hcM))).trans hθ.1.le
    have hθ₁ : θ ≤ 1 := hθ.2.le.trans (sub_le_self _ (by positivity))
    have hl : (M : ℝ) - c < (M : ℝ) * θ := by
      calc
        _ = (M : ℝ) * (1 - (c : ℝ) / M) := by field_simp
        _ < _ := mul_lt_mul_of_pos_left hθ.1 hM0
    have hu : (M : ℝ) * θ < (M : ℝ) - f := by
      calc
        _ < (M : ℝ) * (1 - (f : ℝ) / M) := mul_lt_mul_of_pos_left hθ.2 hM0
        _ = _ := by field_simp
    have hcell : (M : ℝ) * θ ∈ Icc ((r : ℝ) - 1) (r : ℝ) := by
      rw [hrcast]
      exact ⟨by linarith, hu.le⟩
    have hsubcell : (M : ℝ) * θ / ((q : ℝ) - 1) ∈ Icc ((c : ℝ) - 1) (c : ℝ) := by
      have hq1 : 0 < (q : ℝ) - 1 := sub_pos.mpr hq'
      exact ⟨(le_div_iff₀ hq1).2 (by nlinarith only [hl, hleft, hceq']),
        (div_le_iff₀ hq1).2 (by nlinarith only [hu, hright, hceq'])⟩
    exact refinedJohnsonBound_eq_johnsonAffine hq ⟨hθ₀, hθ₁⟩
      (Nat.sub_le _ _) hcM hcell hsubcell
  rw [hl x hx, hl y hy]
  apply sub_eq_zero.mp
  rw [johnsonAffine_sub hM, show (r : ℝ) + c - 2 = (M : ℝ) - 1 by linarith,
    div_self (sub_pos.mpr hM').ne', sub_self, mul_zero, zero_mul]

section Attainment

variable {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

private theorem exists_refinedComposition {M r s : ℕ} (hrM : r ≤ M)
    (hlo : (Fintype.card A - 1) * s ≤ r)
    (hhi : r ≤ (Fintype.card A - 1) * (s + 1)) :
    ∃ b : A → ℕ,
      (∑ a, b a) = M ∧
      (∑ a ∈ (univ : Finset A).erase 0, b a) = r ∧
      (∑ a, (b a : ℝ) ^ 2) =
        ((M : ℝ) - r) ^ 2 + (2 * (s : ℝ) + 1) * r -
          ((Fintype.card A : ℝ) - 1) * (s + 1) * s ∧
      b 0 = M - r ∧ ∀ a ≠ 0, b a ≤ s + 1 := by
  let U := (univ : Finset A).erase 0
  have hU : U.card = Fintype.card A - 1 := by
    simp [U]
  have hUA : (U.card : ℝ) = (Fintype.card A : ℝ) - 1 := by
    rw [hU, Nat.cast_sub Fintype.card_pos]
    norm_num
  let e := r - U.card * s
  have he : e ≤ U.card := by
    dsimp [e]
    rw [← hU, mul_add, mul_one] at hhi
    omega
  obtain ⟨T, hTU, hT⟩ := exists_subset_card_eq he
  let b : A → ℕ := fun a => if a = 0 then M - r else s + if a ∈ T then 1 else 0
  have hb0 : b 0 = M - r := ite_eq_left rfl
  have hb (a : A) (ha : a ∈ U) : b a = s + if a ∈ T then 1 else 0 :=
    ite_eq_right (ne_of_mem_erase ha)
  have hind : (∑ a ∈ U, if a ∈ T then 1 else 0) = T.card := by
    rw [← card_filter]
    congr 1
    ext a
    exact mem_filter.trans (and_iff_right_of_imp fun h => hTU h)
  have hs : (∑ a ∈ U, b a) = r := by
    rw [sum_congr rfl hb, sum_add_distrib, sum_const, smul_eq_mul, hind, hT]
    exact Nat.add_sub_of_le (hU ▸ hlo)
  refine ⟨b, ?_, hs, ?_, hb0, ?_⟩
  · rw [← sum_erase_add _ _ (mem_univ 0), hs, hb0]
    exact Nat.add_sub_of_le hrM
  · rw [← sum_erase_add _ _ (mem_univ 0), hb0, Nat.cast_sub hrM]
    have hsq (a : A) (ha : a ∈ U) :
        (b a : ℝ) ^ 2 = (2 * (s : ℝ) + 1) * (b a : ℝ) -
          ((s : ℝ) + 1) * s := by
      rw [hb a ha]
      by_cases h : a ∈ T <;> simp only [h, ite_true, ite_false, Nat.cast_add, Nat.cast_one,
        Nat.cast_zero] <;> ring
    rw [sum_congr rfl hsq, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hUA,
      ← Nat.cast_sum, hs]
    ring
  · intro a ha
    rw [hb a (mem_erase.mpr ⟨ha, mem_univ _⟩)]
    split <;> omega

omit [DecidableEq A] [Zero A] in
private theorem sum_sq_lt_of_lt {M : ℕ} (hM : 0 < M)
    (b : A → ℕ) (hs : (∑ a, b a) = M) (hb : ∀ a, b a < M) :
    (∑ a, (b a : ℝ) ^ 2) < (M : ℝ) ^ 2 := by
  classical
  have hsome : ∃ a, 0 < b a := by
    by_contra! h
    have hz : (∑ a, b a) = 0 := sum_eq_zero fun a _ => Nat.eq_zero_of_le_zero (h a)
    omega
  obtain ⟨a, ha⟩ := hsome
  calc
    _ < ∑ a, (M : ℝ) * (b a : ℝ) := by
      apply sum_lt_sum
      · intro c _
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hb c).le)
          (Nat.cast_nonneg _)
      · refine ⟨a, mem_univ _, ?_⟩
        rw [sq]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hb a) (by exact_mod_cast ha)
    _ = _ := by rw [← mul_sum, ← Nat.cast_sum, hs, ← sq]

omit [Fintype A] [Zero A] in
private theorem hammingDist_repeat {I : Type*} [Fintype I] (N : ℕ) (x y : I → A) :
    hammingDist (fun p : Fin N × I => x p.2) (fun p => y p.2) = N * hammingDist x y := by
  rw [Cslib.ForMathlib.hammingDist_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private theorem rational_mix (y : ℚ) (hy : 0 < y) (hy' : y ≤ 1) :
    ∃ u v : ℕ, 0 < v ∧ (v : ℝ) = (y : ℝ) * ((u : ℝ) + (v : ℝ)) := by
  have hnum : 0 < y.num := Rat.num_pos.mpr hy
  have hden : 0 < y.den := y.den_pos
  have hnum_cast : (y.num.natAbs : ℝ) = (y.num : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
  have hprod : (y : ℝ) * (y.den : ℝ) = y.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (by positivity)]
  have hle : y.num.natAbs ≤ y.den := by
    have : (y : ℝ) ≤ 1 := by exact_mod_cast hy'
    exact_mod_cast (show (y.num.natAbs : ℝ) ≤ (y.den : ℝ) by
      rw [hnum_cast, ← hprod]
      nlinarith only [this, show 0 < (y.den : ℝ) by positivity])
  refine ⟨y.den - y.num.natAbs, y.num.natAbs, Int.natAbs_pos.mpr hnum.ne', ?_⟩
  rw [Nat.cast_sub hle, sub_add_cancel, hprod, hnum_cast]

omit [Zero A] in
private theorem composition_hammingDist_real {M : ℕ} (hM : 1 < M)
    {b : A → ℕ} (hb : (∑ a, b a) = M) {i j : Fin M} (hij : i ≠ j) :
      (M : ℝ) * ((M : ℝ) - 1) *
        hammingDist (CompositionColumn.row (count := b) i) (CompositionColumn.row j) =
        (Fintype.card (CompositionColumn (Fin M) A b) : ℝ) *
          ((M : ℝ) ^ 2 - ∑ a, (b a : ℝ) ^ 2) := by
  have hsqle : (∑ a, b a ^ 2) ≤ M ^ 2 := by
    rw [sq]
    calc
      _ ≤ ∑ a, M * b a := sum_le_sum fun a _ => by
        have hba : b a ≤ M := hb ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
        exact sq (b a) ▸ Nat.mul_le_mul_right (b a) hba
      _ = _ := by rw [← mul_sum, hb]
  have hh := congrArg (Nat.cast : ℕ → ℝ)
    (CompositionColumn.card_mul_pred_mul_hammingDist_row (count := b) hij)
  rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ M),
    Nat.cast_one, Nat.cast_mul, Nat.cast_sub hsqle] at hh
  push_cast at hh
  exact hh

/- The two fixed-composition families are repeated using the size of the other
family as a common factor. Their normalized distances are affine in the
nonzero totals, so the two double counts give the desired weight and distance.
The positive contribution from the upper family proves injectivity. -/
private theorem mix_compositions {M : ℕ} (hM : 1 < M)
    {u v r ρ : ℕ} (hv : 0 < v) {θ δ a k : ℝ}
    (havg : (u : ℝ) * r + (v : ℝ) * ρ = ((u : ℝ) + v) * ((M : ℝ) * θ))
    (hfJ : a * ((M : ℝ) * θ) + k = (M : ℝ) * ((M : ℝ) - 1) * δ)
    {b₀ b₁ : A → ℕ} (hsum₀ : (∑ c, b₀ c) = M) (hsum₁ : (∑ c, b₁ c) = M)
    (hw₀ : (∑ c ∈ univ.erase 0, b₀ c) = r) (hw₁ : (∑ c ∈ univ.erase 0, b₁ c) = ρ)
    (hsq₀ : ((M : ℝ) ^ 2 - ∑ c, (b₀ c : ℝ) ^ 2) = a * r + k)
    (hsq₁ : ((M : ℝ) ^ 2 - ∑ c, (b₁ c : ℝ) ^ 2) = a * ρ + k)
    (hfρ : 0 < a * (ρ : ℝ) + k) :
    ∃ (n : ℕ) (encode : Fin M → Fin n → A),
      0 < n ∧ Function.Injective encode ∧
      (∀ i, (hammingNorm (encode i) : ℝ) = θ * n) ∧
      ∀ i j, i ≠ j → (hammingDist (encode i) (encode j) : ℝ) = δ * n := by
  classical
  let x : ℝ := (M : ℝ) * θ
  let f (z : ℝ) : ℝ := a * z + k
  let D : ℝ := (M : ℝ) * ((M : ℝ) - 1)
  change (u : ℝ) * r + (v : ℝ) * ρ = ((u : ℝ) + v) * x at havg
  change f x = D * δ at hfJ
  change _ = f r at hsq₀
  change _ = f ρ at hsq₁
  have hM₂ : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hDpos : 0 < D := mul_pos (by positivity) (by linarith only [hM₂])
  let I₀ := CompositionColumn (Fin M) A b₀
  let I₁ := CompositionColumn (Fin M) A b₁
  let c₀ := Fintype.card I₀
  let c₁ := Fintype.card I₁
  have hc₀ : 0 < c₀ := by
    apply Fintype.card_pos_iff.mpr
    exact CompositionColumn.nonempty_of_sum_eq_card (by simpa only [Fintype.card_fin] using hsum₀)
  have hc₁ : 0 < c₁ := by
    apply Fintype.card_pos_iff.mpr
    exact CompositionColumn.nonempty_of_sum_eq_card (by simpa only [Fintype.card_fin] using hsum₁)
  let V := (Fin (u * c₁) × I₀) ⊕ (Fin (v * c₀) × I₁)
  let n := Fintype.card V
  have hn : n = (u + v) * (c₀ * c₁) := by
    dsimp only [n, V, c₀, c₁]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let append (z₀ : I₀ → A) (z₁ : I₁ → A) : Fin n → A :=
    Sum.elim (fun p => z₀ p.2) (fun p => z₁ p.2) ∘ e
  have happend (z₀ w₀ : I₀ → A) (z₁ w₁ : I₁ → A) :
      hammingDist (append z₀ z₁) (append w₀ w₁) =
        u * c₁ * hammingDist z₀ w₀ + v * c₀ * hammingDist z₁ w₁ := by
    let Z : V → A := Sum.elim (fun p => z₀ p.2) (fun p => z₁ p.2)
    let W : V → A := Sum.elim (fun p => w₀ p.2) (fun p => w₁ p.2)
    have he : hammingDist (Z ∘ e) (W ∘ e) = hammingDist Z W := by
      rw [hammingDist, hammingDist]
      exact card_equiv e (fun _ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply])
    change hammingDist (Z ∘ e) (W ∘ e) = _
    rw [he, hammingDist_sum_type]
    change hammingDist (fun p : Fin (u * c₁) × I₀ => z₀ p.2) (fun p => w₀ p.2) +
      hammingDist (fun p : Fin (v * c₀) × I₁ => z₁ p.2) (fun p => w₁ p.2) = _
    rw [hammingDist_repeat, hammingDist_repeat]
  -- Apply the same weighted double count to distance from zero and between rows.
  have hnormalized {l l₀ l₁ d t₀ t₁ t : ℝ} (hd : d ≠ 0)
      (hl : l = (u : ℝ) * c₁ * l₀ + (v : ℝ) * c₀ * l₁)
      (h₀ : d * l₀ = (c₀ : ℝ) * t₀) (h₁ : d * l₁ = (c₁ : ℝ) * t₁)
      (ht : (u : ℝ) * t₀ + (v : ℝ) * t₁ = ((u : ℝ) + v) * (d * t)) :
      l = t * n := by
    apply mul_left_cancel₀ hd
    rw [hl, hn]
    push_cast
    linear_combination (u : ℝ) * c₁ * h₀ + (v : ℝ) * c₀ * h₁ + (c₀ : ℝ) * c₁ * ht
  let T (i : Fin M) : Fin n → A := append (CompositionColumn.row i) (CompositionColumn.row i)
  have hweight (i : Fin M) : (hammingNorm (T i) : ℝ) = θ * n := by
    have h₀ := CompositionColumn.card_mul_hammingNorm_row (count := b₀) i
    have h₁ := CompositionColumn.card_mul_hammingNorm_row (count := b₁) i
    rw [Fintype.card_fin, hw₀] at h₀
    rw [Fintype.card_fin, hw₁] at h₁
    have hz : append 0 0 = 0 := by
      funext j
      change Sum.elim (fun _ => 0) (fun _ => 0) (e j) = 0
      cases e j <;> rfl
    have h := happend (CompositionColumn.row i) 0 (CompositionColumn.row i) 0
    rw [hz, hammingDist_zero_right, hammingDist_zero_right, hammingDist_zero_right] at h
    refine hnormalized (show (M : ℝ) ≠ 0 by positivity)
      (l₀ := hammingNorm (CompositionColumn.row (count := b₀) i))
      (l₁ := hammingNorm (CompositionColumn.row (count := b₁) i)) ?_ ?_ ?_ havg
    · exact_mod_cast h
    · exact_mod_cast h₀
    · exact_mod_cast h₁
  have hdist (i j : Fin M) (hij : i ≠ j) :
      (hammingDist (T i) (T j) : ℝ) = δ * n := by
    have h₀ := composition_hammingDist_real hM hsum₀ hij
    have h₁ := composition_hammingDist_real hM hsum₁ hij
    rw [hsq₀] at h₀
    rw [hsq₁] at h₁
    refine hnormalized hDpos.ne' ?_ h₀ h₁ ?_
    · exact_mod_cast (happend (CompositionColumn.row i) (CompositionColumn.row j)
        (CompositionColumn.row i) (CompositionColumn.row j))
    · dsimp only [f] at hfJ ⊢
      linear_combination a * havg + ((u : ℝ) + v) * hfJ
  refine ⟨n, T, ?_, ?_, hweight, hdist⟩
  · rw [hn]
    exact mul_pos (by omega) (mul_pos hc₀ hc₁)
  · intro i j heq
    by_contra! hij
    have h := composition_hammingDist_real hM hsum₁ hij
    rw [hsq₁] at h
    have hp : 0 < (hammingDist (CompositionColumn.row (count := b₁) i)
        (CompositionColumn.row j) : ℝ) := by
      apply pos_of_mul_pos_right _ hDpos.le
      change (0 : ℝ) < (M : ℝ) * ((M : ℝ) - 1) * _
      rw [h]
      exact mul_pos (by exact_mod_cast hc₁) hfρ
    have hmix := happend (CompositionColumn.row i) (CompositionColumn.row j)
      (CompositionColumn.row i) (CompositionColumn.row j)
    change hammingDist (T i) (T j) = _ at hmix
    rw [heq, hammingDist_self] at hmix
    have := Nat.mul_pos (Nat.mul_pos hv hc₀) (by exact_mod_cast hp)
    omega

/-- Every positive rational radius in the Johnson range is attained by an
equidistant code with all codewords at that relative weight.
[Roth2006], Problem 4.28, p. 131. -/
theorem exists_equidistant_code_attaining_refinedJohnson {M : ℕ} (hM : 1 < M)
    (hq : 2 ≤ Fintype.card A) (θ : ℚ) (hθ : 0 < θ)
    (hθ' : (θ : ℝ) ≤ 1 - 1 / (Fintype.card A : ℝ)) :
    ∃ (n : ℕ) (encode : Fin M → Fin n → A),
      0 < n ∧ Function.Injective encode ∧
      (∀ i, (hammingNorm (encode i) : ℝ) = (θ : ℝ) * n) ∧
      ∀ i j, i ≠ j →
        (hammingDist (encode i) (encode j) : ℝ) =
          refinedJohnsonBound M (Fintype.card A) (θ : ℝ) * n := by
  classical
  -- Construct the compositions at the two ends of the ceiling interval.
  let q := Fintype.card A
  let Q := q - 1
  let x : ℝ := (M : ℝ) * (θ : ℝ)
  let ρ : ℕ := ⌈x⌉₊
  let σ : ℕ := ⌈x / (Q : ℝ)⌉₊
  let r := ρ - 1
  let s := σ - 1
  have hM₂ : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : (Q : ℝ) = (q : ℝ) - 1 := by
    rw [show Q = q - 1 from rfl, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hQpos : 0 < (Q : ℝ) := by linarith only [hQ, hq₂]
  have hx : 0 < x := mul_pos (by positivity) (by exact_mod_cast hθ)
  have hx' : x ≤ (M : ℝ) * ((Q : ℝ) / q) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    convert hθ' using 1
    rw [hQ, sub_div, div_self (by positivity : (q : ℝ) ≠ 0)]
  have hθ_le : (θ : ℝ) ≤ 1 := hθ'.trans (sub_le_self _ (by positivity))
  have hρM : ρ ≤ M := (refinedJohnsonCeil_le (by omega : 1 < q) hθ_le).1
  have hρ : 0 < ρ := Nat.ceil_pos.mpr hx
  have hσ : 0 < σ := Nat.ceil_pos.mpr (div_pos hx hQpos)
  have hr : r + 1 = ρ := Nat.sub_add_cancel hρ
  have hs : s + 1 = σ := Nat.sub_add_cancel hσ
  have hrR : (r : ℝ) + 1 = ρ := by exact_mod_cast hr
  have hsR : (s : ℝ) + 1 = σ := by exact_mod_cast hs
  have hσM : σ ≤ M - 1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one, div_le_iff₀ hQpos]
    have hm_q : (M : ℝ) / q ≤ (M : ℝ) - 1 := by
      rw [div_le_iff₀ (by linarith only [hq₂])]
      nlinarith only [mul_nonneg (show 0 ≤ (M : ℝ) - 1 by linarith only [hM₂])
        (show 0 ≤ (q : ℝ) - 2 by linarith only [hq₂]), hM₂]
    calc
      x ≤ (M : ℝ) * ((Q : ℝ) / q) := hx'
      _ = ((M : ℝ) / q) * Q := by ring
      _ ≤ ((M : ℝ) - 1) * Q := mul_le_mul_of_nonneg_right hm_q hQpos.le
  have hlos : Q * s ≤ r := by
    have hlt : (s : ℝ) < x / (Q : ℝ) := Nat.lt_ceil.mp (by omega : s < σ)
    have : Q * s < ρ := by
      apply Nat.lt_ceil.mpr
      push_cast
      rw [mul_comm]
      exact (lt_div_iff₀ hQpos).mp hlt
    omega
  have hhis : ρ ≤ Q * (s + 1) := by
    apply Nat.ceil_le.mpr
    rw [hs]
    push_cast
    rw [mul_comm]
    exact (div_le_iff₀ hQpos).mp (Nat.le_ceil (x / (Q : ℝ)))
  obtain ⟨b₀, hsum₀, hw₀, hsq₀, -, -⟩ :=
    exists_refinedComposition (A := A) (by omega : r ≤ M) hlos (by omega : r ≤ Q * (s + 1))
  obtain ⟨b₁, hsum₁, hw₁, hsq₁, hb₁z, hb₁nz⟩ :=
    exists_refinedComposition (A := A) hρM (by omega : Q * s ≤ ρ) hhis
  -- The numerator and denominator of the rational interpolation coefficient
  -- determine the multiplicities of the two column ensembles.
  let y : ℚ := (M : ℚ) * θ - r
  have hy : (y : ℝ) = x - r := by simp only [y, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, x]
  have hrx : (r : ℝ) < x := Nat.lt_ceil.mp (by omega : r < ρ)
  have hy₀ : 0 < (y : ℝ) := hy.symm ▸ sub_pos.mpr hrx
  have hy₁ : (y : ℝ) ≤ 1 := by rw [hy]; linarith only [Nat.le_ceil x, hrR]
  obtain ⟨u, v, hv, huv⟩ := rational_mix y (by exact_mod_cast hy₀) (by exact_mod_cast hy₁)
  have havg : (u : ℝ) * r + (v : ℝ) * ρ = ((u : ℝ) + v) * x := by
    calc
      _ = ((u : ℝ) + v) * r + v := by rw [← hrR]; ring
      _ = ((u : ℝ) + v) * r + (y : ℝ) * ((u : ℝ) + v) := congrArg (_ + ·) huv
      _ = _ := by rw [hy]; ring
  -- The exact squared counts at the endpoints evaluate the refined affine bound.
  let D : ℝ := (M : ℝ) * ((M : ℝ) - 1)
  let f (z : ℝ) : ℝ :=
    2 * ((M : ℝ) - ρ - σ + 1) * z + ((ρ : ℝ) * (ρ - 1) + (Q : ℝ) * σ * (σ - 1))
  have hfJ : f x = D * refinedJohnsonBound M q (θ : ℝ) := by
    rw [refinedJohnsonBound_eq_johnsonAffine_ceil (by omega : 1 < q)
      ⟨by exact_mod_cast hθ.le, hθ_le⟩, ← hQ]
    dsimp only [johnsonAffine, f, D, ρ, σ, x]
    rw [← hQ]
    field_simp [show (M : ℝ) ≠ 0 by positivity, show (M : ℝ) - 1 ≠ 0 by linarith only [hM₂]]
    ring
  have hsq₀' : ((M : ℝ) ^ 2 - ∑ a, (b₀ a : ℝ) ^ 2) = f r := by
    simp only [hsq₀, show (Fintype.card A : ℝ) - 1 = (Q : ℝ) from hQ.symm, f, ← hrR, ← hsR]
    ring
  have hsq₁' : ((M : ℝ) ^ 2 - ∑ a, (b₁ a : ℝ) ^ 2) = f ρ := by
    simp only [hsq₁, show (Fintype.card A : ℝ) - 1 = (Q : ℝ) from hQ.symm, f, ← hsR]
    ring
  have hsum₁_lt : (∑ a, (b₁ a : ℝ) ^ 2) < (M : ℝ) ^ 2 := by
    apply sum_sq_lt_of_lt (by omega) _ hsum₁
    intro a
    by_cases ha : a = 0
    · rw [ha, hb₁z]
      omega
    · exact (hb₁nz a ha).trans_lt (by omega)
  have hfρ : 0 < f ρ := hsq₁' ▸ sub_pos.mpr hsum₁_lt
  exact mix_compositions hM hv
    (a := 2 * ((M : ℝ) - ρ - σ + 1))
    (k := (ρ : ℝ) * (ρ - 1) + (Q : ℝ) * σ * (σ - 1))
    havg hfJ hsum₀ hsum₁ hw₀ hw₁ hsq₀' hsq₁' hfρ

end Attainment

end Cslib.Code
