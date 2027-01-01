/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.Gaxpy
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous cache blocking for matrix multiplication

[GolubVanLoan2013], §1.5.4, pp. 47–48. The three resident blocks have areas
`x * y`, `x * z`, and `y * z`. Equation (1.5.5) limits their sum to cache capacity
`M`. Maximizing arithmetic per update gives side length `√(M / 3)`, so the
block count per axis is `n / √(M / 3)`. This corrects the printed `√(n² / (3M))`
in (1.5.6), which would allocate three times the cache to each block.
The relaxation ignores integrality, transfer costs and physical layout.
-/

public section

namespace Cslib.LinearAlgebra

open Real Finset

variable {x y z M : ℝ}

private theorem tile_area_bound (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x * y + x * z + y * z ≤ M) :
    (x * y * z) ^ 2 ≤ (M / 3) ^ 3 ∧
      ((x * y * z) ^ 2 = (M / 3) ^ 3 → x * y = M / 3 ∧ x * z = M / 3 ∧ y * z = M / 3) := by
  let a : Fin 3 → ℝ := ![x * y, x * z, y * z]
  let w : Fin 3 → ℝ := fun _ => (3 : ℝ)⁻¹
  have hw : ∀ i ∈ univ, 0 < w i := by intros; unfold w; positivity
  have hs : ∑ i, w i = 1 := by norm_num [w]
  have ha : ∀ i ∈ univ, 0 ≤ a i := by
    intro i _
    fin_cases i <;> simp [a, hx.le, hy.le, hz.le, mul_nonneg]
  let g := ∏ i, a i ^ w i
  have hg : 0 ≤ g := prod_nonneg fun i hi => Real.rpow_nonneg (ha i hi) _
  have hc : g ^ 3 = (x * y * z) ^ 2 := by
    unfold g
    rw [← Finset.prod_pow]
    have hi (i : Fin 3) : (a i ^ w i) ^ 3 = a i := by
      simpa [w] using Real.rpow_inv_natCast_pow (ha i (mem_univ _)) (by decide : 3 ≠ 0)
    simp only [hi, Fin.prod_univ_three]
    change x * y * (x * z) * (y * z) = _
    ring
  have hav : ∑ i, w i * a i = (x * y + x * z + y * z) / 3 := by
    simp [Fin.sum_univ_three, w, a]
    ring
  have hl : g ≤ ∑ i, w i * a i :=
    Real.geom_mean_le_arith_mean_weighted univ w a (fun i hi => (hw i hi).le) hs ha
  have hu : ∑ i, w i * a i ≤ M / 3 := by rw [hav]; exact div_le_div_of_nonneg_right h (by norm_num)
  rw [← hc]
  refine ⟨pow_le_pow_left₀ hg (hl.trans hu) _, fun he => ?_⟩
  have heq : M / 3 ≤ g := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hg he.ge
  have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos univ w a hw hs ha).mp
    (le_antisymm hl (hu.trans heq))
  have h1 : x * y = x * z := hall 0 (mem_univ _) 1 (mem_univ _)
  have h2 : x * y = y * z := hall 0 (mem_univ _) 2 (mem_univ _)
  rw [hav] at hl hu
  constructor
  · linarith
  constructor <;> linarith

/-- Under the cache constraint (1.5.5), one tile update performs at most
twice the cube of the side length of a square occupying one third of the cache. -/
theorem cacheTile_work_le (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x * y + x * z + y * z ≤ M) : 2 * x * y * z ≤ 2 * √(M / 3) ^ 3 := by
  have hm : 0 < M := lt_of_lt_of_le (by positivity) h
  have hb := (tile_area_bound hx hy hz h).1
  have ht : x * y * z ≤ √(M / 3) ^ 3 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity)
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
    exact hb
  linarith

/-- Equality forces three square blocks of equal size and no unused capacity. -/
theorem cacheTile_work_eq_iff (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x * y + x * z + y * z ≤ M) :
    2 * x * y * z = 2 * √(M / 3) ^ 3 ↔ x = √(M / 3) ∧ y = √(M / 3) ∧ z = √(M / 3) := by
  constructor
  · intro he
    have hm : 0 < M := lt_of_lt_of_le (by positivity) h
    have ht : x * y * z = √(M / 3) ^ 3 := by linarith
    obtain ⟨h1, h2, h3⟩ := (tile_area_bound hx hy hz h).2 (by
      rw [ht, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)])
    have hyz := mul_left_cancel₀ hx.ne' (h1.trans h2.symm)
    have hxy := mul_right_cancel₀ hz.ne' (h2.trans h3.symm)
    rw [← hxy] at h1
    rw [← hyz, ← hxy, ← h1, Real.sqrt_mul_self hx.le]
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ring

/-- Corrected (1.5.6). The unique continuous maximizer for positive block counts
has the same number of subdivisions along each axis. -/
theorem cacheBlock_work_eq_iff {n q r p : ℝ} (hn : 0 < n) (hq : 0 < q) (hr : 0 < r)
    (hp : 0 < p) (h : n / q * (n / r) + n / q * (n / p) + n / r * (n / p) ≤ M) :
    2 * n ^ 3 / (q * r * p) = 2 * √(M / 3) ^ 3 ↔
      q = n / √(M / 3) ∧ r = n / √(M / 3) ∧ p = n / √(M / 3) := by
  have hm : 0 < M := lt_of_lt_of_le (by positivity) h
  have hi {a : ℝ} (ha : 0 < a) : n / a = √(M / 3) ↔ a = n / √(M / 3) := by
    rw [div_eq_iff ha.ne', eq_div_iff (by positivity), mul_comm a, eq_comm]
  rw [show 2 * n ^ 3 / (q * r * p) = 2 * (n / q) * (n / r) * (n / p) by field_simp,
    cacheTile_work_eq_iff (by positivity) (by positivity) (by positivity) h,
    hi hq, hi hr, hi hp]

/-- The proposed continuous block count is positive, fills the cache and
attains the bound. -/
theorem cacheBlock_attains {n : ℝ} (hn : 0 < n) (hm : 0 < M) :
    let q := n / √(M / 3)
    0 < q ∧ n / q * (n / q) + n / q * (n / q) + n / q * (n / q) = M ∧
      2 * n ^ 3 / (q * q * q) = 2 * √(M / 3) ^ 3 := by
  intro q
  have hq : 0 < q := by unfold q; positivity
  have he : n / q * (n / q) + n / q * (n / q) + n / q * (n / q) = M := by
    rw [show n / q = √(M / 3) by unfold q; field_simp, Real.mul_self_sqrt (by positivity)]
    ring
  exact ⟨hq, he, (cacheBlock_work_eq_iff hn hq hq hq he.le).mpr ⟨rfl, rfl, rfl⟩⟩

/-- At the value printed in (1.5.6), the three square blocks require nine
times the available capacity. This checks the correction against (1.5.5). -/
theorem printed_block_capacity {n : ℝ} (hn : 0 < n) (hm : 0 < M) :
    let q := √(n ^ 2 / (3 * M))
    3 * (n / q) ^ 2 = 9 * M := by
  dsimp only
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- The continuous relaxation bounds the actual scalar work of an integer
tile update when its three matrices fit in M scalar slots. -/
theorem ijkUpdate_work_le {F : Type} (o : {ι : Type} → Query.FlopQuery F ι → ι)
    {m n r M : ℕ}
    (A : Matrix (Fin m) (Fin r) F) (B : Matrix (Fin r) (Fin n) F)
    (C : Matrix (Fin m) (Fin n) F) (h : m * n + m * r + n * r ≤ M) :
    let s := ijkUpdate A B C m le_rfl
    ((s.cost o (Query.FlopQuery.weight 1 1 1) : ℕ) : ℝ) ≤ 2 * √((M : ℝ) / 3) ^ 3 := by
  dsimp only
  rw [ijkUpdate_cost]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp only [hm, zero_mul, Nat.cast_zero]; positivity
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp only [hn, zero_mul, mul_zero, Nat.cast_zero]; positivity
  rcases Nat.eq_zero_or_pos r with hr | hr
  · simp only [hr, mul_zero, zero_mul, Nat.cast_zero]; positivity
  have hc : (m : ℝ) * n + m * r + n * r ≤ (M : ℝ) := by exact_mod_cast h
  push_cast
  convert cacheTile_work_le (by positivity) (by positivity) (by positivity) hc using 1
  ring

end Cslib.LinearAlgebra
