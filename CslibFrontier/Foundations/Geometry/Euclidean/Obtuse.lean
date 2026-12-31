/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Families with pairwise nonpositive inner products

For the geometric lemma [GuruswamiRudraSudan2025, Lemma 4.4.3, part 1], choose a
subset whose sum has maximum norm. Removing or adding one vector shows that the
sum strictly separates the two parts. Each part is linearly independent.
-/

public section

namespace Cslib.ForMathlib.InnerProductGeometry

open Finset Module
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v : ι → E} {s : Finset ι}

/-- Pairwise nonpositively correlated vectors lying in an open half-space
through the origin are linearly independent. -/
theorem linearIndepOn_of_inner_nonpos {u : E} (hu : ∀ i ∈ s, 0 < ⟪u, v i⟫)
    (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫ ≤ 0) :
    LinearIndepOn ℝ v (s : Set ι) := by
  classical
  have nonpos (g : ι → ℝ) (hg : ∑ i ∈ s, g i • v i = 0) (k : ι) (hk : k ∈ s) :
      g k ≤ 0 := by
    by_contra! hpos
    let a := s.filter fun i => 0 < g i
    let b := s.filter fun i => ¬0 < g i
    let w := ∑ i ∈ a, g i • v i
    have hw : 0 < ⟪u, w⟫ := by
      unfold w
      rw [inner_sum]
      simp only [real_inner_smul_right]
      exact sum_pos' (fun i hi => mul_nonneg (mem_filter.mp hi).2.le
        (hu i (mem_filter.mp hi).1).le) ⟨k, mem_filter.mpr ⟨hk, hpos⟩, mul_pos hpos (hu k hk)⟩
    have he : ∑ j ∈ b, g j • v j = -w :=
      eq_neg_of_add_eq_zero_right ((sum_filter_add_sum_filter_not s (fun i => 0 < g i)
        (fun i => g i • v i)).trans hg)
    have hn : 0 ≤ ⟪w, ∑ j ∈ b, g j • v j⟫ := by
      unfold w
      rw [sum_inner]
      refine sum_nonneg fun i hi => ?_
      rw [inner_sum]
      refine sum_nonneg fun j hj => ?_
      obtain ⟨hi, hi'⟩ := mem_filter.mp hi
      obtain ⟨hj, hj'⟩ := mem_filter.mp hj
      rw [real_inner_smul_left, real_inner_smul_right]
      exact mul_nonneg hi'.le (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hj')
        (hv i hi j hj (fun e => hj' (e ▸ hi'))))
    rw [he, inner_neg_right, neg_nonneg, real_inner_self_nonpos] at hn
    simp [hn] at hw
  refine linearIndepOn_finset_iff.mpr fun g hg i hi => le_antisymm (nonpos g hg i hi) ?_
  have h := nonpos (fun j => -g j) (by simp [sum_neg_distrib, hg]) i hi
  exact neg_nonpos.mp h

/-- At most twice the dimension many nonzero vectors can have all pairwise inner
products nonpositive [GuruswamiRudraSudan2025, Lemma 4.4.3]. -/
theorem card_le_two_mul_finrank_of_inner_nonpos [Module.Finite ℝ E]
    (hne : ∀ i ∈ s, v i ≠ 0) (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫ ≤ 0) :
    s.card ≤ 2 * finrank ℝ E := by
  classical
  obtain ⟨a, ha, hmax⟩ := exists_max_image s.powerset (fun t => ‖∑ i ∈ t, v i‖ ^ 2)
    ⟨∅, by simp⟩
  have hsub := mem_powerset.mp ha
  let u := ∑ i ∈ a, v i
  have bound (t : Finset ι) (ht : t ⊆ s) (w : E) (hw : ∀ i ∈ t, 0 < ⟪w, v i⟫) :
      t.card ≤ finrank ℝ E := by
    have hl := linearIndepOn_of_inner_nonpos hw fun i hi j hj => hv i (ht hi) j (ht hj)
    rw [← Fintype.card_coe]
    exact hl.fintype_card_le_finrank
  have ha' : a.card ≤ finrank ℝ E := by
    refine bound a hsub u fun i hi => ?_
    have h := hmax (a.erase i) (mem_powerset.mpr ((erase_subset i a).trans hsub))
    rw [sum_erase_eq_sub hi, norm_sub_sq_real] at h
    unfold u
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (hne i (hsub hi)))]
  have hb : (s \ a).card ≤ finrank ℝ E := by
    refine bound _ sdiff_subset (-u) fun i hi => ?_
    obtain ⟨his, hia⟩ := mem_sdiff.mp hi
    have h := hmax (insert i a) (mem_powerset.mpr (insert_subset his hsub))
    rw [sum_insert hia, add_comm, norm_add_sq_real] at h
    rw [inner_neg_left]
    unfold u
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (hne i his))]
  have := card_sdiff_add_card_eq_card hsub
  omega

end Cslib.ForMathlib.InnerProductGeometry
