/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Deriv

/-!
# Differentiation along the diagonal under separate concavity

If each coordinate slice is concave, secants to two fixed nearby points
bound the moving secant. Thus coordinate derivatives suffice to differentiate
along the diagonal without assuming joint continuity of the gradient.
-/

public section
open Filter Set
open scoped Topology

namespace Cslib.ForMathlib

private theorem diagonal_step {f : ℝ → ℝ → ℝ} {s : Set ℝ} {t a b : ℝ}
    (hs : s ∈ 𝓝 t) (hc : ∀ x, ConcaveOn ℝ s (f x))
    (h : ∀ y, ContinuousAt (fun x => f x y) t)
    (ha : HasDerivAt (fun x => f x t) a t) (hb : HasDerivAt (f t) b t) :
    HasDerivAt (fun x => f x x) (a + b) t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hd (y : ℝ) : Tendsto (fun x => slope (f x) t y) (𝓝[≠] t) (𝓝 (slope (f t) t y)) := by
    simp only [slope_def_field]
    exact (((h y).tendsto.sub (h t).tendsto).div_const _).mono_left nhdsWithin_le_nhds
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hb
  have hm : Tendsto (fun x => slope (f x) t x) (𝓝[≠] t) (𝓝 b) := by
    apply tendsto_order.mpr
    constructor
    · intro l hlt
      obtain ⟨y, hy, hys, hly⟩ : ∃ y, y ∈ Ioi t ∧ y ∈ s ∧ l < slope (f t) t y := by
        have he : ∀ᶠ y in 𝓝[>] t, t < y ∧ y ∈ s ∧ l < slope (f t) t y := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hs,
            hr.eventually (lt_mem_nhds hlt)] with y hy hys hly using ⟨hy, hys, hly⟩
        exact he.exists
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hs,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy), (hd y).eventually (lt_mem_nhds hly)]
        with x hx hxs hxy hxl
      exact hxl.trans_le ((hc x).slope_anti ht ⟨hxs, hx⟩ ⟨hys, ne_of_gt hy⟩ (le_of_lt hxy))
    · intro u hut
      obtain ⟨y, hy, hys, hyu⟩ : ∃ y, y ∈ Iio t ∧ y ∈ s ∧ slope (f t) t y < u := by
        have he : ∀ᶠ y in 𝓝[<] t, y < t ∧ y ∈ s ∧ slope (f t) t y < u := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hs,
            hl.eventually (gt_mem_nhds hut)] with y hy hys hyu using ⟨hy, hys, hyu⟩
        exact he.exists
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hs,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hy), (hd y).eventually (gt_mem_nhds hyu)]
        with x hx hxs hyx hxu
      exact lt_of_le_of_lt ((hc x).slope_anti ht ⟨hys, ne_of_lt hy⟩ ⟨hxs, hx⟩
        (le_of_lt hyx)) hxu
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (ha.tendsto_slope.add hm).congr' (Eventually.of_forall fun x => ?_)
  simp only [slope_def_field, ← add_div]
  ring

/-- For a separately concave function on a finite product, differentiability of
each coordinate slice at `t` gives the diagonal derivative as a sum of partials. -/
theorem hasDerivAt_diagonal_of_concaveOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t)
    (hc : ∀ x i, ConcaveOn ℝ s (fun y => F (Function.update x i y)))
    (hd : ∀ x i, DifferentiableAt ℝ (fun y => F (Function.update x i y)) t) :
    HasDerivAt (fun y => F (fun _ => y))
      (∑ i, deriv (fun y => F (Function.update (fun _ => t) i y)) t) t := by
  let V := fun (u : Finset ι) (x : ι → ℝ) (r : ℝ) i => if i ∈ u then r else x i
  have h (u : Finset ι) (x : ι → ℝ) : HasDerivAt (fun r => F (V u x r))
      (∑ i ∈ u, deriv (fun y => F (Function.update (V u x t) i y)) t) t := by
    induction u using Finset.induction_on generalizing x with
    | empty => simpa [V] using hasDerivAt_const t (F x)
    | @insert i u hi ih =>
      let G := fun r y => F (Function.update (V u x r) i y)
      have he (r y : ℝ) : Function.update (V u x r) i y = V u (Function.update x i y) r := by
        funext j
        by_cases hji : j = i <;> simp [V, hji, hi]
      have he' (r : ℝ) : V (insert i u) x r = Function.update (V u x r) i r := by
        funext j
        by_cases hji : j = i <;> simp [V, hji]
      have H (y : ℝ) := ih (Function.update x i y)
      simp_rw [← he] at H
      simp_rw [he', Finset.sum_insert hi, Function.update_idem]
      rw [add_comm]
      exact diagonal_step (f := G) hs (fun r => hc (V u x r) i)
        (fun y => (H y).continuousAt) (H t) (hd (V u x t) i).hasDerivAt
  simpa [V] using h Finset.univ (fun _ => t)

end Cslib.ForMathlib
