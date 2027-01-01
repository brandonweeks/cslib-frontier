/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.GaussianPath
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Path derivative of the squared Gaussian estimation error

Center the posterior derivative at the current posterior mean and
control the resulting products by fourth powers of residuals.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma error_bound (x y m u : E) :
    ‖⟪x - m, u - m⟫ * ⟪y - u, x - u⟫‖ ≤
      8 * (‖y - x‖ ^ 4 + ‖y - u‖ ^ 4 + ‖y - m‖ ^ 4) := by
  let r := max ‖y - x‖ (max ‖y - u‖ ‖y - m‖)
  have hx : ‖y - x‖ ≤ r := le_max_left _ _
  have hu : ‖y - u‖ ≤ r := le_max_of_le_right (le_max_left _ _)
  have hm : ‖y - m‖ ≤ r := le_max_of_le_right (le_max_right _ _)
  have hr := (norm_nonneg _).trans hx
  have h (a b : E) (ha : ‖y - a‖ ≤ r) (hb : ‖y - b‖ ≤ r) : ‖a - b‖ ≤ 2 * r := by
    rw [norm_sub_rev] at ha
    linarith [norm_sub_le_norm_sub_add_norm_sub a y b]
  rw [norm_mul]
  calc
    _ ≤ (2 * r * (2 * r)) * (r * (2 * r)) := by
      refine mul_le_mul ((norm_inner_le_norm _ _).trans ?_)
        ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) (by positivity)
      · exact mul_le_mul (h x m hx hm) (h u m hu hm) (norm_nonneg _) (by positivity)
      exact mul_le_mul hu (h x u hx hu) (norm_nonneg _) hr
    _ = 8 * r ^ 4 := by ring
    _ ≤ _ := by
      unfold r
      rcases max_choice ‖y - x‖ (max ‖y - u‖ ‖y - m‖) with e | e <;> rw [e]
      · linarith [show 0 ≤ ‖y - u‖ ^ 4 by positivity, show 0 ≤ ‖y - m‖ ^ 4 by positivity]
      rcases max_choice ‖y - u‖ ‖y - m‖ with e | e <;> rw [e] <;>
        nlinarith [show 0 ≤ ‖y - x‖ ^ 4 by positivity, show 0 ≤ ‖y - u‖ ^ 4 by positivity,
          show 0 ≤ ‖y - m‖ ^ 4 by positivity]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {s : ℝ}

omit [BorelSpace E] in
private lemma residual_mean_le (hi : MemLp id 4 μ) (y : E) :
    ‖y - ∫ x, x ∂μ‖ ^ 4 ≤ ∫ x, ‖y - x‖ ^ 4 ∂μ := by
  have h : MemLp (fun x => y - x) (↑(4 : ℕ)) μ := by
    norm_num
    exact (memLp_const _).sub hi
  have he : (∫ x, y - x ∂μ) = y - ∫ x, x ∂μ := by
    erw [integral_sub (integrable_const y) (hi.integrable (by norm_num)),
      integral_const, probReal_univ, one_smul]
    rfl
  rw [← he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 4).trans ?_
  exact (convexOn_pow 4).map_integral_le (by fun_prop) isClosed_Ici
    (Filter.Eventually.of_forall fun x => norm_nonneg _) (h.integrable (by norm_num)).norm
    h.integrable_norm_pow'

private lemma integrable_score (hi : MemLp id 4 μ) (x y m : E) :
    Integrable (fun u => ⟪y - u, x - u⟫ • (u - m)) μ := by
  have hx : MemLp (fun u => x - u) 4 μ := (memLp_const x).sub hi
  have hy : MemLp (fun u => y - u) 4 μ := (memLp_const y).sub hi
  have hm : MemLp (fun u => u - m) 2 μ :=
    (hi.sub (memLp_const m)).mono_exponent (by norm_num)
  have h : MemLp (fun u => ⟪y - u, x - u⟫) 2 μ := by
    have : ENNReal.HolderTriple 4 4 2 := by
      apply ENNReal.HolderTriple.of_toReal
      constructor <;> norm_num
    refine (hy.norm.mul hx.norm).of_le (by fun_prop) ?_
    filter_upwards with u
    simpa only [Pi.mul_apply, norm_mul, norm_norm] using
      norm_inner_le_norm (𝕜 := ℝ) (y - u) (x - u)
  exact memLp_one_iff_integrable.mp (h.smul hm)

/-- Squared error about the posterior mean, differentiated while keeping
the input and the independent noise fixed. -/
theorem hasDerivAt_gaussianPosterior_error (hi : Integrable id μ) (hs : 0 < s) (x v : E) :
    let y := x + s • v
    let R := gaussianPosterior μ s y
    let m := ∫ u, u ∂R
    HasDerivAt (fun t : ℝ => ‖x - ∫ u, u ∂gaussianPosterior μ t (x + t • v)‖ ^ 2)
      (-(4 * Real.pi / s ^ 3) *
        ∫ u, ⟪x - m, u - m⟫ * ⟪y - u, x - u⟫ ∂R) s := by
  intro y R m
  have he (t : ℝ) (ht : 0 < t) :
      (∫ u, u - m ∂gaussianPosterior μ t (x + t • v)) =
        (∫ u, u ∂gaussianPosterior μ t (x + t • v)) - m := by
    have h := (memLp_four_gaussianPosterior μ ht (x + t • v)).integrable (by norm_num)
    erw [integral_sub h (integrable_const m), integral_const, probReal_univ, one_smul]
    rfl
  have hd := hasDerivAt_gaussianPosterior_path
    (show Integrable (fun u => u - m) μ from hi.sub (integrable_const m)) hs x v
  dsimp only at hd
  rw [he s hs, show (∫ u, u ∂gaussianPosterior μ s (x + s • v)) = m from rfl,
    sub_self, smul_zero, sub_zero] at hd
  have ha := (hd.const_sub (x - m)).norm_sq
  rw [he s hs, show (∫ u, u ∂gaussianPosterior μ s (x + s • v)) = m from rfl,
    sub_self, sub_zero, inner_neg_right, real_inner_smul_right,
    ← integral_inner (𝕜 := ℝ) (integrable_score (memLp_four_gaussianPosterior μ hs y) x y m)] at ha
  simp only [real_inner_smul_right, mul_comm (⟪y - _, x - _⟫)] at ha
  convert ha.congr_of_eventuallyEq (f₁ := fun t : ℝ =>
    ‖x - ∫ u, u ∂gaussianPosterior μ t (x + t • v)‖ ^ 2) ?_ using 1
  · ring
  filter_upwards [lt_mem_nhds hs] with t ht
  simp only [he t ht, sub_sub_sub_cancel_right]

omit [BorelSpace E] in
/-- A fourth moment estimate for the posterior term in the error derivative. -/
theorem norm_integral_error_inner_le (hi : MemLp id 4 μ) (x y : E) :
    let m := ∫ u, u ∂μ
    ‖∫ u, ⟪x - m, u - m⟫ * ⟪y - u, x - u⟫ ∂μ‖ ≤
      8 * (‖y - x‖ ^ 4 + 2 * ∫ u, ‖y - u‖ ^ 4 ∂μ) := by
  intro m
  have h : Integrable (fun u => ‖y - u‖ ^ 4) μ := by
    apply MemLp.integrable_norm_pow'
    norm_num
    exact (memLp_const _).sub hi
  have hb := ((integrable_const (‖y - x‖ ^ 4)).add h).add (integrable_const (‖y - m‖ ^ 4))
  refine (norm_integral_le_of_norm_le (hb.const_mul 8)
    (Filter.Eventually.of_forall fun u => error_bound x y m u)).trans ?_
  erw [integral_const_mul, integral_add ((integrable_const _).add h) (integrable_const _),
    integral_add (integrable_const _) h, integral_const, integral_const, probReal_univ, one_smul,
    one_smul]
  linarith [residual_mean_le hi y]

end Cslib.Probability
