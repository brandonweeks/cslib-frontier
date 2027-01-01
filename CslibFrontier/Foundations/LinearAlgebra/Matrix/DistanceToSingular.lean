/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/Normed/Operator/NormedSpace.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Relative distance to singularity
-/

public section
open ContinuousLinearMap Metric

namespace Cslib.ForMathlib.ContinuousLinearEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E]

/-- Equation (2.6.6) of [GolubVanLoan2013], §2.6.2, p. 88.
The minimum relative perturbation giving a nontrivial kernel is the reciprocal
condition number. Any finite-dimensional real norm is allowed, in particular
the induced operator norm on finite-dimensional ℓᵖ. -/
theorem isLeast_relative_singular_perturbation (A : E ≃L[ℝ] E) :
    IsLeast {r : ℝ | ∃ D : E →L[ℝ] E, (∃ x ≠ 0, A x + D x = 0) ∧
      ‖D‖ / ‖(A : E →L[ℝ] E)‖ = r}
      (‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖)⁻¹ := by
  let B : E →L[ℝ] E := A.symm
  have ha := A.norm_pos
  have hb : 0 < ‖B‖ := A.symm.norm_pos
  constructor
  · obtain ⟨y, hy, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) B.continuous.norm.continuousOn
    have hy' := mem_sphere_zero_iff_norm.mp hy
    have he : ‖B y‖ = ‖B‖ := by
      refine le_antisymm (by simpa [hy'] using B.le_opNorm y) ?_
      exact opNorm_le_of_unit_norm (norm_nonneg _) fun z hz =>
        hmax (mem_sphere_zero_iff_norm.mpr hz)
    have hn := he.trans_ne hb.ne'
    obtain ⟨g, hg, hgy⟩ := exists_dual_vector ℝ (B y) hn
    let D := g.smulRight (-(‖B‖⁻¹ • y))
    refine ⟨D, ⟨B y, norm_ne_zero_iff.mp hn, ?_⟩, ?_⟩
    · change A (A.symm y) + g (B y) • (-(‖B‖⁻¹ • y)) = 0
      rw [A.apply_symm_apply, hgy, he]
      simp [smul_smul, hb.ne']
    · change ‖D‖ / _ = (_ * ‖B‖)⁻¹
      rw [show ‖D‖ = ‖B‖⁻¹ by
        simp [D, norm_smulRight_apply, hg, norm_smul, hy'], div_eq_mul_inv, mul_inv_rev]
  · rintro _ ⟨D, ⟨x, hx, h⟩, rfl⟩
    have hx' := norm_pos_iff.mpr hx
    have h1 : ‖x‖ ≤ ‖B‖ * ‖A x‖ := by
      simpa [B] using B.le_opNorm (A x)
    rw [eq_neg_of_add_eq_zero_left h, norm_neg] at h1
    have h2 : 1 ≤ ‖B‖ * ‖D‖ := by
      apply (mul_le_mul_iff_left₀ hx').mp
      rw [one_mul, mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left (D.le_opNorm x) hb.le)
    change (_ * ‖B‖)⁻¹ ≤ _
    rw [mul_inv_rev, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hb).mpr (by rwa [mul_comm]))
      (inv_nonneg.mpr ha.le)

-- All exponents from one through infinity admit a minimizing perturbation.
private example {ι : Type*} [Fintype ι] [Nonempty ι] (p : ENNReal) [Fact (1 ≤ p)]
    (A : (PiLp p fun _ : ι => ℝ) ≃L[ℝ] (PiLp p fun _ : ι => ℝ)) :
    ∃ D : (PiLp p fun _ : ι => ℝ) →L[ℝ] (PiLp p fun _ : ι => ℝ),
      (∃ x ≠ 0, A x + D x = 0) ∧
      ‖D‖ / ‖A.toContinuousLinearMap‖ =
        (‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖)⁻¹ :=
  (isLeast_relative_singular_perturbation A).1

end Cslib.ForMathlib.ContinuousLinearEquiv
