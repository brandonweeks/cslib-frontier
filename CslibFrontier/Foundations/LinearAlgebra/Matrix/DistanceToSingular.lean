/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/Normed/Operator/NormedSpace.lean)

import CslibFrontier.Foundations.Analysis.InversePerturbation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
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

private theorem extremal_pair (B : E ≃L[ℝ] E) :
    ∃ (y : E) (g : E →L[ℝ] ℝ), ‖y‖ = 1 ∧ ‖g‖ = 1 ∧
      g (B y) = ‖B.toContinuousLinearMap‖ ∧ ‖B y‖ = ‖B.toContinuousLinearMap‖ := by
  have hb := B.norm_pos
  let C := B.toContinuousLinearMap
  obtain ⟨y, hy, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) C.continuous.norm.continuousOn
  have hy' := mem_sphere_zero_iff_norm.mp hy
  have he : ‖C y‖ = ‖C‖ := by
    refine le_antisymm (by simpa [hy'] using C.le_opNorm y) ?_
    exact opNorm_le_of_unit_norm (norm_nonneg _) fun z hz =>
      hmax (mem_sphere_zero_iff_norm.mpr hz)
  have hn := he.trans_ne hb.ne'
  obtain ⟨g, hg, hgy⟩ := exists_dual_vector ℝ (C y) hn
  exact ⟨y, g, hy', hg, hgy.trans he, he⟩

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
  · obtain ⟨y, g, hy', hg, hgy, he⟩ := extremal_pair A.symm
    have hn := he.trans_ne hb.ne'
    let D := g.smulRight (-(‖B‖⁻¹ • y))
    refine ⟨D, ⟨B y, norm_ne_zero_iff.mp hn, ?_⟩, ?_⟩
    · change A (A.symm y) + g (B y) • (-(‖B‖⁻¹ • y)) = 0
      change g (B y) = ‖B‖ at hgy
      rw [A.apply_symm_apply, hgy]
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

omit [Nontrivial E] [FiniteDimensional ℝ E] in
private theorem inv_eq (A : E ≃L[ℝ] E) :
    Ring.inverse A.toContinuousLinearMap = A.symm.toContinuousLinearMap :=
  Ring.inverse_unit A.toUnit

private theorem inverse_control (A : E ≃L[ℝ] E) {t : ℝ}
    (ht : t * ‖A.symm.toContinuousLinearMap‖ < 1)
    {D : E →L[ℝ] E} (hd : ‖D‖ ≤ t) :
    IsUnit (A.toContinuousLinearMap + D) ∧
      ‖Ring.inverse (A.toContinuousLinearMap + D) - A.symm.toContinuousLinearMap‖ ≤
        t * ‖A.symm.toContinuousLinearMap‖ ^ 2 / (1 - t * ‖A.symm.toContinuousLinearMap‖) := by
  have h := (norm_mul_le A.symm.toContinuousLinearMap D).trans
    ((mul_le_mul_of_nonneg_left hd A.symm.norm_pos.le).trans_eq (mul_comm _ _))
  have ha : IsUnit A.toContinuousLinearMap := A.toUnit.isUnit
  have hi := inverse_add_perturbation (E := D) ha (by rw [inv_eq]; exact h.trans_lt ht)
  rw [inv_eq] at hi
  have hn := (norm_nonneg _).trans hd
  exact ⟨hi.1, hi.2.trans (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_right hd (sq_nonneg _)) (sub_pos.mpr ht)
    (sub_le_sub_left h _))⟩

/-- Sharp finite version of (2.6.7) for the induced norm.
The maximum is attained by a rank-one direction below the singularity threshold. -/
theorem isGreatest_inverse_change (A : E ≃L[ℝ] E) {t : ℝ} (ht : 0 ≤ t)
    (hs : t * ‖A.symm.toContinuousLinearMap‖ < 1) :
    IsGreatest {r : ℝ | ∃ D : E →L[ℝ] E, ‖D‖ ≤ t ∧
      ‖Ring.inverse (A.toContinuousLinearMap + D) - A.symm.toContinuousLinearMap‖ = r}
      (t * ‖A.symm.toContinuousLinearMap‖ ^ 2 / (1 - t * ‖A.symm.toContinuousLinearMap‖)) := by
  constructor
  · obtain ⟨y, g, hy, hg, hgy, he⟩ := extremal_pair A.symm
    let D := g.smulRight (-(t • y))
    let P := A.toContinuousLinearMap + D
    let B := A.symm.toContinuousLinearMap
    let R := Ring.inverse P - B
    have hd : ‖D‖ ≤ t := by simp [D, norm_smulRight_apply, norm_smul, hg, hy, abs_of_nonneg ht]
    obtain ⟨hu, hupp⟩ := inverse_control A hs hd
    refine ⟨D, hd, le_antisymm hupp ?_⟩
    have hm : P (A.symm y) = (1 - t * ‖B‖) • y := by
      change A (A.symm y) + g (A.symm y) • (-(t • y)) = _
      rw [A.apply_symm_apply, hgy, smul_neg, smul_smul, sub_smul, one_smul, mul_comm t]
      exact (sub_eq_add_neg _ _).symm
    have hR : R (P (A.symm y)) = (t * ‖B‖) • (A.symm y) := by
      change (Ring.inverse P * P) (A.symm y) - B (P (A.symm y)) = _
      rw [Ring.inverse_mul_cancel _ hu, hm, map_smul, sub_smul, one_smul]
      change A.symm y - (A.symm y - _) = _
      abel
    have h := R.le_opNorm (P (A.symm y))
    rw [hR, hm, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ht (norm_nonneg _)), abs_of_pos (sub_pos.mpr hs),
      hy, mul_one, he] at h
    rw [div_le_iff₀ (sub_pos.mpr hs), sq, ← mul_assoc]
    exact h
  · rintro _ ⟨D, hd, rfl⟩
    exact (inverse_control A hs hd).2

open Filter Topology

/-- Equation (2.6.7) for induced real operator norms, taking the limit from above. -/
theorem tendsto_relative_inverse_change (A : E ≃L[ℝ] E) :
    Tendsto (fun ε : ℝ =>
      sSup {r : ℝ | ∃ D : E →L[ℝ] E, ‖D‖ ≤ ε * ‖A.toContinuousLinearMap‖ ∧
        ‖Ring.inverse (A.toContinuousLinearMap + D) - A.symm.toContinuousLinearMap‖ = r} /
        ε / ‖A.symm.toContinuousLinearMap‖) (𝓝[>] 0)
      (𝓝 (‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖)) := by
  let a := ‖A.toContinuousLinearMap‖
  let b := ‖A.symm.toContinuousLinearMap‖
  have hb : 0 < b := A.symm.norm_pos
  have h : Tendsto (fun t : ℝ => t * a * b) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.mul_const a).mul_const b
  have ht : Tendsto (fun t : ℝ => a * b / (1 - t * a * b)) (𝓝[>] 0) (𝓝 (a * b)) := by
    simpa using! (tendsto_const_nhds (x := a * b)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h) (by norm_num)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h.eventually (gt_mem_nhds zero_lt_one)] with t hp hs
  have hp' : 0 < t := hp
  have hs' : t * a * b < 1 := hs
  rw [(isGreatest_inverse_change A (mul_nonneg hp'.le A.norm_pos.le) hs').csSup_eq]
  change a * b / (1 - t * a * b) = t * a * b ^ 2 / (1 - t * a * b) / t / b
  field_simp

end Cslib.ForMathlib.ContinuousLinearEquiv
