/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/Calculus/FDeriv/Mul.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed

/-!
# Derivative of a perturbed linear solve

[GolubVanLoan2013], §2.6.2, p. 87, and P2.6.5, p. 92. Differentiate
the inverse-based solution along an affine line through an invertible matrix.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The first-order term of (2.6.2) for simultaneous perturbations of A and b. -/
theorem hasDerivAt_inv_mulVec_affine (ha : A.det ≠ 0) (F : Matrix ι ι ℝ) (b f : ι → ℝ) :
    HasDerivAt (fun t : ℝ => (A + t • F)⁻¹ *ᵥ (b + t • f))
      (A⁻¹ *ᵥ (f - F *ᵥ (A⁻¹ *ᵥ b))) 0 := by
  have hu := A.isUnit_iff_isUnit_det.mpr ha.isUnit
  have hF : HasDerivAt (fun t : ℝ => A + t • F) F 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const F).const_add A
  have hf : HasDerivAt (fun t : ℝ => b + t • f) f 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const f).const_add b
  have hi : HasDerivAt (fun t : ℝ => (A + t • F)⁻¹) (-(A⁻¹ * F * A⁻¹)) 0 := by
    have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivAt_of_eq 0 hF
      (by simp)
    simpa only [Function.comp_def, ← nonsing_inv_eq_ringInverse, coe_units_inv,
      IsUnit.unit_spec] using! h
  let L : Matrix ι ι ℝ →L[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toLin' : Matrix ι ι ℝ ≃ₗ[ℝ] _).toLinearMap)
  have h := (L.hasFDerivAt.comp_hasDerivAt 0 hi).clm_apply hf
  change HasDerivAt (fun t : ℝ => (A + t • F)⁻¹ *ᵥ (b + t • f))
    ((-(A⁻¹ * F * A⁻¹)) *ᵥ (b + (0 : ℝ) • f) +
    (A + (0 : ℝ) • F)⁻¹ *ᵥ f) 0 at h
  simpa only [zero_smul, add_zero, neg_mulVec, ← mulVec_mulVec, mulVec_add,
    mulVec_neg, sub_eq_neg_add]
    using! h

/-- P2.6.5. Varying entry (i,j) changes component k at rate −xⱼ(A⁻¹)ₖᵢ. -/
theorem hasDerivAt_inv_mulVec_single (ha : A.det ≠ 0) (b : ι → ℝ) (i j k : ι) :
    HasDerivAt (fun t : ℝ => ((A + single i j t)⁻¹ *ᵥ b) k)
      (-(A⁻¹ *ᵥ b) j * A⁻¹ k i) 0 := by
  have h := hasDerivAt_pi.mp (hasDerivAt_inv_mulVec_affine ha (single i j 1) b 0) k
  have he (x : ι → ℝ) : single i j (1 : ℝ) *ᵥ x = Pi.single i (x j) := by
    rw [single_mulVec, one_mul]; rfl
  simpa only [smul_single, smul_eq_mul, mul_one, smul_zero, add_zero, he, zero_sub,
    mulVec_neg, mulVec_single, Pi.neg_apply, Pi.smul_apply, op_smul_eq_mul,
    col_apply, neg_mul, mul_neg, mul_comm] using h

-- The upper-right perturbation changes the first coordinate even at the identity.
private example :
    HasDerivAt (fun t : ℝ => (((1 : Matrix (Fin 2) (Fin 2) ℝ) + single 0 1 t)⁻¹ *ᵥ
      ![0, 1]) 0) (-1) 0 := by
  simpa using hasDerivAt_inv_mulVec_single (A := (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (by simp) ![0, 1] 0 1 0

end Cslib.ForMathlib.Matrix
