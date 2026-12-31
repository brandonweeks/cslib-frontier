/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Fisher information matrices

The score is the derivative of the log density with respect to the parameter.
For the categorical model, one coordinate is fixed by normalization. Its
contribution to the information matrix is a rank-one update.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, (2.32), p. 38,
  and Example 2.6, (2.37)–(2.39), p. 40.
-/

public section

namespace Cslib.Probability

open MeasureTheory Matrix Real

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- Coordinate of the score for a differentiable log density at the parameter θ.
As with `fderiv`, the derivative defaults to zero at nondifferentiable points. -/
noncomputable def score (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ) (x : Ω) (i : ι) : ℝ :=
  fderiv ℝ (fun t => log (p t x)) θ (Pi.single i 1)

/-- Matrix of second moments of the score, for a family of densities relative
to μ with integrable score products. The integral defaults to zero for a
nonintegrable entry. -/
noncomputable def fisherMatrix (μ : Measure Ω) (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ) :
    Matrix ι ι ℝ :=
  of fun i j => ∫ x, p θ x * score p θ x i * score p θ x j ∂μ

/-- Categorical probabilities in free coordinates. The remaining mass belongs
to `none`. On the open simplex all entries are positive. -/
def categoricalMass (θ : ι → ℝ) : Option ι → ℝ
  | none => 1 - ∑ i, θ i
  | some i => θ i

variable {θ : ι → ℝ}

private theorem score_none (h : ∑ i, θ i < 1) (i : ι) :
    score categoricalMass θ none i = -(1 - ∑ j, θ j)⁻¹ := by
  have hd : HasFDerivAt (fun t : ι → ℝ => ∑ j, t j)
      (∑ j, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) θ := by
    convert (HasFDerivAt.sum (u := Finset.univ) fun j _ =>
      hasFDerivAt_apply (𝕜 := ℝ) j θ) using 1
    ext t
    simp only [Finset.sum_apply]
  have hl := ((hd.const_sub 1).log (sub_pos.mpr h).ne').fderiv
  simp [score, categoricalMass, hl, Pi.single_apply]

private theorem score_some (hp : ∀ i, 0 < θ i) (i j : ι) :
    score categoricalMass θ (some j) i = (θ j)⁻¹ * (Pi.single i 1 : ι → ℝ) j := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) j θ).log (hp j).ne').fderiv
  simp [score, categoricalMass, hd]

/-- The categorical Fisher matrix in simplex coordinates (2.37). -/
theorem fisherMatrix_categoricalMass [MeasurableSpace (Option ι)]
    [MeasurableSingletonClass (Option ι)]
    (hp : ∀ i, 0 < θ i) (h : ∑ i, θ i < 1) :
    fisherMatrix Measure.count categoricalMass θ =
      diagonal (fun i => (θ i)⁻¹) + of (fun _ _ => (1 - ∑ i, θ i)⁻¹) := by
  ext i j
  rw [fisherMatrix, of_apply, integral_count, Fintype.sum_option, Matrix.add_apply,
    Matrix.of_apply, add_comm, score_none h, score_none h]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp only [score_some hp, categoricalMass, Pi.single_eq_same, mul_one,
        mul_inv_cancel₀ (hp i).ne', one_mul, diagonal_apply, Pi.single_apply]
      split <;> simp_all
    · intro k _ hk
      simp [score_some hp, Pi.single_apply, hk]
    · simp
  · rw [categoricalMass]
    field_simp [(sub_pos.mpr h).ne']

variable [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]

/-- The inverse categorical Fisher matrix is the covariance of the free
indicator coordinates (2.38). -/
theorem inv_fisherMatrix_categoricalMass (hp : ∀ i, 0 < θ i) (h : ∑ i, θ i < 1) :
    (fisherMatrix Measure.count categoricalMass θ)⁻¹ = diagonal θ - vecMulVec θ θ := by
  rw [fisherMatrix_categoricalMass hp h]
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [add_mul, Matrix.add_apply, Matrix.diagonal_mul, mul_sub, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [of_apply, vecMulVec_apply, diagonal_apply, ← mul_assoc,
    ← Finset.sum_mul, ← Finset.mul_sum]
  have hi := hp i
  have ht := sub_pos.mpr h
  by_cases he : i = j
  · subst j
    simp only [ite_true, Matrix.one_apply_eq]
    field_simp
    ring
  · rw [ite_eq_right he, Matrix.one_apply_ne he]
    field_simp
    ring

/-- The determinant includes the reciprocal of the omitted probability (2.39). -/
theorem det_fisherMatrix_categoricalMass (hp : ∀ i, 0 < θ i) (h : ∑ i, θ i < 1) :
    (fisherMatrix Measure.count categoricalMass θ).det =
      (1 - ∑ i, θ i)⁻¹ * ∏ i, (θ i)⁻¹ := by
  have he : diagonal θ - vecMulVec θ θ = diagonal θ *
      (1 + replicateCol Unit (fun _ => (-1 : ℝ)) * replicateRow Unit θ) := by
    rw [mul_add, mul_one]
    ext i j
    rw [Matrix.add_apply, Matrix.diagonal_mul]
    simp [vecMulVec_apply, Matrix.mul_apply, sub_eq_add_neg]
  have hi := congrArg Matrix.det (inv_fisherMatrix_categoricalMass hp h)
  rw [he, Matrix.det_mul, Matrix.det_diagonal, det_one_add_replicateCol_mul_replicateRow,
    Matrix.det_nonsing_inv] at hi
  simp only [Ring.inverse_eq_inv', dotProduct, mul_neg, mul_one, Finset.sum_neg_distrib] at hi
  rw [← inv_inv (fisherMatrix Measure.count categoricalMass θ).det, hi,
    _root_.mul_inv_rev, Finset.prod_inv_distrib, sub_eq_add_neg]

end Cslib.Probability
