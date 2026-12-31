/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.DifferentialEntropy.Affine
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration
import CslibFrontier.Foundations.Probability.Gaussian.WishartSpectral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Differential entropy of a Gaussian vector

The log density of the standard Gaussian is affine in the squared norm.
Applying the covariance square root adds half the log determinant.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Example 2.4, p. 27, (2.18).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Real Matrix Module Cslib.ForMathlib.Analysis
open Cslib.ForMathlib.ProbabilityTheory
open scoped MatrixOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem stdGaussian_ac : stdGaussian E ≪ volume := by
  rw [stdGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

private theorem stdGaussian_log_density :
    (fun x => log (((stdGaussian E).rnDeriv volume x).toReal)) =ᵐ[stdGaussian E]
      fun x => -‖x‖ ^ 2 / 2 - finrank ℝ E * (log (2 * π) / 2) := by
  apply stdGaussian_ac.ae_le
  rw [stdGaussian_eq_withDensity]
  filter_upwards [Measure.rnDeriv_withDensity (volume : Measure E)
    (f := fun x => ENNReal.ofReal (exp (-‖x‖ ^ 2 / 2) / √(2 * π) ^ finrank ℝ E))
    (by fun_prop)] with x hx
  rw [hx, ENNReal.toReal_ofReal (by positivity), log_div (by positivity) (by positivity),
    log_exp, log_pow, log_sqrt (by positivity)]

private theorem stdGaussian_sq_integrable :
    Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable_norm_pow (by decide)

private theorem integrable_stdGaussian_log_density :
    Integrable (fun x => log (((stdGaussian E).rnDeriv volume x).toReal)) (stdGaussian E) :=
  ((stdGaussian_sq_integrable.neg.div_const 2).sub (integrable_const _)).congr
    stdGaussian_log_density.symm

/-- Differential entropy of the standard Gaussian in nats. -/
theorem diffEntropy_stdGaussian :
    diffEntropy volume (fun x => ((stdGaussian E).rnDeriv volume x).toReal) =
      finrank ℝ E * log (2 * π * exp 1) / 2 := by
  rw [diffEntropy_eq_neg_log stdGaussian_ac, integral_neg,
    integral_congr_ae stdGaussian_log_density,
    integral_sub (f := fun x : E => -‖x‖ ^ 2 / 2) (stdGaussian_sq_integrable.neg.div_const 2)
      (integrable_const _), integral_div, integral_neg,
    integral_norm_sq_stdGaussian, integral_const, probReal_univ, one_smul,
    log_mul (by positivity) (exp_pos 1).ne', log_exp]
  ring

/-- Formula (2.18) for a Gaussian with arbitrary mean and positive definite covariance. -/
theorem diffEntropy_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    diffEntropy volume (fun x => ((multivariateGaussian m S).rnDeriv volume x).toReal) =
      log ((2 * π * exp 1) ^ Fintype.card ι * S.det) / 2 := by
  let L := toEuclideanLin (CFC.sqrt S)
  have hd : LinearMap.det L = √S.det := by
    unfold L
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    simpa using hS.posSemidef.det_sqrt
  have hpos := hS.det_pos
  let A := L.equivOfDetNeZero (by rw [hd]; positivity)
  have hp : multivariateGaussian m S =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => A x + m) := by
    rw [multivariateGaussian]
    congr 1
    funext x
    rw [add_comm]
    rfl
  rw [hp, diffEntropy_map_affine stdGaussian_ac integrable_stdGaussian_log_density,
    diffEntropy_stdGaussian, finrank_euclideanSpace, show A.toLinearMap = L from rfl,
    hd, abs_of_nonneg (sqrt_nonneg _), log_sqrt hpos.le, log_mul (by positivity) hpos.ne', log_pow]
  ring

end Cslib.Probability
