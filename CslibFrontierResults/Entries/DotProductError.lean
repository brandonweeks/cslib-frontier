/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Algorithms.LinearAlgebra.DotProductError
import CslibFrontier.Algorithms.LinearAlgebra.EuclideanNormError
import CslibFrontier.Algorithms.LinearAlgebra.ForwardSubstitutionError
import CslibFrontier.Algorithms.LinearAlgebra.KernelRoundoff
import CslibFrontierResults.Registry

/-!
# Error analysis of the standard dot product
-/

register_result "gvl-dot-product-roundoff" where
  title := "Accumulated relative errors and the dot product"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Lemma 2.7.1 and equation (2.7.11)",
      locator := "Fourth edition, §2.7.6, pp. 98–99, recurrence (2.7.9)" }]
  theorems := [
    Cslib.LinearAlgebra.relativeError_prod_le,
    Cslib.LinearAlgebra.roundedDot_backward,
    Cslib.LinearAlgebra.roundedDot_error_le]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex source check at bc8dfdee1f, PR #25320, \
    issuecomment-8268553788. Fourth edition §2.7.6 pp. 98–99. Verified (2.7.9), \
    active errors, Lemma 2.7.1 and (2.7.11) including constants and the empty extension. \
    Independent non-author Codex check at bbdd188989 also verified roundedDot_backward."
  scope := "For active local relative errors bounded by u and n u ≤ 0.01, the \
    left-to-right recurrence incurs absolute error at most 1.01 n u times the sum \
    of absolute products. No concrete format or range guarantee."

register_result "gvl-forward-backward-error" where
  title := "Componentwise backward error for row-oriented forward substitution"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 3.1.1 and equation (3.1.1)",
      locator := "Fourth edition, §3.1.1, p. 106, with (2.7.6), p. 96 and (2.7.9), p. 98" }]
  theorems := [
    Cslib.LinearAlgebra.roundedForward_backward]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex check at bbdd188989, issue #25286. \
    Verified (2.7.6), (2.7.9), Algorithm 3.1.1, active errors and the original finite remainder."
  scope := "For a nonsingular lower triangular real matrix and local relative errors bounded by u \
    with n u ≤ 0.01, the loop solves a perturbed system with coefficientwise relative \
    bound n u + 8 (n u)². The explicit remainder is original. Format and range checks remain open."

register_result "gvl-basic-matrix-roundoff" where
  title := "Finite componentwise error bounds for dense kernels"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 1.1.6 and equations (2.7.17)–(2.7.19)",
      locator := "Fourth edition, §1.1, p. 10 and §2.7.8, p. 100" }]
  theorems := [
    Cslib.LinearAlgebra.roundedSaxpy_error_le,
    Cslib.LinearAlgebra.roundedOuter_error_le,
    Cslib.LinearAlgebra.roundedMul_error_le,
    Cslib.LinearAlgebra.roundedMulAdd_error_le]
  review := .recorded
  scope := "Saxpy and rank-one updates allow bounded local relative errors. \
    Matrix multiplication uses dot products with inner dimension r and r u ≤ 0.01. \
    The remainders and nonzero output update estimate are original."

register_result "gvl-euclidean-norm-roundoff" where
  title := "Relative error of the sum of squares and Euclidean norm"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Problems P2.7.1 and P2.7.4",
      locator := "Fourth edition, §2.7, p. 102, using (2.7.8) and (2.7.9), p. 98" }]
  theorems := [
    Cslib.LinearAlgebra.roundedDot_self_relative,
    Cslib.LinearAlgebra.roundedEuclideanNorm_relative]
  review := .recorded
  scope := "For local relative errors bounded by u and n u ≤ 0.01, the self dot product \
    is nonnegative and its relative error is at most ρ = n u + (n u)². One rounded \
    square root yields relative error at most u + (1 + u)ρ/(1 + √(1 − ρ)). These finite \
    bounds are original. Concrete range and format guarantees remain open."

register_result "gvl-binary-dot" where
  title := "Dot product with checked nearest binary rounding"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Equations (2.7.4), (2.7.9) and (2.7.11)",
      locator := "Fourth edition, §§2.7.3 and 2.7.6, pp. 96, 98–99" }]
  theorems := [
    Cslib.LinearAlgebra.Binary.checkedDot_error_le]
  review := .recorded
  scope := "Original composition on a finite real grid. A successful checked dot product \
    satisfies the absolute bound with u determined by precision and n u ≤ 0.01. \
    Range checks may reject subnormal intermediate results. No hardware guarantee."
