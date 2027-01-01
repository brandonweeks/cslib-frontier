/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Algorithms.LinearAlgebra.Cholesky
import CslibFrontier.Algorithms.LinearAlgebra.CholeskyNorm
import CslibFrontier.Algorithms.LinearAlgebra.CholeskyNegative
import CslibFrontier.Algorithms.LinearAlgebra.CholeskySuccess
import CslibFrontier.Algorithms.LinearAlgebra.GaxpyCholesky
import CslibFrontier.Algorithms.LinearAlgebra.GaxpyCholeskyCost
import CslibFrontier.Algorithms.LinearAlgebra.ReverseCholesky
import CslibFrontier.Algorithms.LinearAlgebra.LUSolve
import CslibFrontier.Algorithms.LinearAlgebra.PositiveLU
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PositiveQuadraticForm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SymmetricPart
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SkewSchur
import CslibFrontierResults.Registry

/-!
# Positive quadratic forms without matrix symmetry
-/

register_result "gvl-positive-congruence" where
  title := "Full-rank congruence preserves positive quadratic forms"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Theorem 4.2.1 and Corollary 4.2.2",
      locator := "Fourth edition, §4.2.1, p. 160" }]
  theorems := [Cslib.ForMathlib.Matrix.toQuadraticForm'_posDef_congr,
    Cslib.ForMathlib.Matrix.toQuadraticForm'_posDef_submatrix,
    Cslib.ForMathlib.Matrix.diag_pos_of_toQuadraticForm'_posDef,
    Cslib.ForMathlib.Matrix.det_ne_zero_of_toQuadraticForm'_posDef]
  review := .recorded
  scope := "Positive quadratic evaluation on nonzero vectors implies nonsingularity and \
    positive diagonal entries. Full column rank and injective principal restrictions \
    preserve positivity even when the original matrix is nonsymmetric."

register_result "gvl-positive-spectrum" where
  title := "Quadratic positivity and the eigenvalues of the symmetric part"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Theorem 4.2.3",
      locator := "Fourth edition, §4.2.1, p. 160" }]
  theorems := [Cslib.ForMathlib.Matrix.dotProduct_mulVec_symmPart,
    Cslib.ForMathlib.Matrix.isHermitian_symmPart,
    Cslib.ForMathlib.Matrix.toQuadraticForm'_posDef_iff_symmPart_eigenvalues_pos]
  review := .recorded
  scope := "For real square matrices the quadratic form is positive definite exactly \
    when every eigenvalue of the symmetric part is positive."

register_result "gvl-positive-lu" where
  title := "Positive pivots in unpivoted elimination"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Corollary 4.2.4",
      locator := "Fourth edition, §4.2.1, p. 161" }]
  theorems := [Cslib.LinearAlgebra.lu_diag_pos, Cslib.LinearAlgebra.packedLU_of_posDef]
  review := .recorded
  scope := "Positive quadratic evaluation on nonzero vectors guarantees successful \
    packed LU with every pivot positive. This exact result permits nonsymmetric inputs."

register_result "gvl-cholesky" where
  title := "Existence and uniqueness of the positive-diagonal Cholesky factor"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Theorem 4.2.7",
      locator := "Fourth edition, §4.2.3, p. 163" }]
  theorems := [Cslib.LinearAlgebra.cholesky_unique, Cslib.LinearAlgebra.existsUnique_cholesky]
  review := .recorded
  scope := "A real symmetric positive definite matrix has a unique lower triangular G \
    with positive diagonal satisfying A = GGᵀ. This structural result precedes Algorithm 4.2.1."

register_result "gvl-skew-schur" where
  title := "Symmetric and skew parts of a positive Schur complement"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Theorem 4.2.5, equations (4.2.1)–(4.2.4)",
      locator := "Fourth edition, §4.2.2, pp. 161–162" }]
  theorems := [Cslib.ForMathlib.Matrix.positive_skew_schur]
  review := .recorded
  scope := "A single elimination step on a positive real quadratic form gives a positive \
    pivot and explicit trailing symmetric positive definite and skew-symmetric blocks. \
    The quadratic identity holds for all nonzero trailing vectors."

register_result "gvl-cholesky-solve" where
  title := "Solve with a supplied Cholesky factor"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Triangular solves following Theorem 4.2.7",
      locator := "Fourth edition, §4.2.3, p. 163" }]
  theorems := [Cslib.LinearAlgebra.solveTriangularPair_spec,
    Cslib.LinearAlgebra.solveCholesky_spec]
  review := .recorded
  scope := "Given a lower triangular G with A = GGᵀ, the exact solve returns the unique \
    solution precisely when all diagonal entries are nonzero. Factor computation and \
    rounding are separate."

register_result "gvl-gaxpy-cholesky" where
  title := "Checked lower-triangle Cholesky by column updates"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Equation (4.2.9) and Algorithm 4.2.1",
      locator := "Fourth edition, §4.2.5, p. 164" }]
  theorems := [Cslib.LinearAlgebra.cholesky_column, Cslib.LinearAlgebra.gaxpyCholesky_spec,
    Cslib.LinearAlgebra.gaxpyCholesky_full]
  review := .recorded
  scope := "On real symmetric positive definite input the checked recurrence succeeds \
    at every prefix. Each active radicand is positive. Only the lower triangle changes. \
    This noncomputable real model leaves physical storage and rounding open."

register_result "gvl-cholesky-size" where
  title := "Entry and spectral norm bounds for the returned Cholesky triangle"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Factor bounds preceding the Wilkinson discussion",
      locator := "Fourth edition, §4.2.6, p. 165" }]
  theorems := [Cslib.LinearAlgebra.gaxpyCholesky_bounds]
  review := .recorded
  scope := "Squared stored factor entries are bounded by the input diagonal via row \
    sums of squares. The extracted lower triangle has squared spectral norm equal to \
    the input spectral norm. Both statements concern exact arithmetic."

register_result "gvl-cholesky-success" where
  title := "Exact Cholesky completion characterizes positive definiteness"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Converse following Algorithm 4.2.1",
      locator := "Fourth edition, §4.2.6, pp. 164–165" }]
  theorems := [Cslib.LinearAlgebra.gaxpyCholesky_reconstruct,
    Cslib.LinearAlgebra.gaxpyCholesky_isSome_iff,
    Cslib.LinearAlgebra.gaxpyCholesky_eq_none_of_nonpos]
  review := .recorded
  scope := "On symmetric real matrices the checked process completes precisely for \
    positive definite input. A nonpositive active radicand forces failure."

register_result "gvl-cholesky-arithmetic" where
  title := "Exact weighted query counts for gaxpy Cholesky"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 4.2.1",
      locator := "Fourth edition, §4.2.5, p. 164" }]
  theorems := [Cslib.LinearAlgebra.gaxpyCholeskyCounted_eq,
    Cslib.LinearAlgebra.gaxpyCholeskyCounted_cost,
    Cslib.LinearAlgebra.gaxpyCholeskyCounted_total,
    Cslib.LinearAlgebra.gaxpyCholeskyCounted_flops]
  review := .recorded
  scope := "The exact query refinement agrees even on failure. A successful run uses \
    (n³−n)/6 multiplications and as many subtractions, n(n+1)/2 divisions and n roots. \
    Comparisons, indexing, memory traffic and machine time are outside the count."

register_result "gvl-reverse-cholesky" where
  title := "Compute the upper triangular factor in A = RRᵀ"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P4.2.2",
      locator := "Fourth edition, §4.2, p. 173" }]
  theorems := [Cslib.LinearAlgebra.reverseCholesky_spec]
  review := .recorded
  scope := "Reversing both axes before and after exact Cholesky gives the unique upper \
    triangular factor with positive diagonal for real symmetric positive definite input."

register_result "gvl-cholesky-negative" where
  title := "A negative unit direction from checked Cholesky"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P4.2.7",
      locator := "Fourth edition, §4.2, p. 174" }]
  theorems := [Cslib.LinearAlgebra.choleskyWithWitness_toOption,
    Cslib.LinearAlgebra.choleskyWithWitness_negative,
    Cslib.LinearAlgebra.choleskyWithWitness_zero]
  review := .recorded
  scope := "On symmetric real input a strictly negative active radicand produces a \
    Euclidean unit vector of strictly negative quadratic value. A zero radicand halts \
    without a witness. Successful results agree with Algorithm 4.2.1."
