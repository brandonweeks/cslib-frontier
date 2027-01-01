/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Algorithms.LinearAlgebra.Cholesky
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
    with positive diagonal satisfying A = GGᵀ. Gaxpy execution and rounding remain open."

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
