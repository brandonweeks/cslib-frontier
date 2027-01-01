/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Algorithms.LinearAlgebra.ForwardSubstitution
import CslibFrontier.Algorithms.LinearAlgebra.RectangularSolve
import CslibFrontierResults.Registry

/-!
# Results from Matrix Computations, fourth edition
-/

register_result "gvl-row-oriented-forward-substitution" where
  title := "Row-oriented forward substitution"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 3.1.1",
      locator := "Fourth edition, §3.1.1, p. 106" }]
  theorems := [
    Cslib.LinearAlgebra.forwardSubstituteRows_spec,
    Cslib.LinearAlgebra.forwardSubstitute_spec,
    Cslib.LinearAlgebra.forwardSubstituteArray_eq,
    Cslib.LinearAlgebra.forwardSubstituteCounted_eq,
    Cslib.LinearAlgebra.forwardSubstituteCounted_flops]
  review := .recorded
  scope := "For lower triangular matrices over an exact field with decidable equality, \
    each successful prefix solves its rows and preserves the remaining right-hand side. \
    The full loop returns the unique solution on nonsingular inputs and rejects singular \
    inputs at a zero pivot. The left-associated implementation takes n² scalar operations \
    on success. The array loop preserves the result and counts. Physical buffer reuse and \
    format-specific rounding guarantees remain open."

register_result "gvl-rectangular-lower-solve" where
  title := "Consistency and free coordinates in rectangular lower triangular systems"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Nonsquare triangular system solving",
      locator := "Fourth edition, §3.1.6, pp. 109–110 (unnumbered lower triangular cases)" }]
  theorems := [
    Cslib.LinearAlgebra.solveTall_eq_some_iff,
    Cslib.LinearAlgebra.solveWide_eq_some_iff,
    Cslib.LinearAlgebra.solveWide_isSome]
  review := .recorded
  scope := "Over exact fields with decidable equality and invertible leading triangular block. \
    Tall systems check the remaining equations. Wide systems allow an arbitrary prescribed tail."

register_result "gvl-multiple-triangular-systems" where
  title := "Forward substitution with several right-hand sides"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Independent triangular solves",
      locator := "Fourth edition, §3.1.4, p. 108" }]
  theorems := [Cslib.LinearAlgebra.forwardSubstituteMany_spec]
  review := .recorded
  scope := "On lower triangular input the column loop rejects exactly a singular \
    coefficient matrix with at least one right-hand side. Otherwise it returns the \
    unique solution matrix. Block updates (3.1.3)–(3.1.4) remain open."
