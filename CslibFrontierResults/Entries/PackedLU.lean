/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Algorithms.Lean.Query.Arith.LUFactorNorm
import CslibFrontier.Algorithms.LinearAlgebra.BlockLU
import CslibFrontier.Algorithms.LinearAlgebra.PackedLU
import CslibFrontier.Algorithms.LinearAlgebra.PartialPivot
import CslibFrontier.Algorithms.LinearAlgebra.PivotGrowth
import CslibFrontier.Algorithms.LinearAlgebra.PivotRowGrowth
import CslibFrontier.Algorithms.LinearAlgebra.PivotVector
import CslibFrontier.Algorithms.LinearAlgebra.PivotSolve
import CslibFrontier.Algorithms.LinearAlgebra.SkewGrowth
import CslibFrontier.Algorithms.LinearAlgebra.SymmetricLDL
import CslibFrontier.Algorithms.LinearAlgebra.ColumnDominance
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DominanceMargin
import CslibFrontier.Algorithms.LinearAlgebra.GaxpyLDLCost
import CslibFrontier.Algorithms.LinearAlgebra.GaxpyLDL
import CslibFrontier.Algorithms.LinearAlgebra.LDLTSolve
import CslibFrontier.Algorithms.LinearAlgebra.PackedLUError
import CslibFrontier.Algorithms.LinearAlgebra.LUSolve
import CslibFrontier.Algorithms.LinearAlgebra.LUSolveError
import CslibFrontier.Algorithms.LinearAlgebra.UpperSolve
import CslibFrontierResults.Registry

/-!
# Outer product LU and pivoting
-/

register_result "gvl-packed-outer-product-lu" where
  title := "Packed LU with a possibly singular last pivot"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Theorem 3.2.1 and Algorithm 3.2.1",
      locator := "Fourth edition, §3.2.5, p. 114 and §3.2.8, p. 116" }]
  theorems := [
    Cslib.LinearAlgebra.packedLU_isSome_iff,
    Cslib.LinearAlgebra.packedLU_spec,
    Cslib.LinearAlgebra.packedLU_pivot_ne_zero,
    Cslib.LinearAlgebra.packedLU_factorization,
    Cslib.LinearAlgebra.packedLUCounted_cost,
    Cslib.LinearAlgebra.packedLUCounted_eq,
    Cslib.LinearAlgebra.packedLUCounted_flops]
  review := .recorded
  scope := "The exact field algorithm succeeds precisely for nonzero proper leading minors. \
    The packed matrix yields unit lower and upper factors, unique even at a zero last pivot. \
    The determinant formula also covers singular inputs. Materializing each column and \
    update gives exact scalar counts with leading term 2n³/3. In-place storage, \
    machine time and a rounded vector implementation remain open."

register_result "gvl-unpivoted-lu-solve" where
  title := "Solve the original system by two triangular substitutions"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Equation (3.2.1)",
      locator := "Fourth edition, §3.2, p. 111" }]
  theorems := [Cslib.LinearAlgebra.solveLUFactors_spec, Cslib.LinearAlgebra.solvePackedLU_spec]
  review := .recorded
  scope := "The checked solve succeeds for precisely the matrices with all nonempty \
    leading principal blocks nonsingular. Both substitutions use checked pivots. \
    No runtime or numerical accuracy claim."

register_result "gvl-reverse-row-upper-solve" where
  title := "Checked upper triangular solve and componentwise backward error"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 3.1.2 and equation (3.1.2)",
      locator := "Fourth edition, §3.1.2, p. 107" }]
  theorems := [
    Cslib.LinearAlgebra.checkedBackSubstitute_spec,
    Cslib.LinearAlgebra.roundedBack_backward]
  review := .recorded
  scope := "Reversing row and column order gives the exact upper solve with n² scalar \
    operations on success. The separate real recurrence admits bounded local errors \
    with n u ≤ 0.01 and original relative remainder 8 (n u)². Concrete formats remain open."

register_result "gvl-pivot-product" where
  title := "Leading minors as products of elimination pivots"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Equation (3.2.6) and P3.2.1",
      locator := "Fourth edition, §3.2.5, p. 114 and problems, p. 120" }]
  theorems := [
    Cslib.LinearAlgebra.packedLU_leadingBlock,
    Cslib.LinearAlgebra.packedLU_leadingBlock_isSome_iff,
    Cslib.LinearAlgebra.packedLU_pivot_product,
    Cslib.LinearAlgebra.packedLU_leadingMinor]
  review := .recorded
  scope := "Over exact fields the leading block through pivot k needs only the earlier \
    leading minors to be nonzero. Its determinant equals the product of its packed pivots, \
    even if the last is zero. Successful larger blocks give the same prefix."

register_result "gvl-gaxpy-lu" where
  title := "Column-oriented LU by triangular solves and trailing updates"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 3.2.2",
      locator := "Fourth edition, §3.2.9, p. 117" }]
  theorems := [
    Cslib.LinearAlgebra.packedLU_isSome_of_factors,
    Cslib.LinearAlgebra.gaxpyColumns_spec,
    Cslib.LinearAlgebra.gaxpyColumns_eq_packedLU]
  review := .recorded
  scope := "The column loop agrees with exact outer-product LU on all inputs, including \
    breakdown. Under the proper leading-minor hypothesis every prefix agrees with \
    the corresponding columns. Arithmetic costs, data movement and rounding remain open."

register_result "gvl-block-lu-assembly" where
  title := "Schur update and assembly from block LU subproblems"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Equation (3.2.9) and assembly in Algorithm 3.2.3",
      locator := "Fourth edition, §3.2.11, pp. 118–119" }]
  theorems := [
    Cslib.LinearAlgebra.schur_update_of_panel,
    Cslib.LinearAlgebra.blockLU_of_panel]
  review := .recorded
  scope := "Given a solved panel with invertible leading block and triangular factors \
    for the Schur complement, assembly yields unit lower and upper factors of the input. \
    The separate recursive result discharges the factorization inputs."

register_result "gvl-tall-lu" where
  title := "Elimination for a tall panel with checked divisors"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Equation (3.2.8) and assembly in Algorithm 3.2.3",
      locator := "Fourth edition, §§3.2.10–11, pp. 118–119" }]
  theorems := [
    Cslib.LinearAlgebra.panelLU_isSome_iff,
    Cslib.LinearAlgebra.panelLU_spec,
    Cslib.LinearAlgebra.panelLU_upper_solve,
    Cslib.LinearAlgebra.blockLU_of_panelLU]
  review := .recorded
  scope := "The square top is computed before propagating its upper rows through the \
    lower rectangle. Proper leading minors must be nonzero, and the leading square \
    block must also be invertible if extra rows remain. The upper-right solve is computed. The \
    recursive trailing factorization is an input to the assembly corollary."

register_result "gvl-recursive-lu" where
  title := "Recursive block LU with an exact breakdown criterion"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 3.2.3",
      locator := "Fourth edition, §3.2.11, p. 119" }]
  theorems := [
    Cslib.LinearAlgebra.schur_leadingMinor,
    Cslib.LinearAlgebra.schur_proper,
    Cslib.LinearAlgebra.blockLU_spec]
  review := .recorded
  scope := "Every positive width succeeds exactly when all proper leading minors \
    are nonzero. The computed unit lower and upper factors reconstruct the input. \
    LU existence alone permits breakdown. Necessity of the proper-minor condition \
    is original for this implementation. Counts, traffic and rounding are open."

register_result "gvl-packed-lu-backward" where
  title := "Componentwise backward error of outer-product LU"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Theorem 3.3.1",
      locator := "Fourth edition, §3.3.1, p. 122, (3.3.1)–(3.3.2)" }]
  theorems := [Cslib.LinearAlgebra.roundedLU_exact, Cslib.LinearAlgebra.roundedLU_backward,
    Cslib.LinearAlgebra.roundedLU_backward_quadratic]
  review := .recorded
  scope := "For a successful packed run with active relative errors bounded by u, the \
    residual is bounded entrywise by ((1+u)^(2(n−1))−1) times the sum of absolute input \
    and the product of absolute factors. For t = 2(n−1)u ≤ 0.01 the coefficient is at \
    most t + t². P3.3.1 treats initial input rounding separately."

register_result "gvl-rounded-lu-solve" where
  title := "Backward error of an LU solve with rounded elimination and substitutions"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Theorem 3.3.2",
      locator := "Fourth edition, §3.3.2, p. 124, (3.3.14)" }]
  theorems := [Cslib.LinearAlgebra.roundedLUSolve_backward]
  review := .recorded
  scope := "Successful rounded solves satisfy a nearby system. For active errors bounded \
    by u, with nu and 2(n−1)u at most 0.01, the coefficients on absolute input and \
    absolute factor product have leading terms 2(n−1)u and (4n−2)u for positive order. \
    The finite bound retains the cross term. No format or range guarantee."

register_result "gvl-absolute-factor-product" where
  title := "Quadratic arithmetic for the infinity norm of the absolute factor product"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P3.3.2(a)–(b)",
      locator := "Fourth edition, §3.3, p. 125" }]
  theorems := [Cslib.Query.eval_packedRowSums, Cslib.Query.norm_eval_packedRowSums,
    Cslib.Query.cost_packedRowSums, Cslib.Query.rounded_absolute_product_le]
  review := .recorded
  scope := "Summing upper rows and applying the unit lower factor costs n(n−1) additions \
    and half as many multiplications. Absolute values and maximum selection are uncharged. \
    The separate rounded product bound assumes local relative errors and nu ≤ 0.01."

register_result "gvl-lu-input-rounding" where
  title := "Packed LU backward error including input rounding"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P3.3.1",
      locator := "Fourth edition, §3.3, p. 125, extending (3.3.2) on p. 122" }]
  theorems := [Cslib.LinearAlgebra.roundedLU_input_backward,
    Cslib.LinearAlgebra.roundedLU_input_three, Cslib.LinearAlgebra.roundedLU_input_quadratic]
  review := .recorded
  scope := "For a successful run with componentwise input and active local errors \
    bounded relatively by u, the coefficient against the original input is at most \
    (1+u)^(2(n−1)+1)−1. For n ≥ 2 and t = 3(n−1)u ≤ 0.01 it is at most t + t². \
    The singleton residual can equal u. Concrete format and range checks remain open."

register_result "gvl-partial-pivot" where
  title := "Outer-product LU with partial pivoting"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 3.4.1 and equation (3.4.3)",
      locator := "Fourth edition, §3.4.3, p. 128" }]
  theorems := [Cslib.LinearAlgebra.partialPivotLU_spec, Cslib.LinearAlgebra.partialPivotLU_counts,
    Cslib.LinearAlgebra.partialPivotLU_comparisons, Cslib.LinearAlgebra.partialPivotLU_flops]
  review := .recorded
  scope := "All square inputs over an ordered field admit a packed result reconstructing \
    the permuted input, with multipliers bounded by one. The search costs n(n−1)/2 \
    comparisons. Arithmetic counts include skipped columns. The permutation is returned \
    directly. Physical in-place storage and rounding remain open."

register_result "gvl-pivot-vector" where
  title := "Replay row interchanges in both directions"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Pivot array and Algorithm 3.4.1",
      locator := "Fourth edition, §§3.4.1 and 3.4.3, pp. 126 and 128" }]
  theorems := [Cslib.LinearAlgebra.pivotVector_active,
    Cslib.LinearAlgebra.replayPivots_pivotVector, Cslib.LinearAlgebra.undoPivots_pivotVector]
  review := .recorded
  scope := "Encode any gather permutation as n−1 active suffix swaps. Forward replay \
    gathers by the permutation and reverse replay by its inverse. This construction \
    takes the final permutation as input. Physical memory reuse remains open."

register_result "gvl-pivot-growth" where
  title := "Exponential final pivot under first-maximum partial pivoting"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Example after (3.4.9)",
      locator := "Fourth edition, §3.4.5, p. 131" }]
  theorems := [Cslib.LinearAlgebra.partialPivotLU_growth]
  review := .recorded
  scope := "On the order n+1 family with final column one, exact partial pivoting \
    returns the identity permutation and final pivot 2^n. The general normalized \
    growth bound and rounding analysis remain open."

register_result "gvl-pivot-solve" where
  title := "Unique solution by partial pivoting and triangular solves"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Solve after Algorithm 3.4.1",
      locator := "Fourth edition, §3.4.3, p. 129" }]
  theorems := [
    Cslib.LinearAlgebra.solvePartialPivot_spec, Cslib.LinearAlgebra.solvePartialPivot_isSome_iff]
  review := .recorded
  scope := "Over exact ordered fields the pivoted solve succeeds precisely for nonsingular \
    matrices and returns the unique solution. It reconstructs the swaps from the final \
    permutation. Rounded solves and physical overwrite remain open."

register_result "gvl-pivot-row-growth" where
  title := "Exact upper-factor row bounds under partial pivoting"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Original bound motivated by (3.4.7)",
      locator := "Fourth edition, §3.4.5, pp. 130–131" }]
  theorems := [Cslib.LinearAlgebra.partialPivotLU_row_le,
    Cslib.LinearAlgebra.partialPivotLU_norm_le]
  review := .recorded
  scope := "Given input absolute row sums at most M, row i of U has absolute sum at most \
    2^i M from index zero. Over the reals the induced infinity norm grows by at most \
    2^(n−1). The computed intermediate growth factor in (3.4.8) remains open."

register_result "gvl-positive-form-growth" where
  title := "Unbounded unpivoted LU growth for positive quadratic forms"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Example after Corollary 4.2.4",
      locator := "Fourth edition, §4.2.1, p. 161" }]
  theorems := [Cslib.LinearAlgebra.packedLU_skew_pair,
    Cslib.LinearAlgebra.packedLU_unbounded_of_quadratic_pos]
  review := .recorded
  scope := "Correcting the printed final pivot to ε + m²/ε, exact packed LU can produce \
    arbitrarily large multipliers and pivots even for positive quadratic forms with \
    input entries bounded by one. Symmetry is absent."

register_result "gvl-symmetric-ldlt" where
  title := "Unique symmetric LDLᵀ factorization from checked LU"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Theorem 4.1.3",
      locator := "Fourth edition, §4.1.2, p. 157" }]
  theorems := [Cslib.LinearAlgebra.upper_eq_diagonal_mul_transpose,
    Cslib.LinearAlgebra.packedLU_ldlt]
  review := .recorded
  scope := "Over fields a symmetric matrix with nonsingular proper leading blocks has \
    unique unit lower and diagonal factors recovered from packed LU. The final diagonal \
    may vanish. This uses the full LU loop."

register_result "gvl-gaxpy-ldlt" where
  title := "Gaxpy LDLᵀ with checked pivot divisions"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 4.1.1",
      locator := "Fourth edition, §4.1.2, pp. 157–158" }]
  theorems := [Cslib.LinearAlgebra.gaxpyLDL_prefix, Cslib.LinearAlgebra.gaxpyLDL_prefix_entries,
    Cslib.LinearAlgebra.gaxpyLDL_reconstruct, Cslib.LinearAlgebra.gaxpyLDL_isSome_iff,
    Cslib.LinearAlgebra.gaxpyLDL_spec]
  review := .recorded
  scope := "LU alone permits zero intermediate pivots. For symmetric inputs with \
    nonzero proper leading minors the lower-triangle loop completes, reconstructs A \
    and preserves strict upper entries. A zero final pivot requires no division."

register_result "gvl-ldlt-solve" where
  title := "Checked three-stage solve with symmetric LDLᵀ factors"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Solve after Theorem 4.1.3",
      locator := "Fourth edition, §4.1.2, p. 157" }]
  theorems := [Cslib.LinearAlgebra.solveLDLTFactors_spec, Cslib.LinearAlgebra.solveLDLT_spec,
    Cslib.LinearAlgebra.solveLDLT_isSome_iff]
  review := .recorded
  scope := "For symmetric input the exact factor-and-solve succeeds precisely when all \
    leading principal blocks including the full matrix are nonsingular. It returns the \
    unique solution. A zero last pivot prevents the diagonal solve."

register_result "gvl-column-dominance" where
  title := "Sharp pivot and multiplier bounds for column dominant matrices"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Theorem 4.1.1 and P4.1.3",
      locator := "Fourth edition, §4.1, pp. 155 and 158–159" }]
  theorems := [
    Cslib.LinearAlgebra.columnDominant_schur,
    Cslib.LinearAlgebra.packedLU_of_columnDominant,
    Cslib.LinearAlgebra.packedLU_columnDominant_sharp,
    Cslib.LinearAlgebra.ldlt_columnDominant_bounds]
  review := .recorded
  scope := "Nonsingular column dominant matrices admit packed LU with multipliers bounded \
    by one. Absolute column sums of L are at most two. Pivot magnitudes are at \
    most twice the original diagonal magnitudes. A symmetric example attains \
    both constants."


register_result "gvl-dominance-margin" where
  title := "Inverse norm bounds from strict diagonal dominance"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Theorem 4.1.2, equation (4.1.3) and P4.1.2",
      locator := "Fourth edition, §4.1, pp. 156 and 158" }]
  theorems := [
    Cslib.ForMathlib.Matrix.mul_le_norm_mulVec_of_row_margin,
    Cslib.ForMathlib.Matrix.norm_inv_le_of_row_margin,
    Cslib.ForMathlib.Matrix.norm_transpose_inv_le_of_col_margin,
    Cslib.ForMathlib.Matrix.norm_inv_le_of_min_row_margin,
    Cslib.ForMathlib.Matrix.norm_transpose_inv_le_of_min_col_margin]
  review := .recorded
  scope := "Positive row or column margins give nonsingularity and reciprocal bounds on \
    inverse infinity or one norms. The induced one norm is the infinity norm of \
    the transpose."


register_result "gvl-ldlt-arithmetic" where
  title := "Arithmetic counts for cached gaxpy LDLᵀ"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 4.1.1",
      locator := "Fourth edition, §4.1.2, p. 158" }]
  theorems := [
    Cslib.LinearAlgebra.gaxpyLDLCounted_eq,
    Cslib.LinearAlgebra.gaxpyLDLCounted_cost,
    Cslib.LinearAlgebra.gaxpyLDLCounted_total,
    Cslib.LinearAlgebra.gaxpyLDLCounted_flops]
  review := .recorded
  scope := "The counted column loop agrees on success and failure. On symmetric inputs with \
    nonzero proper leading minors the unit arithmetic cost W satisfies 3W + 4n \
    = n³ + 3n². Indexing and machine time remain open."
