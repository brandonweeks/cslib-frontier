/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.ConditionExamples
import CslibFrontier.Foundations.Analysis.InversePerturbation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DistanceToSingular
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SolveDerivative
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ConditionNumber
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Skeel
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DeterminantUpdate
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SolvePerturbation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.StructuredBackwardError
import CslibFrontier.Algorithms.Lean.Query.Arith.PowerUpdate
import CslibFrontier.Algorithms.LinearAlgebra.StructuredGaxpy
import CslibFrontier.Algorithms.Lean.Query.Arith.HermitianAction
import CslibFrontier.Algorithms.LinearAlgebra.SymmetricStorage
import CslibFrontier.Algorithms.LinearAlgebra.VectorizedSolve
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitUpperTriangular
import CslibFrontier.Algorithms.LinearAlgebra.BlockSolve
import CslibFrontier.Algorithms.LinearAlgebra.BlockSolveCost
import CslibFrontier.Algorithms.LinearAlgebra.ShiftedChain
import CslibFrontier.Algorithms.LinearAlgebra.ShiftedPair
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitLowerInverse
import CslibFrontier.Algorithms.LinearAlgebra.ColumnSolve

import CslibFrontier.Algorithms.LinearAlgebra.TwoSidedSolve
import CslibFrontier.Algorithms.LinearAlgebra.UpperKernel
import CslibFrontier.Algorithms.Lean.Query.Arith.RankOnePower
import CslibFrontier.Algorithms.LinearAlgebra.TileLayout
import CslibFrontier.Algorithms.LinearAlgebra.TridiagonalGaxpy
import CslibFrontier.Algorithms.LinearAlgebra.BandGaxpy
import CslibFrontier.Algorithms.LinearAlgebra.CacheBlocking
import CslibFrontier.Algorithms.LinearAlgebra.VectorTraffic
import CslibFrontier.Algorithms.Lean.Query.Arith.MatMul
import CslibFrontier.Algorithms.Lean.Query.Arith.MatrixChain
import CslibFrontier.Algorithms.Lean.Query.Arith.ComplexMatrix
import CslibFrontier.Algorithms.Lean.Query.Arith.Contraction
import CslibFrontier.Algorithms.Lean.Query.Arith.ShiftProduct
import CslibFrontier.Algorithms.Lean.Query.Arith.TriangularProduct
import CslibFrontier.Algorithms.LinearAlgebra.Gaxpy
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
    Cslib.LinearAlgebra.forwardSubstituteArray_cost,
    Cslib.LinearAlgebra.forwardSubstituteArray_eq,
    Cslib.LinearAlgebra.forwardSubstituteCounted_cost,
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

register_result "gvl-counted-dot" where
  title := "Dot product with an explicit initial accumulator"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 1.1.1",
      locator := "Fourth edition, §1.1.5, p. 4" }]
  theorems := [
    Cslib.LinearAlgebra.dotPrefix_cost,
    Cslib.LinearAlgebra.dotPrefix_eq,
    Cslib.LinearAlgebra.dotProductCounted_cost,
    Cslib.LinearAlgebra.dotProductCounted_eq]
  review := .recorded
  scope := "Over semirings the zero-initialized dot product takes n products and n sums. \
    Forward substitution instead initializes at the first product of each nonempty row."

register_result "gvl-gaxpy" where
  title := "Saxpy and two schedules for a matrix-vector update"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithms 1.1.2–1.1.4",
      locator := "Fourth edition, §§1.1.5–6, pp. 4–5" }]
  theorems := [
    Cslib.LinearAlgebra.saxpyPrefix_cost,
    Cslib.LinearAlgebra.saxpyPrefix_eq,
    Cslib.LinearAlgebra.rowGaxpy_cost,
    Cslib.LinearAlgebra.rowGaxpy_eq,
    Cslib.LinearAlgebra.columnGaxpy_cost,
    Cslib.LinearAlgebra.columnGaxpy_eq,
    Cslib.LinearAlgebra.gaxpy_eq]
  review := .recorded
  scope := "For an m by n matrix over a commutative semiring both schedules \
    update the output vector with mn products and mn additions. Indexing, \
    memory traffic, runtime and rounding are outside these counts."

register_result "gvl-matrix-updates" where
  title := "Scalar, saxpy and outer-product matrix updates"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithms 1.1.5, 1.1.7 and 1.1.8",
      locator := "Fourth edition, §§1.1.11, 1.1.13–14, pp. 8 and 11" }]
  theorems := [
    Cslib.LinearAlgebra.ijkUpdate_cost,
    Cslib.LinearAlgebra.ijkUpdate_eq,
    Cslib.LinearAlgebra.saxpyUpdate_cost,
    Cslib.LinearAlgebra.saxpyUpdate_eq,
    Cslib.LinearAlgebra.outerUpdate_cost,
    Cslib.LinearAlgebra.outerUpdate_eq,
    Cslib.LinearAlgebra.outerUpdate_eq_ijkUpdate,
    Cslib.LinearAlgebra.saxpyUpdate_entry]
  review := .recorded
  scope := "Updating C by AB with inner dimension r costs mnr additions and mnr products. \
    The column schedule uses commutativity. The others work over arbitrary semirings. \
    The counts describe scalar arithmetic only."

register_result "gvl-query-matrix-update" where
  title := "Adding a separately computed dot product per matrix entry"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 1.1.6",
      locator := "Fourth edition, §1.1.12, p. 10" }]
  theorems := [
    Cslib.Query.eval_schoolbookMatMulUpdate,
    Cslib.Query.cost_schoolbookMatMulUpdate]
  review := .recorded
  scope := "The arithmetic query program computes C + AB for exact addition and \
    multiplication. Each dot uses right-associated addition. Even at inner dimension \
    zero, adding the dot product to C costs one addition per entry."

register_result "gvl-vector-register-traffic" where
  title := "Register traffic for gaxpy and a rank-one update"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Gaxpy versus outer product",
      locator := "Fourth edition, §1.5.2, p. 45" }]
  theorems := [
    Cslib.LinearAlgebra.registerGaxpy_eq,
    Cslib.LinearAlgebra.registerRankOne_eq,
    Cslib.LinearAlgebra.registerGaxpy_cost,
    Cslib.LinearAlgebra.registerRankOne_cost,
    Cslib.LinearAlgebra.registerTraffic_gap,
    Cslib.LinearAlgebra.registerTraffic_ratio]
  review := .recorded
  scope := "When a register holds n entries, the schedules use n+3 and 2n+2 \
    full-vector transfers. The ratio tends to two. No cache or runtime claim."

register_result "gvl-cache-blocking" where
  title := "Sharp work bound for three resident matrix tiles"
  topic := "matrix analysis"
  original := true
  sources := [
    { paper := GolubVanLoan2013, theorem := "Constraint (1.5.5) and correction to (1.5.6)",
      locator := "Fourth edition, §1.5.4, pp. 47–48" }]
  theorems := [
    Cslib.LinearAlgebra.cacheTile_work_le,
    Cslib.LinearAlgebra.cacheTile_work_eq_iff,
    Cslib.LinearAlgebra.cacheBlock_work_eq_iff,
    Cslib.LinearAlgebra.cacheBlock_attains,
    Cslib.LinearAlgebra.printed_block_capacity,
    Cslib.LinearAlgebra.ijkUpdate_work_le]
  review := .recorded
  scope := "Original correction to the printed continuous optimum. Each of three \
    square tiles occupies a third of capacity. The printed counts require nine times \
    capacity. The bound applies to counted integer tiles, without asserting optimal \
    discrete partitions, transfer counts or machine performance."

register_result "gvl-column-major-tiles" where
  title := "Contiguous column-major tile packing"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P1.5.3 and the relevance of stride",
      locator := "Fourth edition, §1.5.3, pp. 45–46 and problems, p. 48" }]
  theorems := [
    Cslib.LinearAlgebra.packTiles_get,
    Cslib.LinearAlgebra.tileOffsets,
    Cslib.LinearAlgebra.tileOffsets_disjoint,
    Cslib.LinearAlgebra.tile_row_stride,
    Cslib.LinearAlgebra.tile_column_stride]
  review := .recorded
  scope := "The reversible gather uses full rectangular tiles and column-major block order. \
    Rows within a column have unit stride. The stride across columns within a tile \
    changes from the full height to the tile height. No memory latency claim."

register_result "gvl-tridiagonal-gaxpy" where
  title := "Three-vector tridiagonal matrix action"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P1.5.1",
      locator := "Fourth edition, §1.5, p. 48" }]
  theorems := [Cslib.LinearAlgebra.tridiagonalGaxpy_cost,
    Cslib.LinearAlgebra.tridiagonalGaxpy_eq]
  review := .recorded
  scope := "The compact three-pass update agrees with the dense tridiagonal action. \
    Each stored coefficient costs one multiplication and one addition, including \
    for empty and singleton matrices. No vector throughput assumption."

register_result "gvl-triple-product" where
  title := "Order of evaluation for three rectangular factors"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P1.1.4",
      locator := "Fourth edition, §1.1, p. 13" }]
  theorems := [Cslib.Query.eval_schoolbook_assoc, Cslib.Query.cost_schoolbook_assoc,
    Cslib.Query.cost_schoolbook_matrixChainWeight, Cslib.Query.ijkUpdate_matrixChainWeight,
    Cslib.Query.ijkUpdate_assoc_cost, Cslib.Query.ijkUpdate_assoc_lt_iff]
  review := .recorded
  scope := "Exact semiring products agree. Both weighted query costs and accumulator \
    costs cover zero dimensions. The interval recurrence counts scalar products \
    of entries. No rounded associativity or timing guarantee."

register_result "gvl-complex-product" where
  title := "Complex matrix multiplication with three real matrix products"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P1.1.5",
      locator := "Fourth edition, §1.1, p. 13" }]
  theorems := [Cslib.Query.complexMulGauss_eval_noncomm, Cslib.Query.complexMulGauss_eval_matrix]
  review := .recorded
  scope := "CSLib's complexMulGauss_cost charges three real matrix products and five additions \
    or subtractions. The new correctness proof preserves factor order, so it applies to \
    exact square matrices of any finite size. No floating-point guarantee."

register_result "gvl-triple-contraction" where
  title := "Cubic evaluation of a triple-index sum"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P1.1.6",
      locator := "Fourth edition, §1.1, p. 14" }]
  theorems := [Cslib.Query.eval_tripleContraction, Cslib.Query.cost_tripleContraction,
    Cslib.Query.cost_tripleContraction_le]
  review := .recorded
  scope := "Three dense products and two entrywise products compute every entry over an \
    exact semiring. At most 6n³ unit arithmetic queries for every oracle."

register_result "gvl-shift-product" where
  title := "A selected column of an ordered product of shifted matrices"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P1.1.1",
      locator := "Fourth edition, §1.1, p. 13" }]
  theorems := [Cslib.Query.eval_shiftProductMulVec, Cslib.Query.eval_shiftProduct_column,
    Cslib.Query.cost_shiftProductMulVec]
  review := .recorded
  scope := "A ring-valued algorithm for any column, with the first available in positive \
    dimension. Per shift, n² multiplicative and n² additive queries. No runtime claim."

register_result "gvl-rank-one-power" where
  title := "Powers of an outer product by one scalar exponentiation"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P1.1.3",
      locator := "Fourth edition, §1.1, p. 13" }]
  theorems := [Cslib.Query.eval_rankOnePower, Cslib.Query.cost_rankOnePower,
    Cslib.Query.cost_rankOnePower_le]
  review := .recorded
  scope := "For exact commutative rings and exponent k, the query program computes \
    the matrix power. The unit arithmetic cost is at most 7n² when k−1 fits in n² \
    bits, with natural subtraction. No runtime or bit complexity claim."

register_result "gvl-triangular-product" where
  title := "Upper triangular multiplication by restricted row updates"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 1.2.1",
      locator := "Fourth edition, §1.2, pp. 16–17" }]
  theorems := [Cslib.Query.eval_indexedDotUpdate,
    Cslib.Query.eval_triangularProductUpdate, Cslib.Query.cost_triangularProductUpdate]
  review := .recorded
  scope := "Upper triangular ring factors and arbitrary accumulator. The program queries \
    n(n+1)(n+2)/6 multiplications and as many additions. No charge for arranging indices \
    or copying the lower triangle in this arithmetic model."

register_result "gvl-band-gaxpy" where
  title := "Column updates from compact band storage"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 1.2.2 and P1.2.4",
      locator := "Fourth edition, §1.2, pp. 17–18 and 21, (1.2.1)" }]
  theorems := [Cslib.LinearAlgebra.bandGaxpy_cost,
    Cslib.LinearAlgebra.bandGaxpy_eq, Cslib.LinearAlgebra.bandGaxpy_value,
    Cslib.LinearAlgebra.bandGaxpy_work_le]
  review := .recorded
  scope := "Each active slot of a rectangular band matrix costs one multiply and one add. \
    Padding is arbitrary. Boundary clipping makes 2n(p+q+1) an upper bound on scalar work."

register_result "gvl-upper-kernel" where
  title := "A nonzero null vector at the last triangular pivot"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P3.1.1",
      locator := "Fourth edition, §3.1, p. 110" }]
  theorems := [Cslib.LinearAlgebra.upperKernelCandidate_spec]
  review := .recorded
  scope := "For an upper triangular matrix of order n+1 over a field with only the last \
    diagonal entry zero, the algorithm returns a null vector ending in −1. The leading \
    solve uses n² arithmetic operations."

register_result "gvl-column-substitution" where
  title := "Residual invariants for column-oriented triangular solves"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithms 3.1.3 and 3.1.4",
      locator := "Fourth edition, §3.1, pp. 107–108" }]
  theorems := [Cslib.LinearAlgebra.forwardSubstituteColumns_cost,
    Cslib.LinearAlgebra.forwardSubstituteColumns_eq,
    Cslib.LinearAlgebra.forwardSubstituteColumns_full,
    Cslib.LinearAlgebra.backSubstituteColumns_cost,
    Cslib.LinearAlgebra.backSubstituteColumns_eq]
  review := .recorded
  scope := "Over a field with decidable equality the column schedules agree with checked \
    row substitution, including zero-pivot failures and successful arithmetic counts. \
    Counts price vector updates once per affected component, independent of evaluation strategy."

register_result "gvl-unit-lower-inverse" where
  title := "Exponential inverse growth in a unit triangular family"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P3.1.2",
      locator := "Fourth edition, §3.1, p. 110" }]
  theorems := [Cslib.ForMathlib.Matrix.inv_one_sub_strictLower,
    Cslib.ForMathlib.Matrix.inv_one_sub_lowerOnes_apply,
    Cslib.ForMathlib.Matrix.inv_one_sub_lowerOnes_frobenius]
  review := .recorded
  scope := "Finite inverse series over commutative rings. For real N with ones strictly \
    below the diagonal and zeros elsewhere, the Frobenius norm of the inverse \
    of I − N is √((4^n + 6n − 1)/9), including order zero."

register_result "gvl-two-sided-solve" where
  title := "Two-sided lower triangular systems"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P3.1.7",
      locator := "Fourth edition, §3.1, p. 110" }]
  theorems := [Cslib.LinearAlgebra.solveTwoSided_spec,
    Cslib.LinearAlgebra.solveTwoSided_eq_none_iff]
  review := .recorded
  scope := "Over exact fields with decidable equality, two lower triangular factors \
    give a unique solution to LXK = B when both are nonsingular. The algorithm \
    rejects exactly singular factors, including consistent nonunique systems."

register_result "gvl-shifted-triangular-pair" where
  title := "Quadratic solution of a shifted triangular product"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P3.1.5",
      locator := "Fourth edition, §3.1, p. 110" }]
  theorems := [Cslib.LinearAlgebra.solveShiftedPair_success,
    Cslib.LinearAlgebra.solveShiftedPair_cost,
    Cslib.LinearAlgebra.solveShiftedPair_flops,
    Cslib.LinearAlgebra.solveShiftedPair_spec]
  review := .recorded
  scope := "For upper triangular S,T the solve succeeds exactly when ST − zI is nonsingular. \
    Retaining the tail image avoids forming ST. The scalar schedule costs 2n² + 6n \
    including both dot products initialized at zero. No elapsed time or rounding claim."

register_result "gvl-shifted-chain" where
  title := "Shifted product solves with cached triangular suffix images"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P3.1.6",
      locator := "Fourth edition, §3.1, p. 110" }]
  theorems := [Cslib.LinearAlgebra.solveShiftedChain_cost,
    Cslib.LinearAlgebra.solveShiftedChain_flops,
    Cslib.LinearAlgebra.solveShiftedChain_spec,
    Cslib.LinearAlgebra.solveShiftedChain_work_le]
  review := .recorded
  scope := "For p upper triangular factors, success is equivalent to nonsingularity of \
    the shifted product. The exact schedule uses p(n² + 4n) + 3n scalar operations \
    on success, at most 8pn² for p positive. No machine cost or rounding claim."

register_result "gvl-block-forward" where
  title := "Block triangular solves with unequal row blocks"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Equations (3.1.3)–(3.1.4) and P3.1.3",
      locator := "Fourth edition, §§3.1.4–5, pp. 108–110" }]
  theorems := [Cslib.LinearAlgebra.blockForward_eq]
  review := .recorded
  scope := "Any partition gives the checked column solves, including zero-width blocks."

register_result "gvl-block-forward-work" where
  title := "The fraction of triangular solve work in matrix updates"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Level-3 fraction of (3.1.4)",
      locator := "Fourth edition, §3.1.5, p. 109" }]
  theorems := [Cslib.LinearAlgebra.level3Work_cons_ijkUpdate,
    Cslib.LinearAlgebra.blockDiagonal_work,
    Cslib.LinearAlgebra.level3Work_add_diagonal, Cslib.LinearAlgebra.level3Fraction_replicate,
    Cslib.LinearAlgebra.level3Fraction_lower_bound]
  review := .recorded
  scope := "Counted diagonal solves and dense accumulator updates yield n²q operations \
    on success and level-3 fraction 1 − 1/N for N equal positive blocks and q positive."

register_result "gvl-unit-triangular" where
  title := "Unit triangular matrices under standard inversion"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P3.1.4",
      locator := "Fourth edition, §3.1.7, p. 110" }]
  theorems := [Cslib.ForMathlib.Matrix.isUnitUpperTriangular_iff,
    Cslib.ForMathlib.Matrix.IsUnitUpperTriangular.mul,
    Cslib.ForMathlib.Matrix.IsUnitUpperTriangular.inv]
  review := .recorded
  scope := "On finite linearly ordered indices the dual order gives the lower case. \
    Ordinary triangular closure uses Mathlib's BlockTriangular.mul and \
    blockTriangular_inv_of_blockTriangular with invertibility. Unit diagonal gives \
    invertibility over commutative rings."

register_result "gvl-rectangular-upper-solve" where
  title := "Consistency and free coordinates in rectangular upper triangular systems"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Nonsquare upper triangular systems",
      locator := "Fourth edition, §3.1.6, pp. 109–110 (upper cases left to the reader)" }]
  theorems := [Cslib.LinearAlgebra.solveTallUpper_eq_some_iff,
    Cslib.LinearAlgebra.solveWideUpper_eq_some_iff, Cslib.LinearAlgebra.solveWideUpper_isSome]
  review := .recorded
  scope := "For an invertible upper triangular leading block over an exact field with \
    decidable equality, tall systems require zero extra right-hand sides. Every free \
    tail gives exactly one solution of a wide system, including in dimension zero."

register_result "gvl-vectorized-consistency" where
  title := "Solving two-sided equations with singular factors"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Equation (1.3.6) and P3.1.7",
      locator := "Fourth edition, §1.3.7, p. 28 and §3.1, p. 110" }]
  theorems := [Cslib.LinearAlgebra.vectorizedSystem_iff, Cslib.LinearAlgebra.solveVectorized_spec]
  review := .recorded
  scope := "Over exact fields with decidable equality, column stacking reduces LXK = B \
    to elimination even for rectangular or singular factors. Rejection means no solution. \
    Uniqueness and efficiency are not required for this fallback."

register_result "gvl-symmetric-gaxpy" where
  title := "Column updates from a packed symmetric matrix"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 1.2.3 and (1.2.2)",
      locator := "Fourth edition, §1.2.7, pp. 18–19" }]
  theorems := [Cslib.LinearAlgebra.packLower_get, Cslib.LinearAlgebra.lowerSlot_surjective,
    Cslib.LinearAlgebra.symmetricView_packLower, Cslib.LinearAlgebra.packLower_symmetricView,
    Cslib.LinearAlgebra.columnGaxpy_packLower]
  review := .recorded
  scope := "Column stacking uses n(n+1)/2 slots. Reflecting the upper positions gives \
    the original symmetric matrix. The gaxpy schedule takes n² products and n² sums \
    over commutative semirings by columnGaxpy_cost, excluding packing and indexing costs."

register_result "gvl-hermitian-action" where
  title := "Hermitian matrix action from one real array"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P1.2.5",
      locator := "Fourth edition, §1.2, p. 21" }]
  theorems := [Cslib.Query.packHermitian_inj, Cslib.Query.eval_hermitianAction,
    Cslib.Query.cost_hermitianAction]
  review := .recorded
  scope := "The real array determines the Hermitian input. Four real dot products per row \
    compute both output components, sharing each reflected imaginary negation. Scalar \
    query costs exclude packing and movement."

register_result "gvl-packed-congruence" where
  title := "Congruence using packed symmetric input and output"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P1.2.6",
      locator := "Fourth edition, §1.2, p. 21, using (1.2.2) on p. 18" }]
  theorems := [Cslib.LinearAlgebra.packedCongruence_cost,
    Cslib.LinearAlgebra.packedCongruence_eq,
    Cslib.LinearAlgebra.symmetricView_packedCongruence]
  review := .recorded
  scope := "For symmetric A and n by p X over a commutative semiring, the packed \
    result reconstructs XᵀAX. Saving AX and evaluating only lower output dots costs \
    n²p + np(p+1)/2 products and as many additions. Indexing and copies are excluded."

register_result "gvl-structured-gaxpy" where
  title := "Column updates for symmetric Toeplitz and reversed circulant matrices"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P1.2.7 and P1.2.8",
      locator := "Fourth edition, §1.2, p. 21" }]
  theorems := [Cslib.LinearAlgebra.symmetricToeplitz_isSymm,
    Cslib.LinearAlgebra.exists_toeplitz_eq_symmetricToeplitz,
    Cslib.LinearAlgebra.circulant_rev_apply, Cslib.LinearAlgebra.columnGaxpy_distance,
    Cslib.LinearAlgebra.columnGaxpy_circulant_rev]
  review := .recorded
  scope := "Over commutative semirings, the column updates from n coefficients use \
    n² additions and n² products each by columnGaxpy_cost. Indexing, buffer reuse and \
    machine time are outside the count."

register_result "gvl-power-update" where
  title := "Low-rank factors for the correction to a matrix power"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P1.2.10",
      locator := "Fourth edition, §1.2, p. 21" }]
  theorems := [Cslib.Query.eval_powerUpdate, Cslib.Query.cost_powerUpdate]
  review := .recorded
  scope := "Over a commutative ring, two n-by-k factors correct the kth power after \
    a rank-one change. Each of the k−1 transitions uses 2n+1 length-n dots, n extra \
    multiplications and n extra additions. Exponents zero and one require no queries."

register_result "gvl-symmetric-band-gaxpy" where
  title := "Matrix-vector updates from a single symmetric band"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P1.2.9",
      locator := "Fourth edition, §1.2, p. 21" }]
  theorems := [Cslib.LinearAlgebra.symmetricBandView_pack,
    Cslib.LinearAlgebra.symmetricBandGaxpy_cost,
    Cslib.LinearAlgebra.symmetricBandGaxpy_eq]
  review := .recorded
  scope := "A symmetric matrix of lower bandwidth p uses n columns of p+1 slots. \
    Each active matrix position costs one multiplication and one addition. \
    The count excludes packing, indexing and data movement."

register_result "gvl-structured-error" where
  title := "Least componentwise perturbation for a prescribed solution"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "(2.6.13) and Oettli–Prager formula",
      locator := "Fourth edition, §2.6.5, p. 92" }]
  theorems := [
    Cslib.ForMathlib.Matrix.hasComponentwisePerturbation_iff,
    Cslib.ForMathlib.Matrix.isLeast_componentwisePerturbation,
    Cslib.ForMathlib.Matrix.no_componentwisePerturbation_iff,
    Cslib.ForMathlib.Matrix.hasComponentwisePerturbation_zero_iff]
  review := .recorded
  scope := "Exact real rectangular systems. The largest scaled residual is attainable when \
    every zero-scale row is satisfied. An inconsistent zero-scale row rules out \
    every finite budget."

register_result "gvl-single-update" where
  title := "Immunity to a single-entry singular perturbation"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P2.6.4",
      locator := "Fourth edition, §2.6, p. 92" }]
  theorems := [
    Cslib.ForMathlib.Matrix.det_add_single,
    Cslib.ForMathlib.Matrix.forall_det_add_single_ne_zero_iff,
    Cslib.ForMathlib.Matrix.det_add_single_neg_inv_eq_zero]
  review := .recorded
  scope := "An invertible matrix over a field stays invertible under every change to one \
    entry exactly when the transposed inverse entry vanishes. Otherwise its \
    negative reciprocal is a singularizing increment."


register_result "gvl-perturbed-solve" where
  title := "Finite relative perturbation bounds for square solves"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Lemma 2.6.1 and Theorem 2.6.2",
      locator := "Fourth edition, §2.6.4, pp. 89–90" }]
  theorems := [
    Cslib.ForMathlib.Matrix.isUnit_add_of_relative_error,
    Cslib.ForMathlib.Matrix.solvePerturbation,
    Cslib.ForMathlib.Matrix.solvePerturbation_infty]
  review := .recorded
  scope := "For compatible norms and relative data errors at most ε with r = ε κ(A) below \
    one, the solution and error norms are bounded by (1+r)/(1−r) and 2r/(1−r) \
    times the original solution norm."

register_result "gvl-skeel" where
  title := "Relative solution error for componentwise perturbations"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Theorem 2.6.3 and (2.6.12)",
      locator := "Fourth edition, §2.6.5, p. 91" }]
  theorems := [
    Cslib.ForMathlib.Matrix.solvePerturbation_skeel]
  review := .recorded
  scope := "The infinity condition number controls invertibility. The numerator uses twice \
    the componentwise tolerance times the Skeel number. The right-hand side \
    must be nonzero."


register_result "gvl-conditioning" where
  title := "Matrix condition number inequalities"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "P2.6.1–2",
      locator := "Fourth edition, §2.6, p. 92" }]
  theorems := [
    Cslib.ForMathlib.Matrix.one_le_norm_mul_norm_inv,
    Cslib.ForMathlib.Matrix.norm_mul_mul_norm_inv_le,
    Cslib.ForMathlib.Matrix.norm_smul_mul_norm_inv]
  review := .recorded
  scope := "Algebra norms over normed fields give a product inequality and invariance under \
    nonzero scaling on units. The lower bound assumes the identity norm is at \
    least one."

register_result "gvl-distance-singular" where
  title := "Attained relative distance to singularity"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "(2.6.6)",
      locator := "Fourth edition, §2.6.2, p. 88" }]
  theorems := [
    Cslib.ForMathlib.ContinuousLinearEquiv.isLeast_relative_singular_perturbation]
  review := .recorded
  scope := "On a nontrivial finite-dimensional real normed space the minimum relative \
    operator norm perturbation giving a nontrivial kernel equals the reciprocal \
    condition number."


register_result "gvl-solve-derivative" where
  title := "Solution sensitivity under affine perturbations"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "(2.6.2), (2.6.4) and P2.6.5",
      locator := "Fourth edition, §2.6, pp. 87–88 and 92" }]
  theorems := [
    Cslib.ForMathlib.Matrix.hasDerivAt_inv_mulVec_affine,
    Cslib.ForMathlib.Matrix.hasDerivAt_inv_mulVec_single]
  review := .recorded
  scope := "Derivative at zero of the perturbed solution for affine real data and \
    its specialization to a single matrix entry for invertible systems."

register_result "gvl-solve-remainder" where
  title := "Finite Taylor remainder for square solves"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "(2.6.2) and (2.6.4)",
      locator := "Fourth edition, §2.6.2, pp. 87–88" }]
  theorems := [
    Cslib.ForMathlib.Matrix.solvePerturbation_remainder,
    Cslib.ForMathlib.Matrix.solvePerturbation_relative]
  review := .recorded
  scope := "The denominator is one minus the step magnitude times the direction and inverse \
    norms. It must be positive. Relative bounds require a nonzero right-hand \
    side."

register_result "gvl-neumann" where
  title := "Neumann series and finite inverse perturbation bounds"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Lemma 2.3.3 and Theorem 2.3.4",
      locator := "Fourth edition, §2.3.4, pp. 74–75" }]
  theorems := [
    Cslib.ForMathlib.inverse_one_sub_neumann,
    Cslib.ForMathlib.norm_inverse_one_sub_sub_one_le,
    Cslib.ForMathlib.inverse_add_perturbation]
  review := .recorded
  scope := "In complete normed rings with normalized identity the smallness test uses the \
    norm of the original inverse times the perturbation, in that order. The \
    strict inequality gives invertibility and the reciprocal gap estimate."


register_result "gvl-inverse-change" where
  title := "Sharp induced norm sensitivity of inversion"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "(2.6.7)",
      locator := "Fourth edition, §2.6.2, p. 88" }]
  theorems := [
    Cslib.ForMathlib.ContinuousLinearEquiv.isGreatest_inverse_change,
    Cslib.ForMathlib.ContinuousLinearEquiv.tendsto_relative_inverse_change]
  review := .recorded
  scope := "Induced operator norms on nontrivial finite-dimensional real spaces. The \
    maximum change below the distance to singularity gives the printed limit as \
    the relative tolerance tends to zero from above."


register_result "gvl-det-condition" where
  title := "Determinant size and conditioning"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "(2.6.9) and following examples",
      locator := "Fourth edition, §2.6.3, p. 89" }]
  theorems := [
    Cslib.ForMathlib.Matrix.det_condition_upperOnes,
    Cslib.ForMathlib.Matrix.det_condition_tenth_identity]
  review := .recorded
  scope := "In positive dimension the triangular example has determinant one and infinity \
    condition number n times two to the power n minus one. One tenth of the \
    identity has condition one for any normalized algebra norm."
