# Roadmap for numerical linear algebra

Part of the [roadmap](../ROADMAP.md), following Golub and Van Loan's [*Matrix Computations*, fourth edition](../manual/sources/matrix-computations.md#golubvanloan2013).
The goal is to formalize the principal algorithms and their guarantees across all twelve chapters.
Section numbers identify the source material, while the order below follows proof dependencies.
The proposed milestones select representative results and do not cover every exercise or implementation variant.

## Working index

The [locator index](matrix-computations-index.csv) groups candidates by section priority.
This is a suggested reading order. Individual results can require prerequisites from later sections.
The initial PDF bookmarks and text-layer matches have been checked against the fourth edition.
PDF pages count from one and include 24 pages before printed page 1.
**Checked** records a locator inspection, independent of mathematical verification and review.
Coverage is provisional pending reconciliation with ongoing issues and upstream developments.
**Formalized on fork** records a local proof of the stated layer only.
The index includes selected equations and unnumbered results. Continue adding substantial omitted results.
Where the notes flag a possible error, check the scan and prove a correction or counterexample before treating it as resolved.

### Structured kernels on the fork

- Algorithm 1.2.1 restricts each dot to the active diagonal interval.
  The [query program](../CslibFrontier/Algorithms/Lean/Query/Arith/TriangularProduct.lean) counts exactly one multiply and add per ordered triple.
- Algorithm 1.2.2 and P1.2.4 share [rectangular band storage](../CslibFrontier/Algorithms/LinearAlgebra/BandGaxpy.lean).
  Clipped column segments avoid unused padding, including columns entirely beyond the output rows.
- Algorithm 1.2.3 uses a [packed lower triangle](../CslibFrontier/Algorithms/LinearAlgebra/SymmetricStorage.lean) with a reflected lookup and counts the diagonal once.


## First milestone — a triangular solve (§§1.1, 2.7, 3.1)

- **Exact result completed.** [Row-oriented forward substitution](../CslibFrontier/Algorithms/LinearAlgebra/ForwardSubstitution.lean) implements Algorithm 3.1.1 over fields with decidable equality.
  For lower triangular matrices, `forwardSubstituteRows_spec` proves that the overwritten prefix solves the leading system and the suffix retains the original right-hand side.
  `forwardSubstitute_spec` gives uniqueness on success and singularity on failure. Examples cover dimensions zero through two and rejection of a zero pivot before division.
- **Work and storage.** For left-to-right dot products initialized with their first product, `forwardSubstituteCounted_flops` proves `n(n−1)/2` multiplications, as many additions and subtractions combined, and `n` divisions.
  `forwardSubstituteArray_eq` proves the row-major array loop agrees on every prefix, including the counts. Fixed lengths and bounded indices certify accesses. Physical buffer reuse remains open.
- **Relative-error model completed.** [The rounded row loop](../CslibFrontier/Algorithms/LinearAlgebra/ForwardSubstitutionError.lean) satisfies (3.1.1) with the explicit bound `|F| ≤ (n u + 8 (n u)²) |L|` when `n u ≤ 0.01`.
  The proof assumes bounded local errors. Prove the format-specific guarantee by checking representability and the range of every intermediate.
- **Machine implementation.** Give the scalar format, rounding rule, memory layout and word-size constraints, then prove that the encoded program realizes the rounded loop.
  Charge indexing, loads, stores and scalar arithmetic in the Word RAM model and derive a runtime bound separately from the flop count.

## Shared results and direct solvers

- #25446 gives the inverse perturbation estimate using the stated product order in Theorem 2.3.4. For induced norms the sharp finite maximum yields (2.6.7). #25445 separates determinant size from conditioning in (2.6.9).
- The fork proves the Skeel refinement (2.6.12) for #25439 and the conditioning laws P2.6.1–2 for #25442. #25443 attains the minimum in (2.6.6). #25444 differentiates affine solves and bounds the Taylor remainder in (2.6.2) and (2.6.4) for steps below the inverse-norm threshold.
- #25439 bounds perturbations of square solves in compatible norms (§2.6.4). The explicit specialization uses the maximum absolute row sum. #25441 characterizes single-entry changes preserving invertibility (P2.6.4).
- #25440 proves the Oettli–Prager test in §2.6.5, p. 92, on the fork. It constructs perturbations attaining the maximum scaled residual and detects infeasible rows. Computing a certified rounded residual remains open.
- **Register traffic (§1.5.2).** [The two register schedules](../CslibFrontier/Algorithms/LinearAlgebra/VectorTraffic.lean) use n+3 and 2n+2 vector transfers. Model shorter registers separately.
- **Column-major storage (§1.5.3 and P1.5.3).** [The packing permutation](../CslibFrontier/Algorithms/LinearAlgebra/TileLayout.lean) separates consecutive full tiles and verifies both strides. Connect the layout to blocked multiplication.
- **Cache blocking (§1.5.4).** [The continuous optimum](../CslibFrontier/Algorithms/LinearAlgebra/CacheBlocking.lean) corrects (1.5.6) under the capacity constraint (1.5.5). Integer partitions and schedule-specific transfers remain open.
- **Tridiagonal storage (P1.5.1).** [Three passes](../CslibFrontier/Algorithms/LinearAlgebra/TridiagonalGaxpy.lean) compute the same update as a dense tridiagonal matrix with one product and sum per stored entry.
- **Kernels (§§1.1–1.6).** [Dot and saxpy loops](../CslibFrontier/Algorithms/LinearAlgebra/Gaxpy.lean) give exact row and column schedules and scalar counts for Algorithms 1.1.1–4. Algorithms 1.1.5–8 compute the same exact matrix update. The [dot-product query program](../CslibFrontier/Algorithms/Lean/Query/Arith/MatMul.lean) separately charges the final addition. Extend to blocked multiplication.
  Prove equivalence over exact scalars and give separate rounding bounds for each accumulation order.
  For structured, parallel and cache-aware variants, specify the layout and cost model before bounding work, communication or memory transfers.
- **Dense kernel roundoff (§2.7.8).** [Finite bounds](../CslibFrontier/Algorithms/LinearAlgebra/KernelRoundoff.lean) cover saxpy, a rank-one update and dot-product multiplication. The separate update estimate allows nonzero initial outputs. Verify the other loop orders.
- **Dot-product roundoff completed in the relative-error model (§2.7.6).** [The recurrence](../CslibFrontier/Algorithms/LinearAlgebra/DotProductError.lean) satisfies (2.7.11) for `n u ≤ 0.01`. Establish local bounds and range checks separately for each concrete format.
- **Euclidean norm (P2.7.1, P2.7.4).** [Relative bounds](../CslibFrontier/Algorithms/LinearAlgebra/EuclideanNormError.lean) cover the sum of squares and a final rounded square root, including zero input. Prove range guarantees for a scaled implementation.
- **Nearest rounding (P2.7.2).** [The finite binary grid](../CslibFrontier/Algorithms/LinearAlgebra/BinaryRoundoff.lean) gives the normal-range relative bound for either tie choice and a counterexample below the least subnormal. Connect this model to concrete bit patterns and algorithm-specific range guarantees.
- **Checked binary dot product (§2.7.6).** On success, `Binary.checkedDot_error_le` specializes (2.7.11) to precision p with u = 2⁻ᵖ. Establish sufficient input bounds for successful range checks.
- **Sensitivity (§§2.1–2.6).** Connect matrix norms, singular values and subspace distances to perturbation bounds.
  Use a residual and a condition estimate to bound forward error for a nonsingular solve, with an ill-conditioned example showing why residual size alone is insufficient.
- **Exact unpivoted LU (§§3.2.5, 3.2.8).** [Packed elimination](../CslibFrontier/Algorithms/LinearAlgebra/PackedLU.lean) verifies the leading-minor criterion, reconstruction and determinant, with uniqueness even at a zero last pivot. The vector implementation saves the multipliers and updated trailing block at each step.
  On success it uses `(4n³ − 3n² − n)/6` scalar operations. In-place storage, machine time and rounded vector execution remain open.
- **Leading minors (§3.2.5).** The packed prefix verifies (3.2.6) and P3.2.1 through any defined pivot, including a final zero. Pivoted variants require a separate permutation invariant.
- **Gaxpy LU (§3.2.9).** `gaxpyColumns_eq_packedLU` verifies Algorithm 3.2.2 including rejection. Compare the data movement of these two schedules under an explicit memory model.
- **Partial pivoting (§3.4.3).** [Outer-product pivoting](../CslibFrontier/Algorithms/LinearAlgebra/PartialPivot.lean) proves (3.4.3), bounded multipliers and exact arithmetic and comparison counts. [Pivot vectors](../CslibFrontier/Algorithms/LinearAlgebra/PivotVector.lean) replay the returned permutation in both directions. [The growth example](../CslibFrontier/Algorithms/LinearAlgebra/PivotGrowth.lean) attains a final pivot of 2^(n−1) for positive order n. Physical updates and rounding remain open.
  [The pivoted solver](../CslibFrontier/Algorithms/LinearAlgebra/PivotSolve.lean) replays the swaps on b and succeeds exactly for nonsingular matrices over ordered fields.
  [Exact row growth](../CslibFrontier/Algorithms/LinearAlgebra/PivotRowGrowth.lean) bounds the infinity norm of U by 2^(n−1) times the input infinity norm. The computed growth factor in (3.4.8) remains open.
- **Outer-product LU roundoff (§3.3.1).** [Rounded elimination](../CslibFrontier/Algorithms/LinearAlgebra/PackedLUError.lean) satisfies (3.3.2) with coefficient (1+u)^(2(n−1))−1 on success for bounded local errors. P3.3.1 adds one input rounding factor and recovers the proposed coefficient for orders at least two. Concrete conversion, range checks, rectangular extensions and gaxpy rounding remain open.
- **Complete LU solve (§3.3.2).** [Both rounded substitutions after elimination](../CslibFrontier/Algorithms/LinearAlgebra/LUSolveError.lean) give (3.3.14) with an explicit finite remainder for successful runs. Factor growth and concrete precision remain separate.
- **Block LU (§3.2.11).** [Schur update and assembly](../CslibFrontier/Algorithms/LinearAlgebra/BlockLU.lean) give (3.2.9) and the combination step of Algorithm 3.2.3. [Tall panel elimination](../CslibFrontier/Algorithms/LinearAlgebra/BlockLU.lean) implements (3.2.8) with checked pivots. The upper-right block uses independent column solves (§3.1.4). `blockLU_spec` verifies recursive Algorithm 3.2.3 for every positive width, with an exact breakdown criterion. Mere LU existence permits breakdown. Theorem 3.2.1 gives sufficiency and the converse for this algorithm is original. Bound costs and rounding, then compare the nonrecursive schedule.
- **Dense systems (§§3.1–3.6).** [The exact unpivoted solve](../CslibFrontier/Algorithms/LinearAlgebra/LUSolve.lean) verifies (3.2.1) using both triangular solvers. Extend it to pivoted LU.
  Prove the permutation and factorization invariant, characterize pivot failure, and carry growth factors into roundoff bounds before analyzing iterative refinement and parallel LU.
- **Diagonal dominance (§4.1.1).** [Column bounds](../CslibFrontier/Algorithms/LinearAlgebra/ColumnDominance.lean) control pivots and multipliers. [Strict margins](../CslibFrontier/Foundations/LinearAlgebra/Matrix/DominanceMargin.lean) give reciprocal bounds for inverse norms.
- **Symmetric elimination (§4.1.2).** [Unique LDLᵀ factors](../CslibFrontier/Algorithms/LinearAlgebra/SymmetricLDL.lean) follow from packed LU when all proper leading blocks are nonsingular.
  [Gaxpy LDLᵀ](../CslibFrontier/Algorithms/LinearAlgebra/GaxpyLDL.lean) checks divisors only for nonempty tails. [Three-stage solves](../CslibFrontier/Algorithms/LinearAlgebra/LDLTSolve.lean) also check the final pivot.
  [Cached row arithmetic](../CslibFrontier/Algorithms/LinearAlgebra/GaxpyLDLCost.lean) gives the leading n³/3 term and an exact comparison with full LU.
- **Positive quadratic forms (§4.2.1).** [The two-dimensional example](../CslibFrontier/Algorithms/LinearAlgebra/SkewGrowth.lean) corrects the printed last pivot and proves unbounded unpivoted growth on bounded inputs.
  [Full-rank congruence](../CslibFrontier/Foundations/LinearAlgebra/Matrix/PositiveQuadraticForm.lean) and [the spectral criterion](../CslibFrontier/Foundations/LinearAlgebra/Matrix/SymmetricPart.lean) cover nonsymmetric inputs in Theorems 4.2.1–3.
  [The Schur update](../CslibFrontier/Foundations/LinearAlgebra/Matrix/SkewSchur.lean) preserves positivity and gives both updated parts in Theorem 4.2.5.
- **Structured systems (§§4.1–4.8).** [Strictly positive LU pivots](../CslibFrontier/Algorithms/LinearAlgebra/PositiveLU.lean) follow from quadratic positivity. [Cholesky existence and uniqueness](../CslibFrontier/Algorithms/LinearAlgebra/Cholesky.lean) use symmetry as well.
- **Cholesky algorithms (§4.2).** [Gaxpy Cholesky](../CslibFrontier/Algorithms/LinearAlgebra/GaxpyCholesky.lean) preserves the strict upper triangle. [Completion](../CslibFrontier/Algorithms/LinearAlgebra/CholeskySuccess.lean) characterizes positive definiteness on symmetric inputs. [Size bounds](../CslibFrontier/Algorithms/LinearAlgebra/CholeskyNorm.lean) concern the extracted factor.
  [Solving with a supplied factor](../CslibFrontier/Algorithms/LinearAlgebra/LUSolve.lean) shares both triangular solves with packed LU and checks zero pivots.
- **Negative curvature (P4.2.7).** [Stopped Cholesky](../CslibFrontier/Algorithms/LinearAlgebra/CholeskyNegative.lean) returns a negative unit direction when a radicand is strictly negative.
  [Arithmetic queries](../CslibFrontier/Algorithms/LinearAlgebra/GaxpyCholeskyCost.lean) establish the cubic leading term of Algorithm 4.2.1. [Reversal](../CslibFrontier/Algorithms/LinearAlgebra/ReverseCholesky.lean) solves P4.2.2.
  Extend to indefinite and banded systems, block tridiagonal elimination and specialized Vandermonde, Toeplitz, circulant and Poisson solvers with structure-dependent costs.
- **Orthogonal transformations (§§5.1–5.4).** Prove that Householder reflectors and Givens rotations eliminate the requested entries while preserving norms, including the zero-vector case.
  Compose them into QR and use back substitution to prove that the full-column-rank least-squares solver returns the unique minimizer.

## Spectral methods and least squares

- **Dense eigenproblems (§§7.1–7.9, 8.1–8.5, 8.7).** Reuse orthogonal transformations for Hessenberg and symmetric tridiagonal reduction.
  Prove similarity and residual bounds for QR steps, then convergence under explicit shift, separation and starting-vector hypotheses where applicable.
  Treat generalized pencils, structured eigenproblems and pseudospectral sensitivity separately.
- **Singular values (§§2.4–2.5, 8.6).** Connect the mathematical SVD to a bidiagonal reduction and a solver for the bidiagonal problem.
  Prove reconstruction and orthogonality guarantees for rectangular matrices, allowing zero and repeated singular values.
- **General least squares (§§5.5–5.6, 6.1–6.5).** Use the SVD to characterize minimum-norm solutions and distinguish exact rank from a numerical cutoff.
  Extend the optimality proofs to weighted, regularized, constrained and total least squares under their respective existence conditions, then analyze subspace estimates and factor updates.
- **Matrix functions (§§9.1–9.4).** Connect polynomial and rational approximations to matrix functions, starting with an error bound for the exponential computed by scaling and squaring.
  Make spectral domain and branch choices explicit for the sign, square root and logarithm.

## Sparse and structured computation

- **Sparse eigenproblems (§§10.1–10.6).** From matrix-vector products and orthogonalization, prove the Lanczos and Arnoldi projection identities up to breakdown.
  Use them for Ritz residuals, quadrature, partial SVD and restarted methods, tracking loss of orthogonality in finite precision.
- **Large systems (§§11.1–11.6).** Relate sparse storage to elimination fill and stationary iteration costs.
  For conjugate gradients on symmetric positive definite systems, prove energy-norm minimization and a condition-number convergence bound before extending to preconditioning, nonsymmetric Krylov methods and multigrid.
  Bound the gap between recursive and true residuals before certifying a rounded stopping test.
- **Structure and tensors (§§12.1–12.5).** Prove displacement and structured-rank identities and exploit them in linear solvers.
  Fix the index order for Kronecker products and tensor unfoldings, prove contraction algorithms agree with indexed sums, and derive approximation bounds for truncated tensor decompositions under the stated rank assumptions.

## Coverage by dependency

This initial inventory classifies individual results, not whole chapters.
“Missing” means no matching implementation was identified in the initial search.
The mathematical prerequisites can be used independently of the algorithm that consumes them.

| Chapter | Existing result or prerequisite | Open computational result |
| --- | --- | --- |
| 1 | Partial. `WordRAM.Freivalds` includes a modular matrix-vector kernel with a step bound. | Connect dense and sparse arithmetic schedules to their respective layouts and transfer costs. |
| 2 | Formalized prerequisites include Mathlib’s `Matrix.Normed` and `InnerProductSpace.SingularValues` modules. Frontier adds `SingularValueWeyl`, `EuclideanOpNorm` and `PolarDecomposition` in `Foundations/LinearAlgebra/Matrix`. | Derive finite error bounds for each reduction order used by Chapter 1. |
| 3 | Partial. `Cslib.LinearAlgebra.backSubstitute` solves the upper system recursively. The Word RAM implementation treats a finite field. [Row-oriented forward substitution](https://github.com/cslib-community/cslib-frontier/issues/25274) is verified in exact arithmetic. | Bound peak storage and certify a concrete format. Use both orientations in LU. |
| 4 | Partial. `Foundations/LinearAlgebra/Matrix/LDL` gives exact symmetric factorization. `LDLCert.map_eq_of_eq` provides a unit lower factor. `Cslib.LinearAlgebra.isLUOf` checks sparse factors. | Solve from certified factors, then prove the corresponding factorization routines and costs. |
| 5 | Mathlib’s orthogonal reflections are a prerequisite. | Construct stable reflector parameters and apply the triangular solver to QR. |
| 7 | Mathlib’s Rayleigh quotient is a prerequisite. | Use Chapter 5 transformations in Hessenberg reduction and shifted QR. |
| 8 | Mathlib’s Hermitian spectral theorem is formalized. | Certify computed eigenpairs and singular triplets by residuals. |
| 6 | Chapter 8 singular values and Chapter 5 QR are prerequisites. | Derive rank-sensitive least-squares guarantees with explicit cutoffs. |
| 9 | Mathlib’s matrix exponential is a prerequisite. | Certify the approximation and repeated squaring errors separately. |
| 10 | Partial overlap with finite-field `KrylovWiedemann` on repeated matrix-vector products. | Establish real orthogonal recurrences and handle breakdown. |
| 11 | Partial. `ofSparse_sparseMul` relates sparse multiplication to the dense specification. | Combine sparse kernels with energy estimates for conjugate gradients. |
| 12 | Partial. `KroneckerRank` and `KroneckerNorm` supply rank and norm results. | Verify structured application without materializing the full product. |

Hardware-specific benchmark observations without a mathematical or operational model are outside scope.

## Triangular systems beyond the first milestone

- **Variants (§§3.1.2–3, pp. 107–108).** [Reverse row traversal](../CslibFrontier/Algorithms/LinearAlgebra/UpperSolve.lean) agrees with the existing upper solve and verifies the operation count and (3.1.2) under bounded relative errors.
  [Column updates](../CslibFrontier/Algorithms/LinearAlgebra/ColumnSolve.lean) preserve the residual on unsolved rows in Algorithms 3.1.3–4. Their rounding errors remain open.
- **Blocking (§§3.1.4–5, pp. 108–109).** The [block solve](../CslibFrontier/Algorithms/LinearAlgebra/BlockSolve.lean) supports any list of sizes, including a short final block (P3.1.3).
  Its [arithmetic model](../CslibFrontier/Algorithms/LinearAlgebra/BlockSolveCost.lean) distinguishes diagonal solves from trailing updates.
- **Rectangular systems (§3.1.6, pp. 109–110).** [Rectangular solvers](../CslibFrontier/Algorithms/LinearAlgebra/RectangularSolve.lean) handle both triangular orientations with invertible leading blocks. Tall systems check the extra equations. Wide systems accept an arbitrary tail and account for its contribution.
- **Triangular algebra (§3.1.7 and problems, p. 110).** P3.1.4 uses Mathlib triangular closure and [unit triangular inversion](../CslibFrontier/Foundations/LinearAlgebra/Matrix/UnitUpperTriangular.lean) in both orders.
  [A leading solve](../CslibFrontier/Algorithms/LinearAlgebra/UpperKernel.lean) constructs a nonzero kernel vector when only the last pivot vanishes (P3.1.1).
  For P3.1.2 the [finite inverse series](../CslibFrontier/Foundations/LinearAlgebra/Matrix/UnitLowerInverse.lean) comes with a closed form for the Frobenius norm.
- **Products (p. 110).** The [two-factor solver](../CslibFrontier/Algorithms/LinearAlgebra/ShiftedPair.lean) retains the intermediate image for quadratic work (P3.1.5). The [general chain solver](../CslibFrontier/Algorithms/LinearAlgebra/ShiftedChain.lean) handles any positive number p of factors in O(p n²) arithmetic work (P3.1.6).
  For P3.1.7 the [two-sided solver](../CslibFrontier/Algorithms/LinearAlgebra/TwoSidedSolve.lean) solves LXK = B for nonsingular lower triangular factors.
  For singular factors, [column stacking and elimination](../CslibFrontier/Algorithms/LinearAlgebra/VectorizedSolve.lean) finds a solution or proves inconsistency.

## Completion criteria for each direction

Use Mathlib matrices, Euclidean spaces and singular values as the mathematical specifications.
Check the existing [field elimination](../CslibFrontier/Algorithms/LinearAlgebra/FieldElimination.lean), [Hermitian certificates](../CslibFrontier/Algorithms/LinearAlgebra/HermitianLDL.lean) and [matrix multiplication](../CslibFrontier/Algorithms/MatrixMultiplication/) APIs before adding definitions.
Keep general mathematical lemmas suitable for Mathlib and place algorithm implementations and cost proofs with their CSLib clients.

For each result, record the exact source locator, hypotheses, output relation, exceptional cases and quantitative guarantee.
Prove the guarantee for the actual algorithm, including its encoding and resource bounds, and exhibit both a successful input and a boundary case.
For iterative solvers distinguish exact termination, convergence in the limit and the cost of attaining a specified tolerance.
