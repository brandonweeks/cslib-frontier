<a id="golubvanloan2013"></a>
## golubvanloan2013

Gene H. Golub and Charles F. Van Loan.
*Matrix Computations*, fourth edition, Johns Hopkins University Press, 2013 (bibliography key `GolubVanLoan2013`).
The [PDF](https://www.ee.iitb.ac.in/~belur/uplod/golub-van-loan-matrix-computations-2012-edition-4th.pdf) gives 2013 on the copyright page and July 2012 in the preface.
The [roadmap](../../roadmap/matrix-computations.md) follows the printed section numbers.
In §3.1.1, Algorithm 3.1.1 overwrites the right-hand side and assumes a nonsingular lower triangular matrix.
Equation (3.1.1) gives a first-order componentwise backward error bound and refers to Higham for its proof.

On printed p. 106 (PDF page 130), the authors state “this algorithm overwrites b with the solution to Lx = b. L is assumed to be nonsingular.”
The inputs are real.
Row one uses only division.
Each subsequent row takes a dot product against the solved prefix, subtracts it once and divides by the diagonal.
The text counts n² flops without fixing the association of the dot product.
For a prefix of length k > 0, initializing with the first product charges k multiplications and k − 1 additions.
Table 1.1.2 on printed p. 12 lists 2k flops for a dot product.
First-product initialization instead gives 2k − 1.
Under the definition in §1.1.15, the row subtraction adds one flop and the diagonal division adds another.
The arithmetic query model extends ArithQuery with a single division query.
Both implementations require only zero and decidable equality to build their queries.
FreeM.cost counts queries independently of oracle answers on every prefix with nonzero pivots.
The row-major refinement verifies bounded accesses without asserting physical buffer reuse or machine runtime.
An empty solve, a zero-pivot failure result and generalization to exact fields are extensions.
Neither the exact recurrence nor the count establishes the rounded guarantee.

Section 2.7.6, printed pp. 98–99, gives the standard dot product (2.7.8) and its relative-error recurrence (2.7.9).
The authors use “the convention that ε₁ = 0” because the first product is stored directly.
Lemma 2.7.1 on p. 99 bounds the deviation of a product of n perturbed unit factors by 1.01 n u for n u ≤ 0.01.
Equation (2.7.11) applies this to the sum of absolute products.
The Lean proof uses Mathlib’s exponential bound and its quadratic remainder.

Section 2.7.3, printed p. 96, equation (2.7.6), models each arithmetic result by a relative perturbation bounded by unit roundoff.
For (3.1.1) we use (2.7.9) for the prefix and separate perturbations for subtraction and division.
Row one uses division alone.
The explicit remainder 8(n u)² under n u ≤ 0.01 is an original estimate.
The model leaves the concrete arithmetic format and the exclusion of exceptional operations to a separate refinement.

Section 2.7.8, printed p. 100, equations (2.7.17)–(2.7.19), treats saxpy, rank-one updates and matrix multiplication.
Algorithm 1.1.2 (p. 4) updates the vector, and Algorithm 1.1.6 (p. 10) adds a product to the output matrix.
Equation (2.7.19) covers the product AB alone.
For Algorithm 1.1.6 the additional update bound charges the final rounded addition and propagates the product error through it.
With inner dimension r, the original finite estimate uses r u + (r u)² for r u ≤ 0.01.
The two update bounds charge a separate product and addition, yielding a quadratic term u² times the absolute product.
Each dot product stores its first multiplication directly, so only later summands have an addition-error hypothesis.

Section 3.1.6, pp. 109–110, gives the lower triangular rectangular cases without a numbered algorithm.
For a tall system the lower rows must agree with the candidate from the nonsingular leading block.
In the wide case the trailing columns vanish and the authors allow an arbitrary tail.
Applying forward substitution here also requires a nonsingular leading block.
Otherwise a zero leading block and a nonzero right-hand side can make the system inconsistent.
The upper triangular cases are left to the reader on p. 110.
In the tall case the additional rows vanish, so the corresponding right-hand side entries must be zero.
In the wide case subtract the image of the chosen tail before applying back substitution.

Problems P2.7.1 and P2.7.4 on printed p. 102 concern the self dot product and the Euclidean norm.
The first asks for relative error with leading term n u, using the summation (2.7.8) on p. 98.
The second assumes a square root with local relative error at most the unit roundoff.
With n u ≤ 0.01, the original finite estimate ρ = n u + (n u)² bounds the self dot product’s relative error even for zero input.
Rationalizing the square-root difference gives a relative norm bound u + (1 + u)ρ/(1 + √(1 − ρ)).
These bounds require the local error model throughout the computation.

Section 3.2.5, printed p. 114, Theorem 3.2.1 assumes nonsingularity of the leading blocks of sizes 1 through n−1.
It adds nonsingularity of the full matrix for uniqueness and the determinant conclusion.
Section 3.2.8, printed p. 116, Algorithm 3.2.1 divides the entries strictly below the pivot and updates the trailing matrix by an outer product.
The packed output stores the strict lower multipliers and the upper factor with its diagonal.
The last pivot may vanish because its column has no entries left to divide.
The work estimate on p. 116 is the leading term 2n³/3.
With k entries below the pivot, the materialized schedule divides k entries once and then performs k² multiplications and k² subtractions.
Summing those costs gives the original finite formula (4n³ − 3n² − n)/6 on success.
This model excludes indexing, copying and allocation, and supplies no machine time bound.
The exact field extension checks intermediate pivots and extends uniqueness and the determinant formula to a singular final pivot.

The two triangular systems in equation (3.2.1), printed p. 111, reduce a square solve to the lower and upper factors.
The checked procedure first runs unpivoted elimination, so nonsingularity of the whole matrix alone does not ensure success.
It checks each upper pivot before dividing and reports failure for a singular final factor.

Section 3.1.2, printed p. 107, Algorithm 3.1.2, starts with the last division and overwrites the right-hand side in descending row order.
Simultaneous reversal of the indices accumulates each suffix dot product from the last column down.
This is a choice of evaluation order.
Equation (3.1.2) has the same first-order term as (3.1.1).
The explicit remainder follows by reversing both indices of the lower solve perturbation.

Problem P2.7.2, printed p. 102, asks for the nearest-rounding estimate (2.7.4) of §2.7.3, p. 96.
Equation (2.7.5) specifies half the gap above one.
For p significant binary bits this gives 2^(−p).
We require zero or a magnitude within a finite normal binade and allow either nearest value for ties.
An original underflow example shows why the estimate cannot cover every real input in a finite format.
The mathematical grid uses Lean’s binary format parameters and does not assert equivalence to bit-level operations.

The checked binary dot product combines (2.7.4), p. 96, with (2.7.9) and (2.7.11), pp. 98–99.
The range guard and failure result are original.
Each exact product and subsequent sum of rounded operands must be zero or within the normal range.
Ties use a fixed nearest selection.

Problem P3.2.1, printed p. 120, requests verification of (3.2.6) in the proof of Theorem 3.2.1 on p. 114.
The leading block through pivot k undergoes k−1 elimination steps, since its final column has no tail.
The packed prefix agrees with every larger successful factorization.
The example on p. 114 succeeds through the second diagonal entry but cannot use it as a divisor.

Algorithm 3.2.2, §3.2.9, p. 117, constructs LU by columns with a triangular solve and a trailing matrix-vector update.
The Lean loop packs the two factors, so the zero initial matrix represents an implicit unit diagonal for the lower factor.
An empty prefix unifies the first column with the other steps.
Rejecting a zero divisor before scaling a nonempty tail extends the algorithm to arbitrary matrices.
Equality of the two algorithms on failure is an original strengthening.

Section 3.2.11, printed pp. 118–119, obtains (3.2.9) by solving the leading panel and the upper right block.
The assembly step of Algorithm 3.2.3 assumes these equations and factors of the trailing Schur complement.
The leading block must be invertible for the inverse formula, even when the whole input has LU factors.
The Lean statements do not assume that the trailing matrix is invertible.

Section 3.2.10, printed p. 118, gives the rectangular elimination loop (3.2.8) for a tall input.
The square top block is independent of the extra rows, so the Lean algorithm finishes it first.
The extra rows then use each stored pivot row to scale a column and update the trailing rectangle.
This preserves exact arithmetic but changes the schedule and makes no claim about storage or costs.

Section 3.1.4, printed p. 108, reduces a lower triangular system with several right-hand sides to independent column solves.
The case of zero right-hand sides succeeds even for a singular coefficient matrix.
Algorithm 3.2.3 on p. 119 uses this operation to compute the upper-right block.
The level-3 block update in (3.1.4) on p. 109 remains separate.

Algorithm 3.2.3, printed p. 119, states the existence of LU factors as an input condition.
For the specified unpivoted implementation this alone does not exclude a zero divisor.
For example, the two-by-two zero matrix factors as identity times zero but fails at width one.
The checked procedure instead characterizes success exactly by the proper leading minors, using Theorem 3.2.1 on p. 114.
The leading-minor identity for the recursive Schur update is an auxiliary derivation by block determinants.

Algorithms 1.1.1–1.1.2 in §1.1.5, printed p. 4, compute a dot product starting at zero and a saxpy update.
Algorithms 1.1.3–1.1.4 in §1.1.6, p. 5, interchange the loops of the matrix-vector update.
The row loop starts the dot product at the current output entry.
The column loop performs a saxpy per column, using commutativity to reverse the scalar factors.
These counts include addition into zero in Algorithm 1.1.1, unlike the direct first product stored in (2.7.9).

Algorithms 1.1.5–1.1.8 in §§1.1.11–14, printed pp. 8, 10 and 11, update a matrix by a product.
The ijk loop starts at the original entry and adds products from left to right.
For the dot-product variant, the existing schoolbook query program uses right-associated sums and a separate final addition.
The saxpy loop updates a column at a time and the outer-product loop updates the whole output per inner index.
These schedules have different intermediate states and may round differently.

Section 1.5.2, printed p. 45, assumes one register can hold an entire vector.
The gaxpy loads both vectors and each matrix column, then stores one vector.
The rank-one update loads both vectors and loads and stores each matrix column.
The ratio tends to two and the exact difference at positive dimension is n−1 transfers.

Section 1.5.4, printed pp. 47–48, models three resident tiles for the update in (1.5.4).
Equation (1.5.5) bounds their total area by the cache capacity of M scalars.
The displayed (1.5.6) on p. 48 gives approximately √(n²/(3M)) subdivisions per axis.
Taking that expression literally gives total area 9M.
Our original correction n/√(M/3) follows from the sharp continuous work bound and agrees with the adjacent one-third allocation.
The bound also applies to the measured scalar counts of an integer ijk update, with no claim that an integer partition attains equality.

Problem P1.5.3, printed p. 48, asks for contiguous blocks with column-major order inside each block.
The implementation also chooses column-major order among blocks, which the exercise leaves unspecified.
The stride comparison in §1.5.3, pp. 45–46, concerns addresses and does not imply a fixed timing penalty.

Problem P1.5.1, printed p. 48, stores a tridiagonal matrix in three vectors.
The upper vector begins at the book’s second column and the lower vector begins at its second row.
The implementation updates the diagonal first, then the upper and lower terms.

P1.1.4, §1.1, printed p. 13, compares two associations of a real triple product.
Using Algorithm 1.1.5 with zero accumulators as in Table 1.1.2 (p. 12), the costs are 2mp(n+q) and 2nq(m+p).
The product comparison remains valid when dimensions vanish.
The interval recurrence minimizes multiplication count, hence also the doubled accumulator cost.
The schoolbook query implementation saves one addition per nonempty dot, so the same recurrence need not minimize its total query count.

P1.1.5, §1.1, printed p. 13, asks for a complex square matrix product using three real products.
CSLib's complexMulGauss computes CE, DF and (C+D)(E+F), in that order.
Distributivity suffices even though real matrices need not commute.
The existing complexMulGauss_cost theorem prices three multiplications and five additions or subtractions at the matrix level.

P1.1.6, §1.1, printed p. 14, contracts three indices.
The repeated F shares indices with E and then H, while the first occurrence of G has reversed indices.
Right-to-left contraction preserves the scalar factor order and costs at most 6n³ arithmetic queries.

P1.1.1, §1.1, printed p. 13, asks for the first column of a product of scalar shifts.
The generalization starts with any basis vector and applies the factors from right to left.
Only diagonal entries are shifted, so the additional subtraction per row replaces the addition saved by starting each dot with its first product.
The exact arithmetic query count is our analysis.

P1.1.3, §1.1, printed p. 13, asks for quadratic work to raise an outer product to a power.
At exponent zero the program returns the identity without arithmetic queries.
For k ≥ 1, the identity (xyᵀ)ᵏ = x((yᵀx)ᵏ⁻¹y)ᵀ reduces the problem to one scalar power.
Our binary schedule charges three multiplications per bit of k−1, with zero bits for zero.
It also charges n² + 2n multiplications and max(n−1, 0) additions for the dot product, scaling and output.
Thus n² bits suffice as a condition for a 7n² arithmetic bound, which holds eventually for any fixed exponent.
This query model excludes digit extraction, storage and finite-precision effects.

Algorithm 1.2.1, §1.2, printed p. 16, updates the upper triangle of C by the product AB.
For each entry the ordered dot visits i through j, inclusive, and below the diagonal this interval is empty.
Only A and B need to be upper triangular for equality to C + AB.
The arithmetic count in §1.2.4 includes each addition to the accumulator.
The query implementation tabulates the full matrix and makes no physical in-place update claim.

Algorithm 1.2.2 and (1.2.1), §1.2.5, printed pp. 17–18, use p+q+1 storage slots per column.
In zero-based indices the first row is max(0,j−q) and its storage slot is max(0,q−j).
The end is exclusive at min(n,j+p+1).
The sum of these segment lengths determines the exact count, while the full rectangular storage size gives an upper bound.
P1.2.4 (p. 21) allows m rows and n columns, so the upper endpoint becomes min(m,j+p+1) with n storage columns.
When the starting row lies past the last output row the segment length is zero by truncated subtraction.

P3.1.1, §3.1, printed p. 110, asks for a nonzero null vector when the last upper triangular pivot alone vanishes.
Setting the last component to −1 leaves a leading triangular solve with the last column as right-hand side.
The exact field proof assumes decidable equality for the checked solve.
The operation count excludes the constant −1 and is our analysis.

Algorithms 3.1.3 and 3.1.4, printed pp. 107–108, divide each pivot residual before updating the unsolved entries of the right-hand side using the pivot column.
The last iteration in traversal order has an empty update, covering the separate final division in the text.
The checked procedures reject zero pivots and handle empty systems.
A functional vector models overwrite semantics, so the counts are for the mathematical schedule and do not bound runtime or recomputation.

P3.1.2, §3.1, printed p. 110, asks for the inverse series and a Frobenius norm.
The strict lower triangular hypothesis on N is expressed by strict upper triangularity of its transpose.
With ones below the diagonal the inverse has entries 2^(d−1) at positive distance d below the diagonal.
Our closed form for the squared norm is (4^n + 6n − 1)/9, equal to zero at order zero and one at order one.

P3.1.7, §3.1, printed p. 110, asks for a solution of LXK = B with both factors lower triangular.
Solvability for every right-hand side requires nonsingular factors.
Taking L zero and B nonzero already rules out a solution.
Conversely, L equal to the identity and K and B both zero allow every candidate solution.
The checked solver rejects both singular cases.
It solves LY = B by columns and XK = Y by transposing and reversing both indices.
In dimension zero both factors have determinant one and the empty solution is unique.

P3.1.5, §3.1, printed p. 110, asks for quadratic work to solve a shifted product of two upper triangular matrices.
The recursion keeps both the solution tail and its image under the trailing block of the second factor.
It reuses the contraction of the first row of T with the solution tail when computing the new image entry.
With k solved entries, two zero-initialized dot products cost 4k operations and the scalar combinations cost eight more.
Both shifted solvers process the trailing system first and propagate failure on a zero shifted pivot.
The operation formulas concern successful solves.
The resulting 2n² + 6n count is our analysis of the arithmetic schedule.

P3.1.6, §3.1, printed p. 110, generalizes the shifted pair to p upper triangular factors in the specified order.
Each row expresses the new component of every suffix image as an affine function of the new unknown.
Passing right to left computes the coefficients, then solving one scalar equation gives the argument for all those functions.
With k solved entries each factor uses a length-k dot product, two multiplications and one addition for its coefficients, and a multiply and add for evaluation.
Two subtractions and one division per row give the remaining cost, even for the empty product.
The specialized pair solver saves operations by leaving out redundant affine evaluations.

Equations (3.1.3)–(3.1.4), printed pp. 108–109, eliminate one diagonal block at a time.
The list of block sizes allows unequal widths as requested in P3.1.3 on printed p. 110.
The functional solve uses an exact matrix residual for all remaining rows.
Separately we price the subtraction update as one multiplication and one subtraction per contracted term, as for the counted accumulating kernel.
This convention makes the approximate fraction in §3.1.5 exact for equal positive widths and a positive number of right-hand sides.
For unequal widths our lower bound is one minus the largest allowed width divided by the order.
The fraction is defined as zero for zero work.

P3.1.4 refers to the four closure properties in §3.1.7 on printed p. 110.
Mathlib supplies BlockTriangular.mul and blockTriangular_inv_of_blockTriangular for the ordinary cases, with invertibility for inversion.
The existing IsUnitUpperTriangular.mul handles products with unit diagonal.
For standard matrix inversion the determinant is one, and the product with the inverse determines its diagonal.
The dual order gives the corresponding lower triangular statements used in lu_unique.

The column stacking rule in (1.3.6), §1.3.7, printed p. 28, gives a general fallback for P3.1.7, printed p. 110.
The printed dimensions of X are n₁ by m₂, but the product CXBᵀ requires n₂ rows and n₁ columns.
The formal statement uses the dimensions forced by multiplication.
Mathlib uses paired indices.
The finite equivalence flattens each pair with the row varying fastest.
The solver applies field elimination to the Kronecker product of the transposed right factor and the left factor.
This application is our extension for consistent singular inputs and also detects inconsistency.

Equation (1.2.2), printed p. 18, packs the lower triangle by columns, starting each column on the diagonal.
With zero-based row i and column j the position is nj+i−j(j+1)/2 for i≥j.
Algorithm 1.2.3, printed p. 19, reads the reflected entry strictly above the diagonal.
The existing column loop uses a single lookup view to implement the two adjacent row ranges and counts the diagonal once.
The arithmetic count excludes packing, slot arithmetic and data movement.

P1.2.5, printed p. 21, stores the real part on and below the diagonal and the imaginary part above.
The Hermitian condition forces every diagonal imaginary entry to vanish.
Each row uses four real dot products, one subtraction for the real component and one addition for the imaginary component.
Our schedule also charges one subtraction from zero per reflected imaginary entry.

P1.2.6, §1.2, printed p. 21, requires the symmetric storage scheme (1.2.2) on p. 18 for both A and XᵀAX.
Our schedule stores AX once as an n by p array and forms only the lower triangle of the result.
Each of the np intermediate entries and p(p+1)/2 output slots uses a length-n dot product initialized at zero.
The resulting count excludes packing, indexing and copies.

P1.2.7 and P1.2.8, §1.2, printed p. 21, specify two matrix-vector updates from n coefficients.
In P1.2.7 the zero-based coefficient index is the absolute difference of row and column indices.
In P1.2.8 the zero-based index is (i+j+1) mod n because both input indices shift by one.
Reversing the columns of Mathlib’s circulant gives exactly that offset.
The empty case performs no lookups.

P1.2.10 on printed p. 21 asks for factors of the change in the kth power under a rank-one update, with k ≤ n in the exercise.
With B = A + uvᵀ, the columns are successive powers of B applied to u and powers of Aᵀ applied to v in reverse order.
Telescoping proves the identity without assuming that A and B commute.
The construction and weighted query count are original and extend to arbitrary natural exponents over commutative rings.
The count excludes storage, column reversal and forming the product of the factors.

P1.2.9, §1.2, printed p. 21, asks for symmetric band storage and its matrix-vector update.
For 0 ≤ d ≤ p, slot d of column j holds the entry in row j+d of that column.
The clipped column loop reads upper entries by reflection without allocating a second band.
Each active off-diagonal slot contributes twice and each diagonal slot contributes once.

Theorem 3.3.1 in §3.3.1, printed p. 122 (PDF page 146), gives (3.3.1)–(3.3.2) for Algorithm 3.2.1 with floating inputs and no pivot breakdown.
Each column multiplier is rounded once and reused in the trailing update.
Each trailing entry incurs separate product and subtraction errors.
The Lean recurrence assumes bounded relative errors for these active operations and treats the supplied input as exact.
It accepts a zero final pivot because there is no division in that column.
The finite coefficient (1+u)^(2(n−1))−1 and its quadratic majorant are original refinements.
The proof covers neither initial conversion nor overflow and underflow in a fixed format.

Theorem 3.3.2 in §3.3.2, printed p. 124 (PDF page 148), combines elimination and both triangular substitutions in (3.3.14).
The loop checks the computed diagonal before back substitution.
For t = 2(n−1)u, write q = t + t² and s = nu + 8(nu)² for the two finite error bounds.
The input coefficient is q and the absolute factor product coefficient is q + 2s + s².
These original finite estimates require t and nu at most 0.01 and retain the product of the two triangular solve perturbations.
For positive order their leading coefficients are bounded by the stated 2n and 4n respectively.

P3.3.2(a), printed p. 125, asks for the work to compute the infinity norm of the product of absolute factors.
The two triangular passes use the upper diagonal as summation seeds and the implicit lower diagonal to avoid multiplying by one.
A maximum over the nonnegative row sums gives the induced infinity norm.
The query count omits absolute values and comparisons.
For P3.3.2(b), dot-product multiplication gives the stronger factor 1 + nu + (nu)² under nu ≤ 0.01.
That estimate concerns the explicitly formed product.

P3.3.1, §3.3, printed p. 125 (PDF page 149), asks to account for rounding the input in (3.3.2).
Our componentwise relative input bound contributes one additional factor of 1+u.
For n ≥ 2 the exponent 2(n−1)+1 is at most 3(n−1), giving the requested leading coefficient.
For t = 3(n−1)u ≤ 0.01 the finite coefficient is bounded by t + t².
At order one the model permits replacing 1 by 1+u with no subsequent arithmetic error.
The resulting residual u rules out the proposed zero first-order term in this case.

Algorithm 3.4.1 and (3.4.3), §3.4.3, printed p. 128 (PDF page 152), specify outer-product LU with partial pivoting.
A counted left-to-right search selects the first maximum magnitude.
A zero pivot skips arithmetic on that column.
The permutation maps each output row to its source row.
Later swaps permute the previously stored multipliers, so unpacking gives PA = LU even when the matrix is singular.
The recurrence returns the permutation directly in place of an explicit pivot vector.
The singleton search makes no comparisons.
Counts exclude absolute values, zero tests, memory operations and index calculations.

Section 3.4.1, printed p. 126 (PDF page 150), applies successive swaps in increasing order for P and decreasing order for its transpose.
Algorithm 3.4.1 on p. 128 stores only n−1 pivots.
Our encoding reconstructs the active suffix swaps from the final gather permutation and works for vectors of arbitrary elements.

Section 3.4.5, printed p. 131 (PDF page 155), gives an exponential final pivot example after (3.4.9).
First-maximum selection keeps the diagonal pivot when all active magnitudes tie.
Elimination doubles the constant final column in the trailing block.
For order n+1 the last pivot is therefore 2^n, including 8 in the printed example.
This establishes an exact entry value and leaves the general normalized growth bound open.

Section 3.4.3, printed p. 129 (PDF page 153), solves Ly = Pb and Ux = y after Algorithm 3.4.1.
We apply the reconstructed swaps to b and share the triangular solver with unpivoted LU.
The first example has one-based pivots [3, 3], represented by [2, 2] in the test.
The exact ordered-field result rejects singular inputs and leaves the separate three-digit example open.

The computed upper-factor norm in (3.4.7), §3.4.5, printed p. 130, motivates an original exact bound.
At each step the multiplier magnitude is at most one, so absolute row sums at most double.
This gives a bound of 2^i times the largest input row sum for zero-based row i of the upper factor.
Equation (3.4.8) instead tracks the largest computed intermediate entry relative to the input infinity norm.
The rounded bounds in (3.4.7)–(3.4.9) remain open.

In the example after Corollary 4.2.4, §4.2.1, printed p. 161 (PDF page 185), the displayed lower-right entry of U is 1 + m²/ε.
Multiplying the displayed factors gives 1 in the lower-right corner, whereas ε occupies that position in the input.
The exact algorithm gives ε + m²/ε as the final pivot.
The case ε = 2 and m = 1 witnesses the discrepancy.
With m = 1 and ε = 1/(M + 1) for M ≥ 0, all input magnitudes are at most one while the multiplier magnitude and final pivot both exceed M.

Section 4.2.1, printed p. 160 (PDF page 184), uses positivity of the quadratic form on nonzero vectors without requiring symmetry.
Theorem 4.2.1 assumes full column rank in the congruence.
Corollary 4.2.2 selects principal submatrices in increasing index order.
An injective selection suffices, and the algebraic proofs extend to fields with a partial order.
Theorem 4.2.3 uses the symmetric part (A + Aᵀ)/2 over the reals.
The identity preserving quadratic evaluation also serves the Gaussian probe-set argument in FineExploration.

Corollary 4.2.4, §4.2.1, printed p. 161, derives positive pivots by congruence with the inverse transpose of the unit lower factor.
The principal restrictions ensure the packed algorithm succeeds even without symmetry.
Theorem 4.2.7, §4.2.3, printed p. 163 (PDF page 187), requires a symmetric positive definite real matrix.
The proof scales each column of the unit lower LDLᵀ factor by the square root of its corresponding pivot.
Our uniqueness proof reverses that scaling and invokes uniqueness of unit lower and upper factors.

Theorem 4.2.5 in §4.2.2, printed pp. 161–162 (PDF pages 185–186), gives the one-step block factorization (4.2.1).
Equations (4.2.2) and (4.2.3) specify the updated symmetric and skew-symmetric parts.
In (4.2.4) the symmetric correction subtracts the square from v and adds the square from w, each divided by the pivot.
The leading block uses a singleton index, allowing the trailing index type to be empty.

Immediately after Theorem 4.2.7, printed p. 163, the authors solve Gy = b and then Gᵀx = y by substitution.
The exact solver accepts any lower triangular factor over a field and rejects a zero diagonal entry.
The shared triangular pair routine handles the non-unit lower factor here and the unit lower factor in packed LU.

Equation (4.2.9) on printed p. 164 gives the whole column identity before the update restricts to the active suffix.
Algorithm 4.2.1, §4.2.5, printed p. 164 (PDF page 188), overwrites the lower triangle one column at a time.
The exact real model checks the active radicand before division and preserves every untouched entry.
The bounds in §4.2.6, printed p. 165, apply to the lower factor extracted from the returned matrix.
Its squared row norms equal the diagonal entries of the input.
The spectral norm identity follows from the L2 operator norm of the factor times its transpose.
The subsequent rounding-error and completion estimates remain open.

The converse at the start of §4.2.6, printed pp. 164–165, assumes a symmetric input.
Successful exact updates determine the lower triangle of the product, and symmetry gives the remaining entries.
Changing only the strict upper triangle can destroy symmetry without affecting the checks.

The leading n³/3 count after Algorithm 4.2.1 on printed p. 164 follows from an exact weighted count.
Each active row subtracts one product per previous column, followed by one division per row and a single shared square root per column.
This uses the incremental updates above the algorithm and counts scalar queries on successful runs.
P4.2.2 on printed p. 173 (PDF page 197) asks for an upper factor with the transpose on the right.
Reversing both axes changes lower to upper triangularity and preserves the order of multiplication.

Theorem 4.1.3, §4.1.2, printed p. 157 (PDF page 181), assumes symmetry and nonsingular leading blocks of orders one through n−1.
The symmetric upper triangular product of the upper factor and inverse transpose of the unit lower factor is diagonal.
The exact packed LU output therefore supplies both factors, including when the last pivot vanishes.

P4.2.7, printed p. 174 (PDF page 198), requests a unit direction of negative curvature upon encountering a negative radicand.
The exact recurrence retains the rejected column index and buffer.
A transposed solve against the corresponding basis vector gives a direction which is normalized in Euclidean norm.
The zero-radicand branch makes no strict negativity claim.

Section 4.1.2, printed p. 157, follows Theorem 4.1.3 with a unit lower solve, diagonal division and a transposed solve.
The diagonal check includes the last pivot even though factorization can finish with that pivot zero.
Algorithm 4.1.1, printed p. 158 (PDF page 182), writes the diagonal and strict lower entries one column at a time.
The printed assumption of LU existence alone permits the order-two zero matrix, which factors as identity times zero but would divide zero by zero in column one.
The checked schedule uses the proper leading minor condition from Theorem 4.1.3 and guards every required divisor.
It preserves the original upper triangle.

Section 4.1.1, printed p. 155 (PDF page 179), allows weak diagonal dominance in Theorem 4.1.1 and requires nonsingularity.
The elimination step in (4.1.2) preserves column dominance and does not increase the absolute sum of each remaining column.
For P4.1.3, printed pp. 158–159, this bounds each pivot magnitude by twice the original diagonal magnitude.
The absolute column sums of the unit lower factor are at most two.
The symmetric matrix with rows (1, 1) and (1, −1) attains both constants.
Theorem 4.1.2 and (4.1.3), printed p. 156, bound the induced inverse one-norm using the minimum column margin.
P4.1.2 on printed p. 158 uses row margins and the induced infinity norm.
The proofs first allow a uniform positive lower bound and take a minimum only for a nonempty index set.

For Algorithm 4.1.1 on printed p. 158, reusing the scaled row across the diagonal and column tail gives the leading n³/3 arithmetic count.
Each previous column contributes one multiplication to that row, and every strict lower entry in the active column uses one division.
The recurrence rejects an intermediate zero pivot even on symmetric singular inputs admitting an LU factorization.
The converse success criterion uses reconstruction from the returned entries and the checked LU criterion.

Equation (2.6.13) and the Oettli–Prager formula in §2.6.5, printed p. 92, prescribe independent entrywise perturbation budgets.
The construction distributes each signed residual across its row and the corresponding right-hand side using the same signed ratio.
A satisfied zero-scale row contributes zero to the maximum.
An unsatisfied one makes every finite perturbation budget infeasible.
The proof extends to rectangular real systems and states the maximum for a nonempty set of rows.

P2.6.4 on printed p. 92 follows from the determinant formula for a rank-one update.
The result extends to fields and exhibits a singularizing increment when the transposed inverse entry is nonzero.

Lemma 2.6.1 and Theorem 2.6.2 in §2.6.4, printed pp. 89–90, give finite solution and error bounds.
The proof uses compatibility of the vector and matrix norms and derives injectivity from the strict smallness condition.
Multiplying through by the original solution norm in (2.6.10) also covers homogeneous systems.

Theorem 2.6.3 and (2.6.12) in §2.6.5, printed p. 91, use entrywise bounds on both data perturbations.
The smallness clause prints an undefined δ where the proof applies Lemma 2.6.1 with ε as the common tolerance.
The formal statement uses ε consistently and retains the ordinary infinity condition number in the denominator.

P2.6.1–2 on printed p. 92 concern the product of the norms of a matrix and its inverse.
The condition number interpretation requires a unit, even though the product inequality also holds for the totalized inverse.

For (2.6.6) in §2.6.2 on printed p. 88, the inverse attains its operator norm on the unit sphere.
A norming functional at the image of a maximizing vector constructs a rank-one perturbation attaining the minimum.
The proof includes all induced real p-norms in positive finite dimension.

Equations (2.6.2) and (2.6.4) on printed p. 87 use the relative perturbations defined on printed p. 88.
For affine changes with parameter t and matrix direction F, put q = |t| ‖F‖ ‖A⁻¹‖ and require this quantity to be below one.
The finite bounds divide both printed linear terms by the positive gap (1 − q).
The Taylor remainder is at most q |t| times the derivative norm divided by the positive gap (1 − q).
P2.6.5 on printed p. 92 uses inverse differentiation specialized to one entry instead of the suggested Sherman–Morrison argument.

Lemma 2.3.3 and Theorem 2.3.4 in §2.3.4, printed pp. 74–75, give Neumann series and inverse perturbation bounds.
The proof uses A(I + A⁻¹E) to preserve the stated product order and sign.
The printed proof instead changes the product order and negates the perturbation.
These changes need not preserve the hypothesis or the factorization.

For (2.6.7) on printed p. 88 the formal result uses an induced operator norm.
The printed generality needs qualification because rescaling a matrix norm preserves the normalized sensitivity while scaling the condition number quadratically.
For perturbation radius t below the singularity threshold the attained inverse change is t ‖A⁻¹‖² divided by (1 − t ‖A⁻¹‖).
The proof uses the same maximizing vector and norming functional as (2.6.6).

Equation (2.6.9) and the following examples in §2.6.3 on printed p. 89 contrast determinant with conditioning.
The triangular inverse follows by transposing the inverse used in P3.1.2.
The scaled identity has condition one for every algebra norm normalized at the identity.
