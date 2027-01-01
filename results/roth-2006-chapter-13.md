# Roth (2006), Chapter 13 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 13, *Graph codes*, printed pp. 395–451.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.014).
The chapter PDF used for this audit has SHA-256
`f0afeefb5e3a2b11a0062ede4358f75ef16ce9646985756ca1a0d06710833c0e`.

All numbered results have Lean routes below except Theorem 13.17, which the book cites without a
proof, and the last part of Theorem 13.26. The examples and most problems remain.

The [Lean registry](../CslibFrontierResults/Entries/RothChapterThirteen.lean) records the main theorems.
Names below are in `Cslib.Code` unless qualified. Topic labels are descriptions, not quotations.

The author's
[second-printing changes](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/changes2007.pdf)
and [later errata](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2025/03/errata.pdf)
do not mention two corrections. The last bound of Lemma 13.20 needs more than one vertex on a side.
In Proposition 13.25 the case of a single iteration returns the received word, so it cannot repair
an erasure; `BipartiteTanner.exists_card_le_and_half_le` is an example.

## Numbered results

| Item · page | Topic | Lean route or remaining work |
|---|---|---|
| Lemma 13.1 · 398 | Bipartite graphs have no odd cycle | Mathlib’s `SimpleGraph.isBipartite_iff_forall_walk_even_length`, for closed walks. |
| Lemma 13.2 · 400 | Laplacians from incidence matrices | `Cslib.ForMathlib.SimpleGraph.orientedIncidence_mul_transpose` and `incMatrix_mul_transpose_eq_degMatrix_add_adjMatrix`. |
| Corollary 13.3 · 400 | Quadratic forms of the Laplacians | `dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset` and `dotProduct_degMatrix_add_adjMatrix_mulVec`. |
| Proposition 13.4 · 401 | Spectrum of a regular graph | `adjMatrix_eigenvalues₀_zero`, `abs_adjMatrix_eigenvalues₀_lt` and `adjMatrix_eigenvalues₀_of_isBipartite`. |
| Corollary 13.5 · 402 | Largest absolute eigenvalue | `isGreatest_abs_adjMatrix_eigenvalues₀`. |
| Lemma 13.6 · 403 | Second eigenvalue of a symmetric matrix | `dotProduct_mulVec_le_eigenvalues₀_one`. |
| Theorem 13.7 · 402 | Edge cuts | `le_card_interedges_compl`. |
| Corollary 13.8 · 404 | Expansion from the eigenvalue | `isExpander_of_le`. |
| Lemma 13.9 · 404 | Mean degree in an expander | `IsExpander.card_interedges_self_le`. |
| Corollary 13.10 · 405 | Mean degree from the eigenvalue | `card_interedges_self_le`. |
| Proposition 13.11 · 405 | Lower bound for diameter at least four | `one_div_sqrt_le_secondEigenvalueRatio`. |
| Theorem 13.12 · 406 | Alon–Boppana bound | `exists_forall_sub_le_secondEigenvalueRatio` and `le_liminf_secondEigenvalueRatio`. |
| Proposition 13.13 · 407 | Spectrum of a binary Cayley graph | `charpoly_adjMatrix_addCayley_zmod_two`. |
| Corollary 13.14 · 407 | Cayley graph of a binary code | `connected_addCayley_columns`, `isRegularOfDegree_addCayley_columns`, `charpoly_adjMatrix_addCayley_columns` and `secondEigenvalueRatio_addCayley_columns`. |
| Theorem 13.15 · 410 | Jacobi’s theorem on four squares | `Cslib.NumberTheory.QuadraticFormsAndFourSquares.jacobi_fourSquareCount`. |
| Corollary 13.16 · 411 | Normalized representations of a prime | `card_oddFirstReps`. |
| Theorem 13.17 · 411 | Lubotzky–Phillips–Sarnak graphs | Remaining. The book gives no proof. |
| Proposition 13.18 · 412 | Rate of a graph code | `two_mul_rate_sub_one_le_rate_graphCode`. |
| Proposition 13.19 · 412 | Distance of a graph code | `le_hammingNorm_of_mem_graphCode_of_isExpander` and `le_hammingNorm_of_mem_graphCode`. |
| Lemma 13.20 · 415 | Edges between two vertex sets | `card_interedges_le_add_sqrt`, `card_interedges_le_mul_add_mul_sqrt` and `two_mul_card_interedges_div_le`. |
| Lemma 13.21 · 415 | Vertices of large degree | `sub_div_le_sqrt_div_of_forall_le`. |
| Lemma 13.22 · 417 | One iteration | `BipartiteTanner.card_wrong_iterativeDecode_le`. |
| Proposition 13.23 · 418 | Iterative decoding | `BipartiteTanner.iterativeDecode_eq`. The number of iterations uses the floor at zero. |
| Proposition 13.24 · 421 | Outer code of a graph code | `BipartiteTanner.outerCode`, `le_rate_outerCode` and `le_hammingNorm_of_mem_outerCode`. |
| Proposition 13.25 · 423 | Errors and erasures | `BipartiteTanner.outerDecode_eq`, with at least three iterations. |
| Theorem 13.26 · 445 | Perron–Frobenius theorem | Partial: parts 1–4 are in `Cslib.LinearAlgebra.PerronFrobenius`. The eigenvalues of largest absolute value in part 5 remain. |
| Proposition 13.27 · 446 | Row sums and the Perron root | `Cslib.LinearAlgebra.PerronFrobenius.perron_frobenius_collatz_wielandt` with the all-one vector. |
| Lemmas 13.28–13.31, 13.33 and Corollary 13.32 · 448–449 | Quadratic residues | Mathlib’s `legendreSym` and `legendreSym.quadratic_reciprocity`. The names were not matched one by one. |
| Theorem 13.34 · 449 | Primes in arithmetic progressions | `Cslib.ForMathlib.Nat.tendsto_card_prime_modEq_div_integral_one_div_log`. |

## Worked examples and main text

| Item · page | Lean route or remaining work |
|---|---|
| Examples 13.1–13.11 · 396–425 | Remaining. |
| Figure 13.3 · 414 | `BipartiteTanner.iterativeDecode`. |
| Figure 13.5 · 423 | `BipartiteTanner.outerDecode`. |

## Problems

| Problem · page | Status | Lean route or remaining work |
|---|---|---|
| 13.5 · 426 | Covered | As Lemma 13.1. |
| 13.14 · 429 | Partial | `abs_adjMatrix_eigenvalues₀_le`. The other parts remain. |
| 13.20 · 433 | Partial | `abs_expect_mul_walkLeft_sub_le`, for part 1. |
| 13.29 · 437 | Covered | `charpoly_adjMatrix_addCayley`. |
| The other problems · 426–444 | Remaining |  |

The notes on pp. 445–451 are outside this audit apart from the numbered results.
