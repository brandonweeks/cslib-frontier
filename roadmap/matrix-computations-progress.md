# Matrix Computations progress

This worker is preserving the integration snapshot on the brandonweeks fork.
As of 2027-01-01 05:49 UTC, #25465 is the final authorized PR. No further PRs will be opened.
The textbook project is incomplete.

## Upstream

| PR | Scope | Status |
| --- | --- | --- |
| [#25276](https://github.com/cslib-community/cslib-frontier/pull/25276) | Roadmap and bibliography | Merged at `908a566593` |
| [#25277](https://github.com/cslib-community/cslib-frontier/pull/25277) | Algorithm 3.1.1 over a field, including the singularity check | Merged at `0a42b3df1b` |
| [#25320](https://github.com/cslib-community/cslib-frontier/pull/25320) | Left-to-right dot product under bounded relative errors | Merged at `5f613e8aa8` |
| [#25373](https://github.com/cslib-community/cslib-frontier/pull/25373) | Packed LU and its exact success criterion | Restacked over current main at `58b3b441ac`; source checks, Lean build, affected lint, Guide and manual PDFs passed; fresh whole review required |
| [#25387](https://github.com/cslib-community/cslib-frontier/pull/25387) | Counted substitution and row-major implementation | Merged at `0086c333e4` |
| [#25465](https://github.com/cslib-community/cslib-frontier/pull/25465) | Leading principal minor recurrence and M-matrix migration | Merged at `f851bc751c` |

For a successful solve, #25387 proves n(n−1)/2 multiplications, n(n−1)/2 additions and subtractions combined, and n divisions.
Both implementations agree with the exact solve at each prefix, including zero-pivot failure.
The unit-weight count is n². Physical buffer reuse and machine runtime remain open.

The leading-minor extraction landed at `f851bc751c`, moving the shared recurrence and migrating the M-matrix proof.
#25373 was then merged with current upstream main without conflicts; its resulting tree is a five-file packed-LU change at `58b3b441ac`.
Because it contains substantive improvements after its prior approved head, that approval does not carry: fresh exact-head validation and independent whole review are required.
The extraction alone cannot close the LU objective in #25307.
Only authorized non-authors may queue contributions.

## Fork snapshot

The combined work is on [test/gvl-integration](https://github.com/brandonweeks/cslib-frontier/tree/test/gvl-integration), through `91f56fa880`.
See the [dependency roadmap](matrix-computations.md), [inventory](matrix-computations-index.csv) and [source notes](../manual/sources/matrix-computations.md).
The snapshot combines work from separate branches and is unsuitable for a single PR.

* Chapter 1 covers dense kernels, selected banded and symmetric layouts, arithmetic queries, blocking, and register traffic.
* Chapter 2 covers finite perturbation and rounding bounds. The nearest singular operator is attained for induced norms. The inverse sensitivity proof gives the exact maximum below that threshold. The affine solve has an explicit quadratic remainder. The componentwise backward error proof handles zero denominators and infeasible rows.
* Chapter 3 includes triangular solves, packed LU, pivoting work, and finite componentwise error bounds. The separate branches `feat/gvl-backward-error` at `aac7ba154b` and `feat/gvl-kernel-port` at `20effe5533` preserve #25286 and #25290.
* Chapter 4 includes diagonal dominance, Cholesky and LDLᵀ. The checked symmetric factorization succeeds exactly with nonsingular proper leading blocks. A zero final pivot permits reconstruction but precludes a nonsingular solve. A cached arithmetic schedule gives 3W + 4n = n³ + 3n².
* Chapters 5–12 have an initial inventory and substantial unfinished work, including QR, least squares, eigensolvers, SVD, matrix functions, Krylov methods, sparse iterative solvers and tensor algorithms.

## What the counts mean

The 1,604 inventory rows include exercises, prerequisites, examples and overlapping statements.
They form a working index of the fourth edition (2013).
There are 19 already formalized, 85 formalized on the fork, 340 partial, 80 prerequisites and 1,080 missing.
A partial row may already have an exact proof upstream while lacking a machine or stability result.

## Validation and limitations

The independently reviewed prerequisite branch for #25465 passed focused checks, the PerronFrobenius target build and exact-head hosted CI.
The #25373 restack passed exact-head source checks, Lean build, affected-module lint, Guide and manual PDFs; the remaining hosted Lean audit tail was still running at the recorded handoff.
The latest inverse and conditioning changes passed targeted Lean builds, focused checks, an independent non-author agent review and a separate source check.
The focused run at `71dee35f3a` followed removal of an unused import.
The subsequent inventory update passed the ten-column CSV and whitespace checks.
Full repository validation, the complete axiom audit and upstream review remain outstanding for unpublished changes.
Agent review is recorded separately from hosted CI.

Arithmetic queries measure scalar operations. Machine time, bit complexity, memory traffic and precision require separate models.
Exact correctness and abstract relative-error bounds leave concrete floating-point behavior open unless a specific refinement proves it.
The next mathematical gaps include certified residual computation, refinement and the remaining machine-level guarantees for triangular solves.
