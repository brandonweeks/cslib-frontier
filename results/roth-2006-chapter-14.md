# Roth (2006), Chapter 14 coverage audit

Ron M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
Chapter 14, *Trellis and convolutional codes*, printed pp. 452–521.
[Publisher chapter](https://doi.org/10.1017/CBO9780511808968.015).
The chapter PDF used for this audit has SHA-256
`4629056f3ef44e75d2d50196ff1a0d3534628a1565ee52f9a418475a9ec51241`.

Results 14.1–14.7 were in the library before this audit, in topic entries of the registry.
Proposition 14.8 is cited by the book without a proof and remains. This audit adds the problems on
realizations, reachability, observability, generators, distance and error bounds.

The [Lean registry](../CslibFrontierResults/Entries/RothChapterFourteen.lean) records the main theorems.
Names below are in `Cslib.Code` unless qualified. Topic labels are descriptions, not quotations.

The author's
[second-printing changes](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/changes2007.pdf)
and [later errata](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2025/03/errata.pdf)
do not mention two points found by hand and not proved in Lean. In Problem 14.30(1) the closed walks
at zero have to be counted without weight, and the input sequences in Problem 14.31 are vectors of
power series.

## Numbered results

| Item · page | Topic | Lean route or remaining work |
|---|---|---|
| Proposition 14.1 · 462 | Lossless graphs and dimension | See the registry entries on trellis codes. |
| Proposition 14.2 · 475 | Response of a linear machine | `LinearStateMachine.range_output`. |
| Proposition 14.3 · 476 | Lossless and deterministic machines | `LinearStateMachine.lossless_iff_rank` and `LinearStateMachine.deterministic_iff_rank`. |
| Lemma 14.4 · 493 | Pairwise error bound | `memoryless_likelihood_le_bhattacharyya`. |
| Proposition 14.5 · 498 | Minors of a noncatastrophic generator | `nonCatastrophic_iff_gcd_eq_X_pow`. |
| Proposition 14.6 · 499 | A noncatastrophic generator exists | `exists_nonCatastrophic_generator`. |
| Theorem 14.7 · 500 | Catastrophic machines | `nonCatastrophic_iff_fullRank_eval` and `LinearStateMachine.noCatastrophicCycle_iff`. |
| Proposition 14.8 · 518 | Cited in the notes | Remaining. |

## Worked examples and main text

| Item · page | Lean route or remaining work |
|---|---|
| Maximum-likelihood decoding, §14.3 · 466–469 | `Trellis.Encoder.exists_viterbi_maximum_likelihood`. |
| Free distance of a linear machine · 479 | `LinearStateMachine.freeDist_eq_iInf_streamWeight`. |
| Examples 14.5, 14.11 and 14.18 · 463, 479, 494 | In the library before this audit. |
| Examples 14.8 (second generator), 14.9, 14.12–14.17 and 14.19 · 472–496 | Remaining. |

## Problems

| Problem · page | Status | Lean route or remaining work |
|---|---|---|
| 14.1, 14.2, 14.4, 14.7 · 501–504 | Remaining |  |
| 14.3, 14.14 · 501, 507 | Covered | In Mathlib. |
| 14.5 · 503 | Covered | `Trellis.Encoder.anticipation_eq_zero_iff` and `LinearStateMachine.lossless_iff_anticipation_lt_top`. |
| 14.6, 14.15 · 503, 508 | Covered | In the library before this audit. |
| 14.8 · 504 | Covered | `LinearStateMachine.isHom_conj`. |
| 14.9 · 505 | Covered | `LinearStateMachine.irreducible_iff_rank`. |
| 14.10 · 505 | Covered | `LinearStateMachine.Irreducible.exists_state_eq`. |
| 14.11 · 505 | Covered | `LinearStateMachine.exists_irreducible_isHom`. |
| 14.12 · 506 | Covered | `LinearStateMachine.coe_pathCode` and `le_finrank_pathCode`. |
| 14.13 · 506 | Covered | `LinearStateMachine.distinguishable_tfae` and `exists_observable_isHom`. |
| 14.16 · 509 | Covered | `LinearStateMachine.determinesFirstTag_of_not_dvd_det`. |
| 14.17–14.19 · 509–510 | Covered | `realization`, `coe_mul_response_realization` and `exists_response_eq`. |
| 14.20 · 511 | Covered | `LinearStateMachine.range_output_constant`. |
| 14.21 · 511 | Covered | `span_row_eq_iff`. |
| 14.22 · 512 | Covered | `freeDist_wynerAsh`. |
| 14.23 · 512 | Covered | `LinearStateMachine.exists_freeDist_le_minDist`. |
| 14.24, 14.26, 14.28, 14.29 · 512–514 | Remaining |  |
| 14.25 · 513 | Covered | `LinearStateMachine.fundamentalSum_eq_zero_of_subsingleton`. |
| 14.27 · 514 | Covered | `bhattacharyya_erasureChannel`. |
| 14.30 · 515 | Partial | `LinearStateMachine.off_tag_le` for part 3. Parts 1, 2 and 4 remain. |
| 14.31, 14.32, 14.34 · 516, 518 | Covered | In the library before this audit. |
| 14.33 · 517 | Covered | `systematic_tfae` and `exists_systematic_supercode`. |

The other notes on pp. 517–521 are outside this audit.
