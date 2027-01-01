# Tight-cut affine dimension source check

Independent non-author AI check by Luna (`va-scout-21e684`), run `20261231-205631-138172-scout`, recorded on 2026-12-31.
The source findings below cover the cited matching result and its definitions.

**Edition and source access.**
I inspected the coordinator-provided `pdftotext -layout` extraction.
Its front matter identifies Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Volumes A–C, Springer-Verlag, ©2004, ISBN 3-540-20456-3 (also lists print-edition ISBN 3-540-44389-4).
The extraction contains §25.1, printed p. 438, and §37.1, printed pp. 609–610.

- §25.1, p. 438, defines the perfect matching polytope as the convex hull of incidence vectors of perfect matchings, in \(\mathbb R^E\).
- §37.1, p. 609, defines \(E_0\) as edges covered by some perfect matching and calls the resulting graph matching-covered when every edge belongs to at least one perfect matching.
  It defines an odd cut as \(\delta(U)\) with \(|U|\) odd, and a tight cut as an odd cut intersected exactly once by every perfect matching.
  It defines \(G/U\) by contracting \(U\), with contracted edges treated as a subset of original edges.
- §37.1, p. 610, Theorem 37.1 (equation 37.2) gives the two-contraction dimension formula.
  Its proof states that a vector belongs to the original polytope iff its projections belong to both contracted polytopes, and that the projection onto the cut has dimension \(|\delta(U)|-1\).

**Lean correspondence and boundary.**
At immutable commit `051598296e20b4a72f600efb9964758b5328a798`, `TightCutAffineDimension.lean` defines `perfectMatchingVectors` and contracted incidence-vector sets (lines 60–72), and `finrank_perfectMatching_of_isTightCut` (line 398) proves the affine-span version of (37.2).
The definitions in `TightCutMatching.lean` make `IsTightCut` mean exactly one crossing edge for each perfect matching and `IsContractedPerfectMatching` require edge containment plus unique incident-edge coverage.

The Lean theorem requires finite vertices, a tight cut, edge coverage, and a nonempty cut.
It does **not** assume connectedness or separately state oddness: with a perfect matching, the crossing-edge condition forces each shore odd; with no perfect matching, tightness is vacuous, but edge coverage and nonempty cut rule out that vacuity.
Singleton shores are allowed.
The Lean input is simple, while contraction uses original edge IDs and can retain parallel edges; Schrijver permits parallel input edges.
The six-cycle witness supplies a nontrivial finite example.

**Six policy answers:** (1) adversary/resource: N/A; (2) randomness: N/A; (3) proved object: dimension of the perfect-matching polytope, represented by affine span of incidence generators; (4) quantifiers/parameters: finite graph, all perfect matchings, tight cut, edge coverage, nonempty cut; (5) assumptions: none beyond these hypotheses; (6) deviations: finite simple input, affine-span formulation, explicit nonempty-cut premise, and original-edge-ID multigraph contractions.

**Limit:** source inspection is from extracted text, not a fresh visual PDF inspection.
No edits or builds were made.
