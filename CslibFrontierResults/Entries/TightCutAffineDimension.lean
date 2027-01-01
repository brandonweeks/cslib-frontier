/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TightCutAffineDimension

/-!
# Affine dimension across a tight cut
-/

register_result "schrijver-tight-cut-affine-dimension" where
  title := "The two-contraction formula for the dimension of a perfect matching polytope"
  topic := "combinatorics"
  sources := [
    { paper := Schrijver2003,
      theorem := "Theorem 37.1, equation (37.2)",
      locator := "Springer 2003, Vol. A, Chapter 37, §37.1, printed p. 610" }
  ]
  theorems := [
    Cslib.ForMathlib.SimpleGraph.finrank_perfectMatching_of_isTightCut
  ]
  review := .recorded
  reviewNote := "The author checked the local Springer-Verlag PDF (© 2004, ISBN 3-540-20456-3), \
    including the polytope definition in §25.1, printed p. 438, and the definitions, theorem, \
    and proof in §37.1, printed pp. 609–610. The independent six-point record is the Six source \
    checks section of result.md from Luna scout run 20261231-203933-092959-scout. The scout \
    confirms Theorem 37.1 and (37.2) from extracted text on printed p. 610. Its inspection \
    record leaves independent inspection of the source definitions unconfirmed."
  scope := "Covers equation (37.2) for finite simple input and a nonempty tight cut. Each edge \
    belongs to some perfect matching, and every perfect matching uses exactly one crossing \
    edge. The explicit nonempty cut premise is equivalent to existence of a perfect matching \
    given these conditions and makes both shores nonempty. Such a matching pairs all but \
    one vertex of each shore internally, which gives the source's oddness requirement. \
    Singleton shores and disconnected inputs are allowed. Contraction deletes loops and \
    retains the original edge IDs of parallel edges. The affine span of real incidence \
    vectors gives the dimension of their convex hull, and the equation is written with the \
    cut cardinality added to the left in natural numbers. The source permits parallel \
    input edges. The empty-polytope case and the subsequent brick decomposition are outside \
    the entry's scope."
