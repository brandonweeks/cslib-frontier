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
  reviewNote := "Author checked the statement, proof, and preceding definitions on printed \
    pp. 609–610 in the local Springer 2003 PDF. The independent Luna scout run \
    20261231-203933-092959-scout recorded a six-point primary-source check \
    from the extracted text of Theorem 37.1 \
    and (37.2) on printed p. 610."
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
