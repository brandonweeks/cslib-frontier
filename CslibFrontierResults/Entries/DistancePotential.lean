/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential

/-! # Shortest distances and feasible potentials -/

register_result "shortest-distance-potential-duality" where
  title := "The shortest distance is the greatest difference of a feasible potential"
  topic := "graph algorithms"
  sources := [
    { paper := Schrijver2003, theorem := "Theorem 8.2, and after Theorem 8.3",
      locator := "Chapter 8, p. 107; Section 8.2, p. 108" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.IsShortestDistanceMatrix.isGreatest_sub
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.exists_isShortestDistanceMatrix_iff
  ]
  review := .recorded
  scope := "A finite weighted graph is a matrix over WithTop G, for a linearly ordered \
    commutative group G (the source uses the reals), without parallel arcs. With the integers as \
    G, the potentials are integral. Potentials meet all arcs of the graph; in the source they \
    only have to meet the arcs on walks between the two vertices. The statement of \
    Theorem 8.3 does not repeat the assumption of the chapter that no directed circuit has \
    negative length, which is needed for a potential to exist. Here the whole graph has none, \
    because it has shortest distances. The corollary is Theorem 8.2 with the existence of \
    shortest distances in place of that condition. The distance is finite: if there is no walk \
    and G is nontrivial, then the differences are unbounded, by \
    IsDistanceMatrix.exists_isFeasiblePotential_add_le."
