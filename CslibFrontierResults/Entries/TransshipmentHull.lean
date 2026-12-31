/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.TransshipmentHull

register_result "schrijver-bounded-transshipment-hull" where
  title := "Bounded real transshipments are the convex hull of integral transshipments"
  topic := "graph algorithms"
  sources := [
    { paper := Schrijver2003, theorem := "Theorem 13.11",
      locator := "Section 13.2c, printed pp. 207–208, display (13.24)" }
  ]
  theorems := [Cslib.Matrix.TotalUnimodularity.bounded_transshipment_eq_convexHull]
  scope := "In the 2003 Springer text, printed pp. 207–208 are PDF pp. 244–245. \
    Theorem 13.11 calls the real feasible set in (13.24) an integer polytope. \
    Section 5.15, printed p. 74, defines integer polyhedra by the convex hull of their integer \
    vectors. The theorem quantifies over integer bounds and balances. The preceding description \
    introduces nonnegative bounds. Section 3.2 describes arcs as a family of ordered pairs. Lean \
    uses a finite arc index with separate endpoint functions to retain parallel arcs. The \
    incoming-minus-outgoing incidence of (3.73) uses a zero column for a loop. Lean uses the \
    net-outflow incidence constructor with the endpoints exchanged. The set equality includes \
    empty feasible sets."
