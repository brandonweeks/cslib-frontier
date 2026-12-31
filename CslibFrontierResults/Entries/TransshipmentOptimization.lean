/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.TransshipmentOptimization

register_result "schrijver-bounded-transshipment-integral-optimum" where
  title := "Integral attainment of real linear costs for bounded transshipments"
  topic := "graph algorithms"
  sources := [
    { paper := Schrijver2003, theorem := "Corollary derived from Theorem 13.11 and the linear \
        optimization property of integer polyhedra",
      locator := "Section 13.2c, printed pp. 207–208, display (13.24), and Section 5.15, \
        printed p. 74" }
  ]
  theorems := [Cslib.Matrix.TotalUnimodularity.exists_integral_minimizer_bounded_transshipment]
  scope := "Theorem 13.11 supplies integrality of the bounded transshipment polytope. Lean \
    uses its signed-bound generalization, allowing negative integral lower and upper bounds \
    in place of the nonnegative bounds in the source setup. The vertices and arc indices are \
    finite. Separate endpoint maps retain parallel arcs, and passing the head before the tail \
    to signedIncidence gives net inflow, with zero incidence for a loop. A real feasible flow \
    makes the closed, bounded relaxation nonempty, so the minimum of any real linear objective \
    defines a nonempty optimal face. The integer polytope property in Section 5.15 gives an \
    integral flow on that face. Lean selects a minimum among the finitely many integral feasible \
    flows and extends its objective bound to their real convex hull. The resulting integral \
    flow attains the minimum over all real feasible flows."
