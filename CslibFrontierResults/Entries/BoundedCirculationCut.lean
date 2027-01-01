/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.MaxFlow.BoundedCirculationCut

register_result "schrijver-integral-bounded-circulation-cut" where
  title := "Hoffman's cut criterion for signed integral circulation bounds"
  topic := "graph algorithms"
  sources := [
    { paper := Schrijver2003, theorem := "Theorem 11.2 (Hoffman's circulation theorem)",
      locator := "Vol. A, Section 11.2, printed p. 171, condition (11.4)" }
  ]
  theorems := [Cslib.Algorithms.Lean.MaxFlow.IndexedNetwork.exists_bounded_circulation_iff]
  scope := "This is the integral specialization of (11.4). It assumes compatible signed integer \
    bounds on a finite arc index type over finite ambient vertices and concludes existence of an \
    integer circulation. Entering and leaving sums use the corresponding ordered endpoint \
    functions. The two functions retain parallel arcs and loops, as allowed in Section 3.2. \
    Necessity uses conservation across the cut. Sufficiency uses the existing indexed max-flow \
    min-cut theorem with lower-bound shifting and two fresh terminals. The general real-bound \
    case of Theorem 11.2 is outside this correspondence."

register_result "schrijver-circulation-floor-ceil" where
  title := "Floor and ceiling rounding of a real circulation"
  topic := "graph algorithms"
  sources := [
    { paper := Schrijver2003, theorem := "Corollary 11.2a",
      locator := "Vol. A, Section 11.2, printed pp. 171–172" }
  ]
  theorems := [Cslib.Algorithms.Lean.MaxFlow.IndexedNetwork.exists_circulation_floor_ceil]
  scope := "For a real circulation on a finite indexed digraph, the integer circulation lies \
    between the input's floor and ceiling on every original arc. The proof instantiates the \
    integral specialization of (11.4) with those bounds and derives its cut inequalities from \
    conservation of the real input. The correspondence concerns circulation rounding."
