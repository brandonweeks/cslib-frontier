/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.MinimumEquivalentDigraph

/-! # NP-hardness of the minimum equivalent digraph problem -/

register_result "minimum-equivalent-digraph-np-hard" where
  title := "The minimum equivalent digraph problem is NP-hard"
  topic := "NP-completeness"
  sources := [
    { paper := KhullerRaghavachariYoung1995,
      theorem := "NP-hardness of the minimum equivalent graph problem (stated, not proved)",
      locator := "Abstract and Section 1, arXiv version" }
  ]
  theorems := [Cslib.Complexity.minimumEquivalentDigraph_npHard]
  scope := "An instance is a directed graph, as lists of vertices and arcs, and a number k. The \
    question is whether at most k of the arcs have the same reachability as all of them. \
    Arcs can only be removed, not added. Repeated arcs count once, and arcs with an \
    undeclared end are ignored. The source asks for a smallest set; this is the decision \
    problem. Hardness is by a native polynomial-time reduction from directed Hamiltonian \
    paths with any endpoints, which adds a vertex linked to all others in both directions. \
    The source states the hardness and cites Garey and Johnson for strongly connected \
    graphs; the proof here is not taken from it. Membership in NP and approximation, the \
    subject of the source, are not covered."
