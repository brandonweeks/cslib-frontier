/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.TemporalNetworks.SimpleTemporalNetwork

/-! # Path consistency decides simple temporal networks -/

register_result "dechter-meiri-pearl-stp-consistency" where
  title := "A simple temporal network is consistent iff path consistency closes its matrix \
    (after Dechter, Meiri and Pearl 1991)"
  topic := "graph algorithms"
  sources := [
    { paper := DechterMeiriPearl1991,
      theorem := "Theorem 3.1",
      locator := "Section 3, p. 69; Floyd-Warshall with the diagonal-sign test, p. 72 and Fig. 4" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_iff_close_eq_inr
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.close_eq_inl,
    Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_schedule
  ]
  review := .recorded
  reviewNote := "The author's agent (Claude) checked the statement against the R-113-L reprint \
    of Artificial Intelligence 49 (1991) 61-95: Section 3, Theorem 3.1 (p. 69), Corollary 3.2 \
    (p. 69) and Fig. 4 (p. 72). Awaits independent PR review; not human review."
  scope := "Distance matrices over WithTop G for a linearly ordered abelian group G (the source \
    uses the reals), with a schedule as a feasible potential of the distance graph. Path \
    consistency runs Floyd-Warshall rounds through a list of pivots containing every time-point, \
    stops at the first negative diagonal entry without first resetting the diagonal to 0, and \
    reads the schedule off as the source's scenario S1 (Corollary 3.2) for a virtual reference \
    point with a weight-0 arc to every time-point. Both answers are certified: a stop yields a \
    negative closed walk of the original distance graph (close_eq_inl), and a closed matrix a \
    schedule (isFeasiblePotential_schedule). No running-time claim."
