/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.GilbertVarshamov

/-!
# Linear Gilbert–Varshamov bounds
-/

register_result "linear-gilbert-varshamov" where
  title := "Finite linear Gilbert–Varshamov bound and inverse entropy form"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorems 4.10 and 12.4",
      locator := "Ch. 4, §4.5, p. 107 and Ch. 12, §12.3, p. 372" }
  ]
  theorems := [
    Cslib.Code.exists_linearCode_of_le_entropyRate,
    Cslib.Code.exists_linearCode_invQaryEntropy
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by gv_source on 2026-12-20 following gvsrc \
    on 2026-12-18 (0 human reviews). \
    https://github.com/brandonweeks/cslib-frontier/commit/a6f9601bbb61db567c4313a625812c41eecd956f"
  scope := "Over any finite field and for 0 ≤ θ ≤ 1−1/q, every dimension up to the \
    ceiling of n(1−Hq(θ)) admits a linear code of distance strictly above nθ. The inverse \
    statement includes both rate endpoints, with infinite minimum distance for a singleton."
