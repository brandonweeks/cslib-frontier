/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.Trellis.Viterbi

/-!
# Minimum-cost paths in finite trellises
-/

register_result "trellis-viterbi" where
  title := "Minimum-cost decoding on finite trellises"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Viterbi algorithm, Figure 14.10",
      locator := "Ch. 14, §14.3.2, pp. 467–469" }
  ]
  theorems := [
    Cslib.Code.Trellis.viterbi_optimal,
    Cslib.Code.Trellis.viterbi_eq_none_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent source check by vit_source on 2026-12-20 following \
    gmdsrc on 2026-12-18 (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/commit/7e33facdf4bd3e90eb08475c722e224e3424bec7"
  scope := "The backward algorithm returns a valid path of minimum cost under left-monotone \
    addition. With or without monotonicity, it fails exactly when no path reaches an accepted \
    endpoint. Costs are supplied directly. No likelihood or running time claim."
