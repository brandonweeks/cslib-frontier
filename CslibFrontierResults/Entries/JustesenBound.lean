/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.JustesenBound

/-!
# The Justesen bound
-/

register_result "justesen-bound" where
  title := "The Justesen construction with a punctured Wozencraft ensemble"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Justesen bound",
      locator := "Ch. 12, §12.4, pp. 376–378, (12.9)–(12.12)" }
  ]
  theorems := [
    Cslib.Code.Justesen.finrank_code,
    Cslib.Code.Justesen.minDist_gt,
    Cslib.Code.Justesen.rate_minDist,
    Cslib.Code.Justesen.eventually_exists_code
  ]
  review := .agentReviewed
  reviewNote := "Independent source check by justesen_source on 2026-12-20, following \
    gmdsrc on 2026-12-18 (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/commit/80c35481a618130c6c8b4ed4253961bad5b65f70"
  scope := "For every 0 ≤ δ < Hq⁻¹(1/2) and rate strictly below the restricted maximum, \
    all sufficiently large inner lengths admit a linear Justesen code meeting the rate \
    and distance bounds. The finite estimates expose the exponential loss. The zero-rate \
    upper endpoint and implementation cost are outside this claim."
