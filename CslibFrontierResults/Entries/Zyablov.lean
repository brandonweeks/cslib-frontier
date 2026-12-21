/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.Zyablov

/-!
# The Zyablov bound
-/

register_result "zyablov-bound" where
  title := "The Zyablov bound by linear concatenation"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Zyablov bound",
      locator := "Ch. 12, §12.3, pp. 372–373, (12.5)" }
  ]
  theorems := [Cslib.Code.exists_linearConcatCode_zyablov]
  review := .agentReviewed
  reviewNote := "Independent source check by gv_primary_recheck on 2026-12-20, following \
    gvsrc on 2026-12-18 (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/commit/19bc2ef3947f8a8ef7d44bcb94f55c86378fc23b"
  scope := "For 0 < δ < 1−1/q and every positive inner length, the constructed image \
    has rate at least the optimized bound and relative distance strictly above δ. \
    This gives unbounded lengths without a construction time bound."
