/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Gaussian.Posterior

/-!
# Gaussian posterior moments and scores
-/

register_result "gaussian-posterior-score" where
  title := "Score and Hessian of Gaussian-smoothed densities"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Lemma 3.15, (3.27)–(3.29)",
      locator := "CUP prepublication 2024-08-16, p. 60 (PDF p. 85)" }
  ]
  theorems := [
    Cslib.Probability.gaussianPosterior_ae_eq,
    Cslib.Probability.hasGradientAt_log_gaussianShift_density,
    Cslib.Probability.norm_gaussianShift_score_le,
    Cslib.Probability.hasDerivAt_gaussianShift_score
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    1e74e9ef4a3ac73c94b72e3b534cbed4e941a571 \
    (https://github.com/cslib-community/cslib-frontier/pull/26210#independent-source-check)."
  scope := "Positive Gaussian width. First moment for the score with both growth constants improved \
    to one. Second moment for the Hessian tested on arbitrary direction pairs."
