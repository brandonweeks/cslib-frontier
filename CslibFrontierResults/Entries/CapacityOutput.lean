/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MutualInformation.Kemperman
import CslibFrontier.Probability.MutualInformation.SaddlePoint

/-!
# Capacity, divergence radius and optimal output laws
-/

register_result "capacity-output-radius" where
  title := "Saddle inequalities and the unique capacity output law"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorems 5.4, 5.9 and Corollaries 5.5, 5.6, 5.8",
      locator := "CUP prepublication 2024-08-16, pp. 94–99 (PDF pp. 119–124)" }
  ]
  theorems := [
    Cslib.Probability.saddlePoint_lintegral_klDiv,
    Cslib.Probability.existsUnique_capacityOutput,
    Cslib.Probability.isLeast_iSup_lintegral_klDiv,
    Cslib.Probability.isLeast_iSup_klDiv
  ]
  corollaries := [
    Cslib.Probability.klDiv_output_le_of_isMaxOn,
    Cslib.Probability.output_eq_of_isMaxOn,
    Cslib.Probability.iSup_lintegral_klDiv_output_eq_of_isMaxOn,
    Cslib.Probability.capacity_le_radius_le_diameter
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    0396ea213f20181a27da2d674cee256065e3ca23 \
    (https://github.com/cslib-community/cslib-frontier/pull/26339#independent-source-check)."
  scope := "Countable input or countably generated output. The saddle inequalities take an \
    optimizing input. At finite capacity a nonempty convex feasible family determines a \
    unique capacity output even when no input attains the supremum. The unrestricted \
    radius statements assume nonempty input. Minimax allows infinite capacity."
