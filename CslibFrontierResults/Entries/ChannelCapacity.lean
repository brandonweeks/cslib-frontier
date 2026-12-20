/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.AdditiveChannel

/-!
# Single-use information capacity of finite channels
-/

register_result "weakly-symmetric-channel-capacity" where
  title := "Uniform input achieves the capacity of a weakly symmetric channel"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Theorem 7.2.1",
      locator := "2nd edition, §7.2, pp. 190–191, equation (7.25)" },
    { paper := Shannon1948, theorem := "Capacity formula for symmetric transition matrices",
      locator := "Part II, §16, corrected reprint p. 26, final display" }
  ]
  theorems := [
    Cslib.Probability.PMF.infoCapacity_of_isWeaklySymmetric,
    Cslib.Probability.PMF.IsWeaklySymmetric.mutualInfo_uniform
  ]
  review := .agentReviewed
  reviewNote := "Codex non-author agent (review, 2026-12-19) checked the row permutations, \
    column sums, formula and uniform attainment against Cover and Thomas pp. 190–191 \
    (https://pages.hmc.edu/ruye/book2/ElementsofInformationTheory.pdf) and Shannon's \
    corrected reprint p. 26. The latter treats the symmetric special case."
  scope := "Finite nonempty alphabets. Rows are permutations and uniform input gives uniform \
    output, equivalently the column sums agree. Shannon assumes the stronger column permutation \
    condition. The supremum of single-use mutual information in bits is log₂ of the output \
    size minus the entropy of any row, attained by the uniform prior."
  corollaries := [
    Cslib.Probability.PMF.infoCapacity_additiveChannel,
    Cslib.Probability.PMF.infoCapacity_coordAdditiveChannel,
    Cslib.Probability.PMF.infoCapacity_additiveChannel_pi
  ]

register_result "memoryless-channel-capacity" where
  title := "Mutual information is subadditive and information capacity adds for product channels"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Lemma 7.9.2",
      locator := "2nd edition, §7.9, pp. 206–207, equations (7.94)–(7.97)" },
    { paper := PolyanskiyWu2025,
      theorem := "Theorem 6.1(a), inequality (6.1), and Proposition 19.10, first assertion",
      locator := "CUP prepublication PDF (2024-08-16), §6.1, p. 106 and §19.2, p. 377" }
  ]
  theorems := [
    Cslib.Probability.PMF.mutualInfo_piChannel_le_sum,
    Cslib.Probability.PMF.mutualInfo_piChannel_le_sum_infoCapacity,
    Cslib.Probability.PMF.infoCapacity_piChannel
  ]
  review := .agentReviewed
  reviewNote := "Codex non-author agent (review, 2026-12-19) checked the repeated-channel \
    bound against Cover and Thomas pp. 206–207 and the product inequality and supremum \
    identity against Polyanskiy and Wu pp. 106 and 377 \
    (https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf)."
  scope := "Given any joint prior, outputs are sampled independently from the coordinate \
    channels. The sum of coordinate mutual informations bounds the joint mutual information \
    in bits. Product inputs attain equality. For nonempty input alphabets the supremum over \
    joint priors is the sum of the individual suprema. Finite alphabets and channels may vary \
    across a finite index set, generalizing the repeated channel of Lemma 7.9.2. This covers \
    the inequality in (6.1) without claiming its equality characterization."
  corollaries := [Cslib.Probability.PMF.mutualInfo_piChannel_pi]
