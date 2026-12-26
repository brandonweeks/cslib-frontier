/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.BCHExamples
import CslibFrontier.Foundations.FieldTheory.Finite.ExponentSplittingField

/-!
# BCH codes and their redundancy
-/

register_result "binary-bch-length-eighty-five" where
  title := "The length-85 binary BCH code has dimension at least 61 and distance at least seven"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 5.8", locator := "Ch. 5, §5.6, p. 163" }
  ]
  theorems := [Cslib.Code.exists_bchCode_binary_length_eighty_five]
  corollaries := [Cslib.finrank_splittingField_X_pow_85_sub_one]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex source check at 253140b43c against Roth 2006, \
    pp. 148, 151–152, 160, and 162–163. The six-point record checks the splitting degree, \
    root order, and code bounds. No human review was performed. \
    https://github.com/cslib-community/cslib-frontier/pull/22972#issuecomment-8101175050"
  scope := "The splitting field of X^85 − 1 over GF(2) has degree eight. An element of order 85 \
    in GF(256) gives the narrow-sense BCH code with designed distance seven. The binary \
    redundancy estimate gives dimension at least 61, and the BCH bound gives distance at \
    least seven. The existing odd-exponent membership and basis-expansion results give \
    the shape of the parity-check matrix. The individual matrix entries are outside this entry."

register_result "bch-code-dimension" where
  title := "BCH construction, excess roots and redundancy bounds"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Examples 8.2–8.3 and equations (8.5)–(8.7)",
      locator := "Ch. 8, §8.1, pp. 243–244 and §8.4, pp. 250–252" }
  ]
  theorems := [
    Cslib.Code.mem_bchCode_iff,
    Cslib.Code.mem_bchCode_iff_map,
    Cslib.Code.mem_bchCode_iff_reedSolomon,
    Cslib.Code.isCyclicSubmodule_bchCode,
    Cslib.Code.le_minDist_bchCode,
    Cslib.Code.finrank_bchCode,
    Cslib.Code.card_excessRoots,
    Cslib.Code.redundancy_bchCode_le,
    Cslib.Code.redundancy_bchCode_binary_narrow,
    Cslib.Code.redundancy_bchCode_binary_normalized
  ]
  review := .agentReviewed
  reviewNote := "Independent agent codex-bch-source-1 (Codex GPT-6, authoring fleet) checked \
    Roth, Introduction to Coding Theory, Cambridge 2006, corrected reprint 2007, pp. 243–244 \
    and 250–252. The comparison includes the scaling convention on pp. 151–152. See \
    https://github.com/brandonweeks/cslib-frontier/commit/5d576091e09fcaef239ac8ef0c75a500b455583a"
  scope := "Roth takes positive n, an element of order n, integer b and 1 ≤ D ≤ n. \
    Lean uses representatives of b modulo n. The cyclic subfield subcode has distance \
    at least D for positive dimension. Lean assigns infinite distance to the zero code. \
    Multiplying the embedded coefficient at i by xᵢ^b / xᵢ, \
    with xᵢ = α^i, tests membership in the unweighted evaluation RS code. The \
    excess-root count equals the dimension loss. Beyond a full period both are zero. \
    For an extension of degree m the redundancy is at most (D - 1)m. The binary \
    bounds are tm for b = 1 and D = 2t + 1, and 1 + (t - 1)m for b = 0 and D = 2t \
    with t positive. Taking Roth's splitting field gives his m. A larger extension \
    can give a weaker numerical bound."
