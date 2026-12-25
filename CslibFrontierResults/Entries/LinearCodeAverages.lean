/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.RandomLinear
import CslibFrontier.Probability.Coding.SymmetricChannel

/-!
# Averages over linear codes
-/

register_result "linear-code-average-error-ball" where
  title := "Average decoding error of linear codes on a Hamming ball"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Lemma 4.16", locator := "Ch. 4, §4.7, pp. 116–117" }
  ]
  theorems := [Cslib.Code.sum_linearCodes_toOuterMeasure_div_le]
  corollaries := [Cslib.Code.card_filter_linearCodes_div_le]
  review := .agentReviewed
  reviewNote := "REVIEW_NOTE_A"
  scope := "For any noise law μ on Fⁿ, radius t and dimension k, the average over all linear [n, \
    k] codes C of the probability that the error has weight at most t and some nonzero \
    codeword u satisfies wt(e − u) ≤ wt(e) is at most μ(wt ≤ t) · (q^k − 1) V_q(n, t) / \
    q^n. This event contains every nearest-codeword decoding error with any \
    tie-breaking. Roth states the bound conditioned on wt(e) ≤ t, with the weaker \
    constant q^(k−n) V_q(n, t). The corollary is Lemma 4.15 (p. 115), stated as the \
    fraction of codes misled by a fixed error of weight at most t."

register_result "shannon-linear-codes-average" where
  title := "Shannon coding theorem for the q-ary symmetric channel, averaged over linear codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorem 4.17 and Corollary 4.18",
      locator := "Ch. 4, §4.7, pp. 117–118" }
  ]
  theorems := [Cslib.Code.sum_linearCodes_qaryNoise_div_lt,
    Cslib.Code.card_filter_linearCodes_qaryNoise_lt]
  corollaries := [Cslib.Code.memorylessError_qarySymmetric_le]
  review := .agentReviewed
  reviewNote := "REVIEW_NOTE_S"
  scope := "For 0 ≤ p < 1 − 1/q, r < 1 − H_q(p) and k ≤ rn, the average over all linear [n, k] \
    codes of the probability of noise that can mislead a nearest-codeword decoder is \
    below q^(−n E_q(p, r)); Roth's bound is 2 q^(−n E_q(p, r)) for k = nr and p > 0; at \
    p = 0 the left side is 0 and E_q is 1 − r. For every ρ > 0, fewer than a fraction ρ \
    of the codes have that probability at least q^(−n E_q(p, r)) / ρ; Roth states ρ ∈ \
    (0, 1] with the factor 2. The corollary bounds the decoding error of every message, \
    for every injective encoder into the code and every nearest decoder, by that noise \
    probability."
