/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.GallagerCoding

/-!
# Gallager's coding theorem
-/

register_result "gallager-coding-theorem" where
  title := "Gallager's coding theorem: an expurgated code with error 4 q^(−n E_S(R))"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorem 4.22", locator := "Ch. 4, Notes, p. 144" }
  ]
  theorems := [Cslib.Code.exists_injective_memorylessError_le_four_mul_gallager]
  corollaries := [Cslib.Code.exists_injective_toOuterMeasure_le_four_mul_gallager,
    Cslib.Code.sum_pi_toOuterMeasure_exists_le_le_gallager,
    Cslib.Code.sum_sum_pi_mul_rpow_rpow, Cslib.Code.exists_lt_card_filter_mul_le_sum]
  review := .agentReviewed
  reviewNote := "REVIEW_NOTE_G"
  scope := "For n uses of a memoryless channel W : F → PMF Φ with finite alphabets, an \
    input law P on F, ρ ∈ [0, 1] and M ≤ |F|^n, some injective code of M codewords has, \
    for every maximum-likelihood decoder (any tie-breaking) and every message, decoding \
    error at most 4 (M − 1)^ρ G^n with G = ∑_y (∑_x P(x) W(y|x)^(1/(1+ρ)))^(1+ρ). Roth's \
    E_S(ρ, P) is −log_q G, so with M − 1 < q^(nR) the bound is below 4 q^(−n(E_S(ρ, P) − \
    ρR)), and Roth's 4 q^(−n E_S(R)) is the bound at the maximizing ρ and P. The \
    hypothesis R < cap(S) only makes the bound non-trivial and is not used; positivity \
    of E_S(R) below capacity is not proved here. The corollaries are the same theorem \
    for any finite channel, Gallager's bound for the event that another message is at \
    least as likely, the factorization of G over the uses, and the expurgation step."
