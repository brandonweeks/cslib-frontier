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
  title := "Gallager's coding theorem: an expurgated code with error at most 4 (M − 1)^ρ G^n"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorem 4.22", locator := "Ch. 4, Notes, p. 144" }
  ]
  theorems := [Cslib.Code.exists_injective_memorylessError_le_four_mul_gallager]
  corollaries := [Cslib.Code.exists_injective_toOuterMeasure_le_four_mul_gallager,
    Cslib.Code.exists_injective_toOuterMeasure_exists_le_le_four_mul_gallager,
    Cslib.Code.sum_pi_toOuterMeasure_exists_le_le_gallager,
    Cslib.Code.sum_sum_pi_mul_rpow_rpow]
  review := .agentReviewed
  reviewNote := "REVIEW_NOTE_G"
  scope := "For n uses of a memoryless channel W : F → PMF Φ with finite alphabets, an input law \
    P on F, ρ ∈ [0, 1] and M ≤ |F|^n, some injective code of M codewords has, for every \
    maximum-likelihood decoder (any tie-breaking) and every message, decoding error at \
    most 4 (M − 1)^ρ G^n with G = ∑_y (∑_x P(x) W(y|x)^(1/(1+ρ)))^(1+ρ). Roth's E_S(ρ, \
    P) is −log_q G and his bound is 4 q^(−n E_S(R)) with M = ⌈q^(nR)⌉. Three steps from \
    this statement to his are not formalized: M ≤ q^n (from R < cap(S) ≤ 1), the \
    existence of a maximizing (ρ, P), and (M − 1)^ρ < q^(nRρ), which gives his strict \
    inequality for ρ > 0. The hypothesis R < cap(S) is otherwise unused, and positivity \
    of E_S(R) below capacity is not proved. The corollaries are the same theorem for any \
    finite channel, the bound for the event that another codeword is at least as likely, \
    Gallager's bound for that event under a random encoder, and the factorization of G \
    over the uses."
