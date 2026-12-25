/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.ChernoffIdentDistrib
import CslibFrontier.Probability.Coding.RandomCoding

/-!
# The Chernoff bound for i.i.d. sums and Gallager's random coding bound
-/

register_result "chernoff-iid-sum-lower-tail" where
  title := "Chernoff bound for the lower tail of a sum of i.i.d. random variables"
  topic := "probability"
  sources := [
    { paper := Roth2006, theorem := "Proposition 4.20", locator := "Ch. 4, Notes, pp. 139–140" }
  ]
  theorems := [Cslib.Probability.measureReal_sum_le_le_rpow_mul_integral]
  review := .agentReviewed
  reviewNote := "REVIEW_NOTE_420"
  scope := "For real random variables X_i, i ∈ s (a finite index set), independent on a \
    probability space with the common law of Y, and z ∈ (0, 1] with z^Y integrable: \
    Prob{∑_{i ∈ s} X_i ≤ θ|s|} ≤ (z^(−θ) E[z^Y])^|s| for every real θ. Roth states the \
    bound for X₁, …, Xₙ with the infimum α_θ over z ∈ (0, 1]; a bound for every z gives the \
    infimum, and a z without integrability contributes ∞ to it."

register_result "gallager-random-coding-bound" where
  title := "Gallager's random coding bound for maximum-likelihood decoding"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorem 4.21", locator := "Ch. 4, Notes, pp. 140–142" }
  ]
  theorems := [Cslib.Code.sum_prod_toOuterMeasure_le_gallager]
  corollaries := [Cslib.Code.sum_prod_toOuterMeasure_le_sum_sum_rpow]
  review := .agentReviewed
  reviewNote := "REVIEW_NOTE_421"
  scope := "For a channel W from a finite input set X to a finite output set Y, a distribution \
    P on X and a finite message set U of size M: if each message is encoded independently by \
    a P-distributed input (the encoder law PMF.pi (fun _ => P)) and D ε is a \
    maximum-likelihood decoder for each encoder ε, then for every message u and ρ ∈ [0, 1] \
    the error probability of u averaged over the encoder is at most \
    (M − 1)^ρ ∑_y (∑_x P(x) W(y|x)^(1/(1+ρ)))^(1+ρ). Roth takes X = Fⁿ, Y = Φⁿ and a \
    distribution Pₙ on Fⁿ; the bound holds for any finite channel. The accompanying \
    theorem is the ρ-union bound of the proof, before the tilt by W(y|x)^(1/(1+ρ))."
