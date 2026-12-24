/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.GaussianDetection

/-!
# Detecting signals in Gaussian noise
-/

register_result "gaussian-detection-error-probability" where
  title := "Detecting signals in Gaussian noise: the optimal decoder and bounds on its error \
    probability"
  topic := "information theory"
  sources := [
    { paper := Lapidoth2017,
      theorem := "(20.98): the optimal unconditional probability of error for two equally likely \
        vectors; Theorems 21.3.1 and 21.3.3: the optimality of the most likely message; \
        Proposition 21.6.1 (i), (ii): the optimal guessing rule for vectors in Gaussian noise; \
        (21.58)-(21.67): the union bound and a lower bound on the optimal probability of error",
      locator := "Ch. 20, §20.14, (20.98), p. 430; Ch. 21, §21.3, Theorem 21.3.1, pp. 444-445, \
        and Theorem 21.3.3, p. 446; §21.6.2, Proposition 21.6.1, pp. 460-461; \
        §21.6.3-21.6.4, (21.58)-(21.67), pp. 462-464" }
  ]
  theorems := [
    Cslib.Probability.isBayesEstimator_of_mul_le,
    Cslib.Probability.isBayesEstimator_gaussianObservation,
    Cslib.Probability.isBayesEstimator_of_norm_sub_le,
    Cslib.Probability.gaussianObservation_error_bounds,
    Cslib.Probability.bayesRisk_gaussianObservation_le,
    Cslib.Probability.le_bayesRisk_gaussianObservation,
    Cslib.Probability.bayesRisk_gaussianObservation_bool
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-93 (Claude Fable 5.2, authoring \
    fleet, not human review) checked the statements for Gaussian noise at \
    27232a9c2ad23649cc6ed19031ee2dd7b7b8a170 on 2026-12-24, and the general theorem, with the \
    others unchanged, at 08420b0c10ddaf3cd6d0b540372704560198c7b4, against the second edition \
    (Cambridge University Press), pp. 428-430, 443-446 and 458-464, with the setup lines on pp. \
    424 and 441, read as extracted text, with pp. 461-463 also viewed as page images. Accepted \
    deviations: deterministic tie-breaking, priors that need not sum to one, any nonzero σ for \
    the optimal decoder and any σ for nearest-neighbor decoders, and conditional bounds without \
    positive priors or a measurable decoder. See \
    https://github.com/cslib-community/cslib-frontier/pull/22079#issuecomment-8044512950. The \
    page numbers are those of the published edition. An agent outside the authoring fleet, \
    codex-sweep-gaussian-22079, also checked the seven statements, at \
    1e6447364466fe998c74ea41f5556606002d0061, against the copy hosted by the author \
    (https://www.afidc.ethz.ch/A_Foundation_in_Digital_Communication/docs/afidc2.pdf), whose \
    printed pages are three higher in these sections: \
    https://github.com/cslib-community/cslib-frontier/pull/22079#issuecomment-8044707546"
  scope := "For finitely many messages with positive prior probabilities, which need not sum to \
    one, and vectors in a finite-dimensional real inner product space, in Gaussian noise of \
    standard deviation |σ| in every direction, where σ ≠ 0 for the optimal decoder, σ is any \
    real number for nearest-neighbor decoders, and σ > 0 for the bounds. A decoder that \
    maximizes the logarithm of the prior minus the squared distance over 2σ² has the smallest \
    error probability among all decoders, randomized or not; for equal priors, so does every \
    nearest-neighbor decoder. The source breaks ties uniformly at random; here the decoder is \
    deterministic and breaks ties by any measurable choice, so the randomized rule of the source \
    is not itself covered. For distinct vectors, the conditional and the average error \
    probabilities are at most the sums of the pairwise terms of (21.58) and (21.59), and at \
    least the terms of (21.63) for any choice of one other message per message, which gives the \
    maxima of (21.64) and (21.65). The forms for equal priors, (21.60), (21.61), (21.66) and \
    (21.67), are the case where the logarithms cancel, and are not stated separately. The terms \
    are written with the normal distribution function Φ(-x) = Q(x). For two equally likely \
    vectors, distinct or not, the smallest unconditional error probability is exactly that of \
    (20.98); its two conditional equalities are not stated. The conditional bounds do not assume \
    positive priors or a measurable decoder; a message of prior probability zero then has the \
    score term log 0 = 0. The general theorem holds for any observation with densities, with \
    respect to any measure on any measurable space, and for any prior measure."

register_result "white-noise-detection-error-bounds" where
  title := "Error bounds for the correlation receiver in white Gaussian noise"
  topic := "information theory"
  sources := [
    { paper := Lapidoth2017,
      theorem := "(26.44) and (26.48): an upper and a lower bound on the conditional probability \
        of error, for signals in white Gaussian noise",
      locator := "Ch. 26, §26.6, (26.44), p. 633, and (26.48), p. 634, with the rule of §26.5, \
        Theorem 26.5.3 (i), p. 631" }
  ]
  theorems := [Cslib.IsWhiteNoise.correlationScore_error_bounds]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-97 (Claude Fable 5.2, authoring \
    fleet, not human review) checked the statement at f4c864a4e4644500112a4d53135eb049fe6a5596 \
    on 2026-12-24 against the second edition (Cambridge University Press), pp. 620-621, 631-634 \
    and 603-604 as page images, and pp. 88-89, 462-463 and 630 as extracted text. Accepted \
    deviations: deterministic tie-breaking, a receiver that need not be measurable, priors that \
    need not be positive or sum to one, no separate assumption that the noise is stationary in \
    law, and signals that only have to differ from the sent one. The statement is unchanged at \
    8477286dc8870337ec5a7e7c979588f3574a86e0. See \
    https://github.com/cslib-community/cslib-frontier/pull/22085#issuecomment-8044788882"
  scope := "For finitely many integrable signals bandlimited to W, in white Gaussian noise whose \
    density is N0/2 at the frequencies up to W. Stationarity in law is not assumed separately. \
    The receiver picks any message with the largest score of Theorem 26.5.3 (i): the logarithm \
    of the prior, plus 2/N0 times the correlation with the signal minus half its energy. If the \
    signal of the sent message differs from the others, then the probability of a wrong guess is \
    at most the sum in (26.44), and at least every term of it, which gives the maximum in \
    (26.48). The terms are written with the normal distribution function Φ(-x) = Q(x). The \
    source breaks ties uniformly at random; here the receiver is a deterministic function of the \
    waveform that breaks ties by any choice, so the randomized rule of the source is not itself \
    covered. The receiver need not be measurable. The priors need not be positive or sum to one; \
    a message of prior probability zero then has the score term log 0 = 0. That this receiver is \
    optimal among all receivers of the waveform, which is the claim of Theorem 26.5.3, is not \
    included, and neither are the bounds on the smallest error probability, (26.45) and (26.49)."
