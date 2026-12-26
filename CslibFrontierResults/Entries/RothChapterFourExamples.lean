/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.BCHCode
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Code.SimplexWeightEnum
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
import CslibFrontier.Probability.Coding.QaryGallager

/-!
# Worked formulas from Roth's Chapter 4
-/

register_result "distance-five-binary-sphere-packing" where
  title := "Binary sphere packing for minimum distance at least five"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 4.3", locator := "Ch. 4, §4.2, pp. 96–97" }
  ]
  theorems := [Cslib.Code.add_two_mul_le_of_binary_distance_five]
  review := .agentReviewed
  reviewNote := "Independent source check by Codex agent roth_examples_source, separate context, \
    against Roth 2006, Ch. 4 pp. 96–97. The source uses sphere packing at radius two. \
    Lean allows size at least 2^k and includes lengths zero and one."
  scope := "At length 2^m−1, a binary code of size at least 2^k and minimum distance at least five \
    has k+2m≤2^m."

register_result "distance-five-binary-linear-existence" where
  title := "Existence of binary linear codes of minimum distance at least five"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 4.3", locator := "Ch. 4, §4.2, pp. 96–97" }
  ]
  theorems := [Cslib.Code.exists_binary_linear_code_distance_five]
  review := .agentReviewed
  reviewNote := "Independent source check by Codex agent roth_examples_source, separate context, \
    against Roth 2006, Ch. 4 pp. 96–97 and the narrow-sense BCH construction in Ch. 3, §3.8, \
    pp. 68–69. The endpoint states the numerical parameters. Its proof uses the BCH code \
    as a witness for positive m. At length zero the zero code has infinite minimum distance."
  scope := "At length 2^m−1, a binary linear code exists with minimum distance at least five \
    and at most 2m redundant coordinates."

register_result "simplex-weight-enumerator" where
  title := "The weight enumerator of a simplex code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 4.4", locator := "Ch. 4, §4.4, p. 99" }
  ]
  theorems := [Cslib.Code.MacWilliamsGleason.homWeightEnum_simplexCode]
  review := .agentReviewed
  reviewNote := "Independent source check by Codex agent roth_examples_source, separate context, \
    against Roth 2006, Ch. 4 p. 99 and Ch. 2 pp. 32–33. The homogeneous expression gives Roth's \
    enumerator by setting X = 1. The coordinate order is arbitrary, and Lean includes degenerate \
    dimension zero."
  scope := "For a dimension-m q-ary simplex code of length n, the homogeneous enumerator is \
    X^n + (q^m − 1) X^(n−d) Y^d, where d = q^(m−1). The code uses normalized projective \
    points. An equivalence puts those points in an arbitrary finite coordinate order."

register_result "hamming-code-weight-enumerator" where
  title := "The weight enumerator of a Hamming code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 4.5", locator := "Ch. 4, §4.4, p. 101" }
  ]
  theorems := [Cslib.Code.MacWilliamsGleason.homWeightEnum_hammingCode]
  corollaries := [Cslib.Code.MacWilliamsGleason.orthogonal_simplexCode]
  review := .agentReviewed
  reviewNote := "Independent source check by Codex agent roth_examples_source, separate context, \
    against Roth 2006, Ch. 4 p. 101 and Ch. 2 p. 32. The check opened the normalized-projective \
    parity-check kernel and matched the formula after setting X = 1 and clearing q^m. The \
    binary specialization is a consequence. Lean also permits the degenerate small dimensions."
  scope := "For the Hamming parity-check code with m rows, one column is used per normalized \
    projective point, in any order. Its homogeneous weight enumerator times q^m is \
    A^n + (q^m − 1) A^(n−d) B^d, where A = X + (q−1)Y, B = X−Y and d = q^(m−1)."

register_result "qary-symmetric-gallager-exponent" where
  title := "Gallager's optimized exponent for the q-ary symmetric channel"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 4.7", locator := "Ch. 4, Notes, pp. 145–146" }
  ]
  theorems := [Cslib.Code.gallagerRateExponent_qarySymmetric_eq_linear,
    Cslib.Code.gallagerRateExponent_qarySymmetric_of_critical_le]
  corollaries := [Cslib.Code.gallagerExponent_qarySymmetric_le_uniform,
    Cslib.Code.gallagerExponent_qarySymmetric_uniform,
    Cslib.Code.gallagerCriticalCrossover_eq]
  review := .agentReviewed
  reviewNote := "Independent source check by Codex agent roth_examples_source, separate context, \
    against Roth 2006, Ch. 4 pp. 145–146 and Ch. 1 pp. 4–5. The review matched the uniform \
    input optimization, critical crossover, entropy inverse and two rate formulas. Lean uses \
    nats, also includes negative rates in the low branch, and includes the upper endpoint in \
    each branch. Under Lean’s totalized real operations, the uniform-input finite-sum identity \
    extends to every real parameter. The optimization remains on [0,1]. The explicit optimizing \
    parameter and the numerical plot remain outside the formalized formulas. Lean also includes \
    the endpoint channels p = 0 and p = 1 in the linear branch, and p = 0 and p = 1−1/q in \
    the higher-rate branch."
  scope := "The diagonal channel mass is 1−p and each other output has mass p/(q−1). With rate \
    and exponent in nats per use, the optimized exponent uses parameter one below the critical \
    rate, giving log q − 2 log(sqrt(1−p) + sqrt(p(q−1))) − R. From the critical rate to capacity \
    it is binary relative entropy from the inverse-entropy crossover to p. The higher-rate \
    formula holds on 0 ≤ p ≤ 1−1/q. The finite additive alphabet realizes the symmetric law."

register_result "perfect-code-exact-odd-distance" where
  title := "The minimum distance of a perfect code is odd"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 4.6", locator := "Ch. 4, Problems, p. 120" }
  ]
  theorems := [Cslib.Code.TietavainenGolay.exists_codeWordDist_eq_of_isPerfectCode,
    Cslib.Code.TietavainenGolay.minDist_of_isPerfectCode]
  review := .agentReviewed
  reviewNote := "Independent source check by Codex agent roth_examples_source, separate context, \
    against Roth 2006, Ch. 4 pp. 96 and 120 and Ch. 1 p. 6. The Lean unique-covering predicate \
    is equivalent to equality in sphere packing, and the source defines minimum distance \
    for codes with at least two words."
  scope := "For a finite code with at least two words whose radius-e balls partition the alphabet \
    space, every distinct pair is at distance at least 2e+1 and some pair is at that distance."
