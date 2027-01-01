/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Computability.PolyTime.Code.ExplicitGenerator
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CliqueCoverCapacity
import CslibFrontier.Probability.BitString.BernoulliCompression
import CslibFrontier.Probability.BitString.BinarySymmetricChannel.Distance
import CslibFrontier.Probability.Coding.EliasProduct
import CslibFrontier.Probability.Coding.ErasureReliability
import CslibFrontier.Probability.Coding.PrefixRate
import CslibFrontier.Probability.Coding.QuadraticExponent
import CslibFrontier.Probability.Coding.SixCycleSource
import CslibFrontier.Probability.Coding.SymmetricChannelCapacity
import CslibFrontier.Probability.Coding.SyndromeCompression
import CslibFrontier.Probability.Coding.ZChannel
import CslibFrontier.Probability.Coding.ZeroError
import CslibFrontierResults.Registry

/-!
# Essential Coding Theory, Chapter 6

See `results/guruswami-rudra-sudan-2025.md` for the existing channel coding results,
endpoint corrections and remaining exercises.
-/

register_result "grs-explicit-generators" where
  title := "Polynomial-time generator access for prime-length Reed–Solomon codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Definitions 6.3.4–5 and Exercise 6.9",
      locator := "Chapter 6, pp. 127, 130" }]
  theorems := [
    Cslib.Code.IsStronglyExplicitGenerator.explicit,
    Cslib.Code.stronglyExplicitGenerator_powMod,
    Cslib.Code.powMod_eq_reedSolomonEncode_single]
  review := .recorded
  scope := "Generator descriptions with natural-number entries. Binary access uses the length \
    and two indices. Full enumeration requires unary-computable dimension. The example \
    uses all residues of a prime field in order."

register_result "grs-stochastic-distance" where
  title := "Worst-case correction and necessary distance on the binary channel"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Proposition 6.4.1 and Exercise 6.5",
      locator := "Chapter 6, pp. 128–129" }]
  theorems := [
    Cslib.BitString.decodingError_le_exp_of_corrects,
    Cslib.BitString.pow_odds_le_add_decodingError,
    Cslib.BitString.eventually_hammingDist_lower_of_decodingError]
  review := .recorded
  scope := "Exponential error for correction up to p plus positive slack. The reverse \
    implication requires positive crossover below one half. The exponent uses natural \
    logarithms."

register_result "grs-symmetric-postprocessing" where
  title := "High crossover and information capacity of symmetric channels"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercises 6.2 and 6.6",
      locator := "Chapter 6, pp. 129" }]
  theorems := [
    Cslib.Code.exists_qarySymmetric_postprocess,
    Cslib.Code.infoCapacity_qarySymmetric]
  review := .recorded
  scope := "Exact block law after independent symbol replacement above the uniform crossover. \
    Single-use information capacity in bits for finite nontrivial additive groups. No \
    sampler runtime or general operational coding theorem."

register_result "grs-quadratic-exponent" where
  title := "Quadratic reliability exponent for linear codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercises 6.3–4",
      locator := "Chapter 6, pp. 129" }]
  theorems := [
    Cslib.Code.exists_pos_sq_le_qaryInnerExponent,
    Cslib.Code.exists_linear_qarySymmetric_error_le_quadratic]
  review := .recorded
  scope := "Every positive rate gap gives an error upper bound with exponent proportional to \
    its square. The constant depends only on the field size and crossover below the \
    uniform threshold. The binary case uses the field of two elements."

register_result "grs-erasure-reliability" where
  title := "Linear codes with small maximal erasure error"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.7(4)",
      locator := "Chapter 6, pp. 129–130" }]
  theorems := [
    Cslib.Code.exists_linear_erasure_error_le_exp]
  review := .recorded
  scope := "Uniform exponential error bound for every positive length and rate bounded away \
    from retention, with retention strictly between zero and one. Uses a fixed- \
    dimension subspace ensemble."

register_result "grs-z-channel" where
  title := "Information capacity of the half-flip Z-channel"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.8",
      locator := "Chapter 6, pp. 130" }]
  theorems := [
    Cslib.Probability.PMF.mutualInfo_halfZChannel,
    Cslib.Probability.PMF.infoCapacity_halfZChannel]
  review := .recorded
  scope := "Single-use mutual information is maximized at input bias two fifths, giving log \
    base two of five fourths. A block coding theorem for this asymmetric channel \
    remains open."

register_result "grs-bernoulli-compression" where
  title := "Lossless Bernoulli compression"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.10",
      locator := "Chapter 6, pp. 130–131" }]
  theorems := [
    Cslib.BitString.exists_lossless_bernoulli_lt,
    Cslib.BitString.eventually_exists_lossless_bernoulli]
  review := .recorded
  scope := "All-input recovery with expected length below block entropy plus one bit and every \
    rate above entropy."

register_result "grs-six-cycle" where
  title := "Entropy rate of the six-cycle source"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.12",
      locator := "Chapter 6, pp. 131" }]
  theorems := [
    Cslib.Probability.PMF.SixCycle.neighbor_spec,
    Cslib.Probability.PMF.SixCycle.walk_succ,
    Cslib.Probability.PMF.SixCycle.tendsto_entropy_walk]
  review := .recorded
  scope := "From a fixed start the first label is known. Entropy per subsequent symbol tends \
    to two thirds."

register_result "grs-elias-products" where
  title := "Hamming product parameters and the two-row error bound"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.13",
      locator := "Chapter 6, pp. 131" }]
  theorems := [
    Cslib.Code.hamming_rate_product_lower,
    Cslib.Code.tendsto_hamming_distance_product,
    Cslib.Code.two_bad_rows_le,
    Cslib.Code.tendsto_elias_error]
  review := .recorded
  scope := "Numerical parameter products, independent row failure bound and convergence under \
    the indicated recurrence. Instantiating these with the recursive tensor encoder \
    and decoder remains open."

register_result "grs-zero-error" where
  title := "Zero-error block codes and strong graph powers"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.14(1)",
      locator := "Chapter 6, pp. 131–132" }]
  theorems := [
    Cslib.Code.confusionGraph_pi,
    Cslib.Code.exists_zero_error_iff_isIndepSet,
    Cslib.Code.isGreatest_zero_error_card,
    Cslib.Code.tendsto_zero_error_rate]
  review := .recorded
  scope := "Exact maximum cardinality and its limiting normalized logarithm for a finite \
    channel."

register_result "grs-syndrome-compression" where
  title := "Linear syndrome compression"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.11",
      locator := "Chapter 6, pp. 130–131" }]
  theorems := [
    Cslib.Code.exists_syndrome_compression]
  review := .recorded
  scope := "A deterministic compressor and decompressor preserve the maximal-error upper bound \
    of an injective linear code for additive noise. Runtime remains open."

register_result "grs-six-cycle-prefix" where
  title := "Optimal prefix rate of the six-cycle source"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.12",
      locator := "Chapter 6, pp. 131" }]
  theorems := [
    Cslib.Probability.Coding.optimalPrefixLength_bounds,
    Cslib.Probability.Coding.tendsto_optimalPrefixLength_sixCycle]
  review := .recorded
  scope := "The optimal expected length per subsequent symbol tends to two thirds for binary \
    prefix-free coding on the support."

register_result "grs-clique-cover-capacity" where
  title := "Clique partitions and four-cycle capacity"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.14(2–3)",
      locator := "Chapter 6, pp. 131–132" }]
  theorems := [
    SimpleGraph.indepNum_strongPow_le_of_colorable_compl,
    SimpleGraph.shannonCapacity_cycleGraph_four]
  review := .recorded
  scope := "A complement coloring gives the upper bound at each length. The four-cycle has \
    graph capacity two."
