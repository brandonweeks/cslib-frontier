/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Algorithms.LinearAlgebra.LinearCode
import CslibFrontier.Computability.Circuit.Arithmetic.LinearCode
import CslibFrontier.Foundations.Data.Code.BinaryOrthogonality
import CslibFrontier.Foundations.Data.Code.BoundedDecoding
import CslibFrontier.Foundations.Data.Code.HammingGenerator
import CslibFrontier.Foundations.Data.Code.IteratedPlotkin
import CslibFrontier.Foundations.Data.Code.LinearHadamard
import CslibFrontier.Foundations.Data.Code.LinearProjection
import CslibFrontier.Foundations.Data.Code.LongCode
import CslibFrontier.Foundations.Data.Code.MacWilliams
import CslibFrontier.Foundations.Data.Code.PlotkinConstruction
import CslibFrontier.Foundations.Data.Code.ProductGenerator
import CslibFrontier.Foundations.Data.Code.Subalphabet
import CslibFrontier.Foundations.Data.Code.WordPower
import CslibFrontierResults.Registry

/-!
# Linear codes in Essential Coding Theory

The chapter audit in `results/guruswami-rudra-sudan-2025.md` distinguishes the printed
statements, corrected variants and remaining runtime questions.
-/

register_result "grs-linear-representation" where
  title := "Representing a code by its smaller matrix"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Lemma 2.2.8, Proposition 2.3.3 and Exercises 2.9, 2.11",
      locator := "Chapter 2, pp. 36, 38, 46" }]
  theorems := [
    Cslib.Code.exists_generator_and_parityCheck,
    Cslib.Code.exists_min_matrix_representation,
    Cslib.Code.range_vecMulLinear_eq_parityCheckCode_iff]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "Given block length and dimension, the smaller matrix determines \
    the code. The rank condition in the orthogonality criterion \
    ensures equality of the two spaces."

register_result "grs-linear-arithmetic" where
  title := "Arithmetic formulas for encoding and detection"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Propositions 2.3.4–5 and Exercises 2.12–13",
      locator := "Chapter 2, pp. 38, 46" }]
  theorems := [
    Cslib.Circuits.Formula.eval_generator,
    Cslib.Circuits.Formula.eval_check_eq_zero_iff,
    Cslib.Circuits.Formula.cost_matrixRow]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "One multiplication and one addition per matrix entry. Constants \
    are coefficients. Zero comparisons are outside the field \
    operation count. No machine runtime is asserted."

register_result "grs-linear-uniformity" where
  title := "Uniform projections below the dual distance"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercises 2.10 and 2.14",
      locator := "Chapter 2, p. 46" }]
  theorems := [
    Cslib.Code.natCard_coordinate_fiber,
    Cslib.Code.natCard_projection_fiber_of_lt_dual_distance]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "Exact counts on finite fields for any coordinate with a nonzero \
    generator entry and any set of fewer positions than the dual \
    distance."

register_result "grs-linear-decoders" where
  title := "Bounded-distance search and binary syndrome decoding"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Algorithms 2.5.1–3 and Theorem 2.5.1 (correctness only)",
      locator := "Chapter 2, pp. 41–42" }]
  theorems := [
    Cslib.Code.decodeByFlip_eq_some_iff,
    Cslib.Code.decodeBySearch_eq_some_iff,
    Cslib.Code.decodeHamming_eq_some_iff]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "The general search enumerates edits with repetitions over a \
    complete alphabet. Unique decoding assumes twice the radius is \
    below distance. Syndrome zero leaves the word unchanged. The \
    machine runtime is open."

register_result "grs-linear-elimination" where
  title := "Solving rectangular field systems"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 2.7 (functional part)",
      locator := "Chapter 2, pp. 45–46" }]
  theorems := [
    Cslib.LinearAlgebra.eliminationCandidate_spec,
    Cslib.LinearAlgebra.solveField_eq_none_iff]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "Column elimination with a pivot row or free variable solves \
    consistent rectangular systems. Failure signals inconsistency, \
    not rank deficiency. No machine time bound."

register_result "grs-linear-recovery" where
  title := "Erasure decoding and message recovery"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercises 2.16 and 2.25 (functional parts)",
      locator := "Chapter 2, pp. 47, 49" }]
  theorems := [
    Cslib.Code.solveField_encode,
    Cslib.Code.decodeErasures_eq_some_iff]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "Independent rows give message recovery. Fewer erasures than \
    distance give unique recovery. No time bounds."

register_result "grs-systematic-hamming-generator" where
  title := "Systematic Hamming generation and projection"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercises 2.17(c) and 2.26 (projection only)",
      locator := "Chapter 2, pp. 47, 50" }]
  theorems := [
    Cslib.Code.existsUnique_hamming_column,
    Cslib.Code.card_hammingData_add,
    Cslib.Code.range_hamming_generator,
    Cslib.Code.recover_hamming_message]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "Unit columns are placed last. The message is the projection onto \
    the remaining coordinates. No machine time claim."

register_result "grs-word-powers" where
  title := "Tuple and parity powers of codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 2.18(1–2, 4–5)",
      locator := "Chapter 2, p. 48" }]
  theorems := [
    Cslib.Code.exists_block_expansion,
    Cslib.Code.exists_linear_block_expansion,
    Cslib.Code.tuplePower_parameters,
    Cslib.Code.parityPower_parameters]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "Symbol expansion uses a block bijection or extension-field basis. \
    Powers use nontrivial codes with finite minimum distance. Tuple \
    powering gives a general code with unchanged cardinality. Odd \
    binary parity powers preserve dimension and raise signed weight \
    imbalance to the corresponding power."

register_result "grs-iterated-plotkin" where
  title := "Parameters of iterated Plotkin codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 2.19(4), corrected",
      locator := "Chapter 2, p. 48" }]
  theorems := [
    Cslib.Code.finrank_iteratedPlotkin,
    Cslib.Code.iteratedPlotkin_diagonal,
    Cslib.Code.minDist_iteratedPlotkin]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "Binary codes at depth m have length 2^m. The recursion includes \
    order one and gives the full space at order m."

register_result "grs-plotkin-construction" where
  title := "Plotkin generators and decoding"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 2.19(1–3)",
      locator := "Chapter 2, p. 48" }]
  theorems := [
    Cslib.Code.range_vecMulLinear_plotkin,
    Cslib.Code.finrank_range_plotkinMap,
    Cslib.Code.minDist_range_plotkinMap,
    Cslib.Code.decodePlotkin_eq]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "Two linear codes over the same field. The decoder uses the two \
    assumed constituent decoders and returns the pair of component \
    words."

register_result "grs-product-generator" where
  title := "Generating product codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 2.20 (generator identity)",
      locator := "Chapter 2, p. 49" }]
  theorems := [
    Cslib.Code.range_vecMulLinear_kronecker]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "The Kronecker generator spans the code with both slice \
    constraints, with index order transposed from the book. No \
    polynomial runtime claim."

register_result "grs-hadamard-linear" where
  title := "Generalized Hadamard codes and puncturing"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercises 2.22 (corrected) and 2.34",
      locator := "Chapter 2, pp. 49–50" }]
  theorems := [
    Cslib.Code.finrank_linearHadamard,
    Cslib.Code.minDist_linearHadamard,
    Cslib.Code.exists_punctureLinear_linearHadamard]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "The all-column matrix is a generator, correcting the printed \
    parity-check description. Distance requires positive message \
    dimension. Distinct coordinates embed into the full space."

register_result "grs-sixary" where
  title := "Six-letter codes from projective Hamming checks"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 2.23",
      locator := "Chapter 2, p. 49" }]
  theorems := [
    Cslib.Code.exists_sixary_distance_three]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "For r at least two, length (7^r - 1)/6, size at least 6^n / 7^r \
    and distance at least three. No optimality claim."

register_result "grs-decoder-boost" where
  title := "Extending a decoder by enumerating edits"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 2.27 (corrected variant)",
      locator := "Chapter 2, p. 50" }]
  theorems := [
    Cslib.Code.length_editBall,
    Cslib.Code.boostDecoder_eq_some]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "The printed n+c is impossible in general. The e+c variant needs \
    disjoint enlarged balls, a complete alphabet and a total \
    codeword-valued decoder. The list length counts candidates, not \
    time."

register_result "grs-repetition-duality" where
  title := "Sharp generator weight and self-orthogonality"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercises 2.28, 2.31, 2.32 (corrected) and 2.33(2)",
      locator := "Chapter 2, p. 50" }]
  theorems := [
    Cslib.Code.exists_generator_weight_eq,
    Cslib.Code.inf_orthogonal_eq_bot,
    Cslib.Code.range_repetitionEncode_le_orthogonal,
    Cslib.Code.dotProduct_hadamardCode_eq_zero,
    Cslib.Code.orthogonal_range_repetitionEncode_two]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "Positive dimension and distance for sharpness. Ordered fields \
    have trivial intersection with the dual. Even binary repetition \
    is self-orthogonal and doubling is self-dual. Binary Hadamard \
    orthogonality needs at least three message bits."

register_result "grs-long-code" where
  title := "Distance and maximality of the long code"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 2.35",
      locator := "Chapter 2, p. 51" }]
  theorems := [
    Cslib.BitString.longCode_injective,
    Cslib.BitString.minDist_range_longCode,
    Cslib.BitString.exists_puncture_longCode,
    Cslib.BitString.card_le_two_pow_of_distinct_columns]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "The labels may be any finite type. Distinct columns give a \
    puncturing. The half-length distance requires at least two \
    labels."

register_result "grs-binary-macwilliams" where
  title := "Coordinatewise MacWilliams transform"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 2.36(1–4)",
      locator := "Chapter 2, p. 51" }]
  theorems := [
    Cslib.Code.wordMonomial_add_sub,
    Cslib.Code.sum_wordMonomial_add_sub,
    Cslib.Code.wordMonomial_one_const,
    Cslib.Code.sum_pow_hammingNorm_orthogonal]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_check compared the definitions and statements \
    with the 26 August 2025 draft. The scope records deviations and resource limits."
  scope := "Identities evaluated at arbitrary real weights. The ordinary \
    specialization is termwise. The rational form excludes z = -1."
