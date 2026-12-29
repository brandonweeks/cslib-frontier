/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Algebra.Polynomial.Krawtchouk
import CslibFrontier.Foundations.Combinatorics.BalancedIntegerSquares
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDSGenerator
import CslibFrontier.Foundations.Data.Code.CoveringRadiusBounds
import CslibFrontier.Foundations.Data.Code.PerfectCodePrimeLength
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
import CslibFrontier.Probability.Coding.Bhattacharyya
import CslibFrontier.Probability.Coding.ErrorDetection

/-!
# Problems from Roth's Chapter 4
-/

register_result "mds-generator-column-independence" where
  title := "Generator-column criterion for MDS codes"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.1(1)", locator := "Ch. 4, p. 119" }]
  theorems := [Cslib.Code.MacWilliamsGleason.isMDSCode_range_vecMulLinear_iff]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. Injectivity of the generator \
    means full row rank, so k is the dimension of the code."
  scope := "A linear code presented by an injective generator is MDS exactly when each \
    selection of k generator columns is linearly independent."

register_result "perfect-code-prime-length-order" where
  title := "Multiplicative order condition for perfect codes of prime length"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.7", locator := "Ch. 4, pp. 120–121" }]
  theorems := [Cslib.Code.TietavainenGolay.orderOf_dvd_sub_of_isPerfectCode_prime_length,
    Cslib.Code.TietavainenGolay.orderOf_two_zmod_twenty_three_dvd_sub_iff,
    Cslib.Code.TietavainenGolay.orderOf_three_zmod_eleven_dvd_sub_iff]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. The explicit radius \
    restriction excludes the radius-n singleton case. The examples classify \
    dimensions satisfying the necessary condition."
  scope := "The code can be any perfect code of size q^k and radius less than its \
    prime length n. For n coprime to q the order of q modulo n divides n−k. \
    The restriction on radius holds automatically for a perfect code with at \
    least two words."

register_result "repetition-and-hamming-covering-radii" where
  title := "Exact covering radii for repetition and Hamming codes"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(1)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.hammingCoveringRadius_repetition,
    Cslib.Code.hammingCoveringRadius_projectiveHamming]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. The projective columns are \
    those of the ordinary Hamming code in Example 2.9, p. 32."
  scope := "For the repetition code the radius is n−ceil(n/q). For the projective Hamming \
    code it is one, with a positive number of check rows."

register_result "code-sphere-covering-bound" where
  title := "Sphere-covering bound for finite codes"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(2)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.pow_le_card_mul_sum_choose_of_hammingCoveringRadius_le]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. The Hamming ball volume is \
    expanded as its binomial sum. The source takes the exact covering radius."
  scope := "For every finite code of covering radius at most r, its size times the \
    volume of a radius-r ball is at least the size of the ambient word space."

register_result "perfect-code-covering-radius-equality" where
  title := "Lower bound on the covering radius and characterization of equality"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(3)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.minDist_le_two_mul_add_one_of_hammingCoveringRadius_le,
    Cslib.Code.minDist_eq_two_mul_add_one_iff_isPerfectCode]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. The formula d≤2r+1 is \
    equivalent to the source inequality. The minimum distance of codes with at \
    most one word is infinite in Lean, so the endpoints assume at least two \
    words."
  scope := "If r bounds the covering radius of a code with at least two words, its \
    minimum distance d is at most 2r+1, with equality exactly for r-perfect \
    codes."

register_result "code-covering-radius-redundancy" where
  title := "Redundancy bounds the covering radius of a linear code"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(4)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.hammingCoveringRadius_le_card_sub_finrank]
  corollaries := [Cslib.Code.hammingCoveringRadius_le_rank_parityCheck]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. Rank-nullity identifies the \
    rank of the parity check with the redundancy."
  scope := "A linear code presented by a surjective parity-check map has covering \
    radius at most the rank of the parity-check matrix."

register_result "code-covering-radius-coset-leaders" where
  title := "Covering radius from minimum-weight coset representatives"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(5)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.hammingCoveringRadius_eq_iSup_iInf_hammingNorm]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. Taking the quotient map as \
    the label map recovers the source's cosets. Attainability ensures each \
    fiber is nonempty."
  scope := "The covering radius is the supremum over attainable coset labels of the \
    minimum Hamming weight in each fiber. For finite alphabets the supremum is \
    a maximum."

register_result "code-covering-radius-column-count" where
  title := "Covering radius from the number of parity-check columns"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(6)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.hammingCoveringRadius_le_iff_exists_column_sum]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. The source uses a full-row- \
    rank parity-check matrix, expressed as surjectivity of the associated \
    linear map."
  scope := "The covering radius is the least r such that every syndrome is a linear \
    combination of at most r columns of the parity-check matrix."

register_result "covering-radius-maximal-code" where
  title := "Covering radius of a code maximal for its distance constraint"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(7)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.hammingCoveringRadius_le_of_maximal]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. At threshold r=d−1, the \
    maximality hypothesis is that every insertion drops the minimum distance \
    below d."
  scope := "If the minimum distance exceeds r and every insertion of a new word \
    reduces the minimum distance to at most r, the covering radius is at most \
    r."

register_result "covering-radius-parity-check-extension" where
  title := "Covering radius from failure of parity-check extension"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.13(8)", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.hammingCoveringRadius_le_of_append_column]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. At r=d−2, the hypotheses say \
    that every parity-check column extension lowers the distance below d."
  scope := "If every appended column lowers the original minimum distance from at least r+2 \
    to at most r+1, then the original covering radius is at most r."

register_result "ternary-length-thirteen-optimal-cover" where
  title := "Optimal radius-one covering at ternary length thirteen"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.14", locator := "Ch. 4, p. 123" }]
  theorems := [Cslib.Code.isLeast_card_coveringRadius_one_ternary_length_thirteen]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. One word represents each \
    form. Correctly guessing at least twelve outcomes means distance at most \
    one."
  scope := "The least number of words needed to cover every ternary word of length \
    thirteen within radius one is 3^10. The witness is a ternary Hamming code."

register_result "krawtchouk-alternative-binomial-form" where
  title := "Alternative binomial formula for the Krawtchouk values"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.16", locator := "Ch. 4, p. 124" }]
  theorems := [Cslib.ForMathlib.Polynomial.eval_krawtchoukPoly_natCast_alternative]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. The two binomial \
    coefficients and both powers agree term by term with the printed formula."
  scope := "At integer positions w≤n, the value of the Krawtchouk polynomial has the \
    alternative expansion over any characteristic-zero field."

register_result "macwilliams-alternative-binomial-moment" where
  title := "Alternative MacWilliams binomial moment identity"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.17", locator := "Ch. 4, p. 124" }]
  theorems := [Cslib.Code.MacWilliamsGleason.macwilliams_weightCount_binomial_moment]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. The dual cardinality \
    clears the source factor q^(k−r). The binomial coefficient vanishes beyond i=r."
  scope := "The binomial moment of the weight distribution is given by a weighted moment \
    of the dual distribution, with both sides expressed over the integers."

register_result "qary-symmetric-linear-code-bhattacharyya" where
  title := "Bhattacharyya weight-enumerator bound for linear codes"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.19", locator := "Ch. 4, p. 125" }]
  theorems := [Cslib.Code.memorylessError_qarySymmetric_le_bhattacharyya]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. The sum is the ordinary \
    weight enumerator with its constant term removed. The ML condition admits \
    ties."
  scope := "The stated bound applies to every transmitted codeword over the memoryless \
    q-ary symmetric channel, and hence also to the average or maximum error."

register_result "qary-symmetric-linear-code-misdetection" where
  title := "Undetected-error probability from the homogeneous weight enumerator"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.20", locator := "Ch. 4, pp. 125–126" }]
  theorems := [Cslib.Code.qarySymmetric_toOuterMeasure_undetected_eq_weightCount]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. The event is acceptance of \
    a wrong codeword. The common value per transmitted word gives the source \
    maximum."
  scope := "Over the memoryless q-ary symmetric channel the undetected-error \
    probability is the evaluated homogeneous weight enumerator minus the zero- \
    noise probability."

register_result "balanced-integer-quadratic-cost" where
  title := "Minimum quadratic cost at a prescribed integer sum"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.26(1)", locator := "Ch. 4, p. 129" }]
  theorems := [Cslib.ForMathlib.isLeast_sum_sq_sub_of_sum_eq]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. The minimum is in the first \
    printed form. The proof constructs the balanced tuple."
  scope := "For sum mc−t, the minimum quadratic cost is m(c−v)^2+2(v−c)t+t."

register_result "balanced-integer-quadratic-cost-adjacent" where
  title := "Adjacent prescribed sums for the minimum quadratic cost"
  topic := "coding theory"
  sources := [{ paper := Roth2006, theorem := "Problem 4.26(2)", locator := "Ch. 4, p. 129" }]
  theorems := [Cslib.ForMathlib.isLeast_integerSquareCosts_le_pred_iff]
  review := .agentReviewed
  reviewNote := "Separate primary-source check by source_check. The printed threshold includes \
    a floor around v+1/2, which is also present in Lean."
  scope := "The adjacent minimum cost is nonincreasing at the step to s exactly when \
    s≤m⌊v+1/2⌋. The global largest-minimizer consequence is not part of this endpoint."
