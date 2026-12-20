/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes

/-!
# Generator matrices of cyclic codes
-/

register_result "cyclic-generator-matrix" where
  title := "Shifted generator rows encode polynomial multiples and give the code dimension"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Equations (8.2) and (8.3)", locator := "Ch. 8, §8.2, p. 245" }
  ]
  theorems := [
    Cslib.Code.BerlekampMasseyBCHForney.wordToPolyF_vecMul_cyclicGeneratorMatrix,
    Cslib.Code.BerlekampMasseyBCHForney.range_vecMulLinear_cyclicGeneratorMatrix,
    Cslib.Code.BerlekampMasseyBCHForney.rank_cyclicGeneratorMatrix,
    Cslib.Code.BerlekampMasseyBCHForney.finrank_cyclicCodeOfGen
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex GPT-6 agents within the authoring fleet checked Roth, \
    Introduction to Coding Theory, Cambridge 2006, corrected reprint 2007, Ch. 2, pp. 26–29 \
    and Ch. 8, pp. 242–247. Agent codex-parity-source-1 verified coefficient order, encoding \
    and dimension in (8.2)–(8.3). Agent codex-generator-source-5 rechecked all four statements \
    including the semiring range and integral-domain dimension generalizations. See \
    https://github.com/cslib-community/cslib-frontier/pull/19049#issuecomment-7879197035"
  scope := "Multiplication by the shifted rows computes ordinary polynomial multiplication \
    over a semiring. The code of multiples of g is defined over a commutative semiring. \
    Without zero divisors this code equals the row space. Over an integral domain, \
    for nonzero g both the matrix rank and the module rank of the code are n minus \
    deg g, truncated at zero. \
    Roth takes a monic divisor of X^n - 1 and displays the matrix for positive dimension. \
    Without the divisibility condition the polynomial code need not be cyclic."
