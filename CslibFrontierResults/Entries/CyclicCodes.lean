/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.CyclicParityCheck

/-!
# Generator and parity-check matrices of cyclic codes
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
  reviewNote := "Independent agent codex-parity-source-1 (Codex GPT-6, authoring fleet) read \
    Roth, Introduction to Coding Theory, Cambridge 2006, Ch. 2, pp. 26–29 and Ch. 8, \
    pp. 242–247. Checked the ascending coefficient order, row-vector encoding and dimension \
    relation between (8.2) and (8.3). See the source check at \
    https://github.com/cslib-community/cslib-frontier/pull/19049#issuecomment-7879197035"
  scope := "Multiplication by the shifted rows computes ordinary polynomial multiplication \
    over a semiring. The code of multiples of g is defined over a commutative semiring. \
    Over an integral domain this code is the row space, and for nonzero g the rank is \
    n minus deg g, truncated at zero. Over a field this is also the code dimension. \
    Roth takes a monic divisor of X^n - 1 and displays the matrix for positive dimension. \
    Without the divisibility condition the polynomial code need not be cyclic."

register_result "cyclic-parity-check-matrix" where
  title := "Parity-check matrix of a cyclic code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Proposition 8.3", locator := "Ch. 8, §8.2, p. 246" }
  ]
  theorems := [
    Cslib.Code.parityCheckCode_cyclicParityCheck,
    Cslib.Code.rank_cyclicParityCheck
  ]
  review := .agentReviewed
  reviewNote := "Independent agent codex-parity-source-1 (Codex GPT-6, authoring fleet) read \
    Roth, Introduction to Coding Theory, Cambridge 2006, Ch. 2, pp. 26–29 and Ch. 8, \
    pp. 242–247. Checked the check polynomial, shifts, syndrome and right kernel, \
    including (8.4). See the source check at \
    https://github.com/cslib-community/cslib-frontier/pull/19049#issuecomment-7879197035"
  scope := "Over any field, for every n and g h = X^n - 1, the n - deg h shifted rows \
    of descending coefficients of h have kernel exactly the words divisible by g in \
    ascending coefficient order. At n = 0 both codes contain only the empty word. \
    Roth takes g monic and n positive. Scaling g by a nonzero scalar \
    inversely scales the matrix, preserving its kernel. This includes zero and full codes. \
    The rank formula holds for every nonzero h over an integral domain."
