/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.AlternantDualWeight

/-!
# Weights in the duals of primitive alternant codes
-/

register_result "alternant-dual-weight-window" where
  title := "Weights in the dual of a singly-extended normalized primitive alternant code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorem 5.4",
      locator := "Ch. 5, Notes (Section 5.5), pp. 180–181" }
  ]
  theorems := [Cslib.Code.weight_mem_orthogonal_alternantCode,
    Cslib.Code.le_hammingNorm_of_mem_orthogonal_alternantCode]
  corollaries := [Cslib.Code.mem_orthogonal_alternantCode_id_one]
  review := .agentReviewed
  reviewNote := "REVIEW_NOTE_W"
  scope := "Let E be a finite field containing ZMod p and C the alternant code over ZMod p with \
    locators all elements of E, multipliers 1 and designed distance D (Roth's \
    singly-extended normalized primitive alternant code). Every word c of C^⊥ is \
    constant or satisfies |(p − 1)|E|/p − w(c)| ≤ (D − 1)(p − 1)√|E|/p and every nonzero \
    word has weight at least (p − 1)/p · (|E| − (D − 1)√|E|). Roth writes |E| = p^m; \
    constants are his multiples of the all-one vector. The proof uses the library's \
    Carlitz–Uchiyama bound for the canonical trace character only at multiples a ∈ \
    GF(p)*. Roth's printed Theorem 5.3 puts the Artin–Schreier condition on u for every \
    nontrivial character x ↦ ω^(T(μx)); it should be on μu. Theorem 5.4 uses only μ ∈ \
    GF(p)*, where the two agree."

register_result "alternant-dual-weight-window-narrow" where
  title := "Weights in the dual of a narrow-sense primitive alternant code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Corollary 5.5",
      locator := "Ch. 5, Notes (Section 5.5), p. 181" }
  ]
  theorems := [Cslib.Code.weight_mem_orthogonal_alternantCode_narrow]
  review := .agentReviewed
  reviewNote := "REVIEW_NOTE_N"
  scope := "Let E be a finite field containing ZMod p and C the alternant code over ZMod p whose \
    locators and multipliers are the nonzero elements of E, with designed distance D \
    (Roth's narrow-sense primitive alternant code). Every nonzero word c of C^⊥ \
    satisfies |(p − 1)|E|/p − w(c)| ≤ D(p − 1)√|E|/p. Roth derives it by shortening the \
    dual code of Theorem 5.4; here a dual word is extended by 0 to the singly-extended \
    code with designed distance D + 1. The corollary's closing distance bound is not \
    stated separately."
