/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.RootParityCheck

/-!
# Generators and check matrices from prescribed roots
-/

register_result "cyclic-root-generator" where
  title := "Generator from roots"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Root characterization",
      locator := "Ch. 8, §8.3, pp. 248–250" }
  ]
  theorems := [
    Cslib.Code.rootGenerator_dvd_iff,
    Cslib.Code.aeval_rootGenerator_eq_zero_iff,
    Cslib.Code.rootGenerator_rootSet,
    Cslib.Code.rootGenerator_dvd_X_pow_sub_one,
    Cslib.Code.exists_rootGenerator_eq,
    Cslib.Code.natDegree_rootGenerator,
    Cslib.Code.natDegree_rootGenerator_le
  ]
  review := .agentReviewed
  reviewNote := "Independent agent codex-root-checks-source-1 (Codex GPT-6, authoring fleet) \
    checked Roth, Introduction to Coding Theory, Cambridge 2006, corrected reprint 2007, \
    printed pp. 248–250. See the statement comparison at \
    https://github.com/brandonweeks/cslib-frontier/commit/b858b5973e51b5021d5afa36297cc158a62d5036"
  scope := "For any field extension, the product of distinct minimal polynomials \
    tests vanishing on a finite set of roots. It recovers any monic separable \
    polynomial splitting there from its roots. For n-th roots of unity this \
    product divides X^n - 1. For algebraic extensions one representative per \
    conjugacy class suffices and the degree is the sum of the degrees of the distinct \
    factors. For t classes in an extension of degree m, the degree is at most t times m."

register_result "cyclic-root-checks" where
  title := "Power checks expanded in a field basis"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Expanded check matrix",
      locator := "Ch. 8, §8.3, pp. 249–250" }
  ]
  theorems := [
    Cslib.Code.syndrome_rootParityCheck,
    Cslib.Code.parityCheckCode_rootParityCheck,
    Cslib.Code.rank_rootParityCheck
  ]
  review := .agentReviewed
  reviewNote := "Independent agent codex-root-checks-source-1 (Codex GPT-6, authoring fleet) \
    checked Roth, Introduction to Coding Theory, Cambridge 2006, corrected reprint 2007, \
    printed pp. 248–250. See the statement comparison at \
    https://github.com/brandonweeks/cslib-frontier/commit/b858b5973e51b5021d5afa36297cc158a62d5036"
  scope := "Expanding power checks in a basis cuts out precisely the multiples of \
    the product of distinct minimal polynomials over any field extension. For roots of \
    unity of order dividing n, the code is cyclic. For an algebraic extension the \
    rank is the lesser of n and the degree of the product. Rows may be redundant."
