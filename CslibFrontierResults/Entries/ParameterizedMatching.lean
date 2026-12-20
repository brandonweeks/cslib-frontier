/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.ParameterizedMatching.Basic
import CslibFrontier.Algorithms.Lean.ParameterizedMatching.Search
import CslibFrontier.Algorithms.Lean.ParameterizedMatching.Compatible

/-!
# Parameterized pattern matching and compatibility-tolerant matching
-/

section
open Cslib.Algorithms.Lean.ParameterizedMatching

register_result "baker-prev-encoding-equivalence" where
  title := "Baker's prev encoding characterizes parameterized string equivalence"
  topic := "string algorithms"
  sources := [
    { paper := Baker1996, theorem := unverified,
      locator := "Section 2, pp. 28–42" }
  ]
  theorems := [
    pPrevEncode_eq_iff_isPMatch,
    isPMatch_iff_exists_perm,
    isPMatch_iff_exists_equiv,
    getElem_pPrevEncode_drop
  ]
  corollaries := [
    prevEncode_eq_iff_isIsomorph,
    isIsomorph_iff_exists_perm
  ]
  scope := "Over arbitrary static alphabet σ and potentially distinct parameter alphabets α, β \
    with decidable parameter equality, pPrevEncode u = pPrevEncode v holds iff IsPMatch u v; \
    when α = β (finite or infinite), IsPMatch u v holds iff some global permutation \
    π : Equiv.Perm α renames parameters of u to v while fixing static symbols. Suffix \
    restriction t.drop s clips prev offsets exceeding the local index k to 0. Primary paper \
    text not locally inspected."

register_result "parameterized-kmp-correctness" where
  title := "Functional correctness of parameterized Knuth–Morris–Pratt matching"
  topic := "string algorithms"
  sources := [
    { paper := AmirFarachMuthukrishnan1994, theorem := unverified,
      locator := "pp. 111–115" },
    { paper := Baker1996, theorem := unverified,
      locator := "Section 2, pp. 28–42" }
  ]
  theorems := [
    mem_pKmpMatches_iff,
    pairwise_lt_pKmpMatches,
    getElem_computePPrefix,
    pBorderLen_succ,
    maxPPrefixSuffixUpTo_append_singleton
  ]
  corollaries := [
    pKmpMatchesList_map_inl,
    mem_isomorphMatchesList_iff,
    no_injOn_infix_of_isomorphMatchesList_eq_nil
  ]
  scope := "Over any static alphabet σ and heterogeneous parameter alphabets α, β with \
    decidable equality, computePPrefix constructs the 0-indexed parameterized border table \
    and pKmpMatches returns all 0-indexed parameterized match shifts in strictly increasing \
    order (including empty patterns and overlapping matches), agreeing with KMP.kmpMatchesList \
    on static words. Pure functional specification; makes no machine-level O(n log σ) \
    running-time claim. Primary paper texts not locally inspected."

register_result "compatible-parameterized-matching-cnf" where
  title := "Candidate-pruned search and equisatisfiable CNF/LRUP reduction for \
    compatibility-tolerant parameterized matching"
  topic := "string algorithms"
  original := true
  sources := []
  theorems := [
    hasCompatibleIsomorph_eq_true_iff,
    mem_compatibleIsomorphMatches_iff,
    satisfiable_compatibleIsomorphCNF_iff,
    isSat_solve_compatibleIsomorphCNF_iff,
    not_isCompatibleIsomorphIn_of_checkLRUP
  ]
  corollaries := [
    isCompatibleIsomorph_eq_iff,
    no_compatible_injOn_infix_of_eq_nil,
    no_compatible_injOn_infix_of_forall₂,
    no_injOn_infix_of_forall₂_of_eq_nil
  ]
  scope := "Library-original generalization of pure-parameter (isomorph) matching to an \
    arbitrary decidable ternary compatibility relation compat : α → β → γ → Prop over a target \
    domain dom : List β, supporting both observation noise and per-letter side conditions. \
    Certifies unconditional soundness and completeness of candidate-pruned backtracking search \
    (hasCompatibleIsomorph, compatibleIsomorphMatches), List.Forall₂ infix refutation bridges, \
    and equisatisfiability of compatibleIsomorphCNF : CNF ℕ, enabling kernel-verified DPLL and \
    LRUP refutation certificates via CNF.checkLRUP."

end
