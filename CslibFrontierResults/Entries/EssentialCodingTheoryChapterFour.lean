/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Foundations.Data.Code.AsymptoticBounds
import CslibFrontier.Foundations.Data.Code.RandomLinear
import CslibFrontier.Foundations.Data.Code.SimplexEmbedding
import CslibFrontier.Foundations.Geometry.Euclidean.Obtuse
import CslibFrontierResults.Registry

/-!
# Essential Coding Theory, Chapter 4

See `results/guruswami-rudra-sudan-2025.md` for the finite results and exercises.
-/

register_result "grs-asymptotic-upper-bounds" where
  title := "Hamming, Singleton and Plotkin bounds for convergent code families"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Proposition 4.1.1, Theorem 4.3.1, Corollary 4.4.2",
      locator := "pp. 74, 79, 81" }]
  theorems := [Cslib.Code.HasAsymptoticParameters.hamming_bound,
    Cslib.Code.HasAsymptoticParameters.singleton_bound,
    Cslib.Code.HasAsymptoticParameters.plotkin_bound]
  scope := "Nontrivial codes with strictly growing lengths and convergent parameters. \
    The alphabet is fixed except in the Singleton bound."

register_result "grs-gilbert-varshamov-families" where
  title := "Gilbert–Varshamov families over finite alphabets and finite fields"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Theorem 4.2.1, existence",
      locator := "§4.2, p. 75" }]
  theorems := [Cslib.Code.exists_gilbertGreedy_family,
    Cslib.Code.exists_linearCode_family_of_entropy]
  scope := "The target distance lies below 1 − 1/q. \
    Linear families take a field of order q. \
    Both constructions pass to convergent subsequences."

register_result "grs-random-generator" where
  title := "Strict Gilbert–Varshamov probability bound for uniform generator matrices"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Theorem 4.2.1, random matrices",
      locator := "§4.2, p. 75" }]
  theorems := [Cslib.Code.one_sub_rpow_lt_card_filter_le_hammingDist]
  scope := "Use integral dimension k, slack t = εn and distance floor(δn) + 1. \
    Separation of distinct messages implies injectivity, \
    including when δ = 0. For k = 0 the separation condition is vacuous."

register_result "grs-geometric-lemma" where
  title := "At most twice the dimension many pairwise obtuse vectors"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Lemma 4.4.3, part 1", locator := "§4.4, p. 83" }]
  theorems := [Cslib.ForMathlib.InnerProductGeometry.card_le_two_mul_finrank_of_inner_nonpos]
  scope := "Nonzero vectors with pairwise nonpositive inner products in finite real dimension."

register_result "grs-geometric-plotkin" where
  title := "A simplex embedding and the geometric Plotkin bound"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Lemma 4.4.4 and Exercise 4.13",
      locator := "pp. 83, 91" }]
  theorems := [Cslib.Code.exists_unit_simplex, Cslib.Code.exists_inner_eq_one_sub_hammingDist,
    Cslib.Code.card_le_two_mul_of_hammingDist]
  scope := "The centered simplex uses q − 1 dimensions per coordinate."
