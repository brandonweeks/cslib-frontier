/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Infinite

/-!
# Discrete entropy and the maximizing law
-/

register_result "discrete-entropy-relabeling" where
  title := "Zero entropy characterizes point masses and relabeling preserves entropy"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 1.4(a,c), Definitions 1.1–1.2",
      locator := "CUP prepublication 2024-08-16, §1.1, pp. 8–9, 11–12 (PDF pp. 33–34, 36–37)" }
  ]
  theorems := [
    Cslib.Probability.PMF.extendedEntropy_eq_zero_iff,
    Cslib.Probability.PMF.extendedEntropy_map_of_injOn
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source checked the discrete laws and both parts \
    in Entropy.lean (blob 0ac8c0e305fd) against PDF SHA-256 c76c5cd867818ef6. Product laws \
    need no independence, supports are countable and nonempty, and zero masses contribute zero."
  scope := "Exact PMFs on arbitrary types. Entropy in bits is nonnegative by its extended \
    codomain and can be infinite. Injectivity on the support suffices for invariance, so all \
    bijections are included. No claim about the equality criterion in part (f)."

register_result "finite-entropy-uniform-maximum" where
  title := "Only the uniform law maximizes entropy on a finite alphabet"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 1.4(b)",
      locator := "CUP prepublication 2024-08-16, §1.1, pp. 11–12 (PDF pp. 36–37)" }
  ]
  theorems := [
    Cslib.Probability.PMF.entropy_le_logb_card_of_support_subset,
    Cslib.Probability.PMF.entropy_eq_logb_card_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source checked both statements and the uniform \
    law against PDF SHA-256 c76c5cd867818ef6. On the full alphabet support inclusion is \
    automatic, nonemptiness follows from the law, and unused letters stay in the bound."
  scope := "A PMF on a finite type supported in a nonempty set s has entropy at most \
    log₂ |s|, with equality exactly for the uniform law on s. Taking s to be the full \
    alphabet gives the stated bound and equality criterion."

register_result "geometric-entropy" where
  title := "Entropy of the number of failures before a success"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 1.2 (entropy formula)",
      locator := "CUP prepublication 2024-08-16, §1.1, p. 10 (PDF p. 35)" }
  ]
  theorems := [
    Cslib.Probability.PMF.extendedEntropy_geometric
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source checked the exact masses, failure count \
    starting at zero, mean and entropy formulas against PDF SHA-256 c76c5cd867818ef6. The \
    ratio r is one minus the success probability and includes the deterministic case r = 0."
  scope := "For 0 ≤ r < 1 the entropy is the binary entropy of r in bits divided by 1 − r. \
    Real.binEntropy_one_sub gives symmetry, and division by log 2 converts nats to bits."

register_result "logarithmic-tail-infinite-entropy" where
  title := "An inverse logarithmic tail with infinite Shannon entropy"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 1.3",
      locator := "CUP prepublication 2024-08-16, §1.1, p. 10 (PDF p. 35)" }
  ]
  theorems := [
    Cslib.Probability.PMF.exists_logTail_extendedEntropy_eq_top
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source checked Infinite.lean (blob 878e40bbdeb2) \
    against PDF SHA-256 c76c5cd867818ef6. The proof constructs both the normalized PMF and \
    its positive constant. Condensation and comparison establish the two series claims."
  scope := "The masses are c/(n ln² n) for n ≥ 2 and zero at 0 and 1 by totalized inversion. \
    The entropy of this same law is infinite in bits."

register_result "discrete-entropy-chain-rule" where
  title := "The chain rule and subadditivity for discrete joint entropy"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 1.4(e)",
      locator := "CUP prepublication 2024-08-16, §1.1, p. 12 (PDF p. 37), equation (1.2)" }
  ]
  theorems := [
    Cslib.Probability.PMF.extendedEntropy_chain_rule,
    Cslib.Probability.PMF.extendedEntropy_le_add_marginals
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source checked Entropy.lean (blob 504d627a5625) \
    against PDF SHA-256 c76c5cd867818ef6. The marginals and conditional law come from the \
    same joint law. At observations of zero mass the choice of conditional law is immaterial."
  scope := "For any joint PMF, H(X,Y) = H(X) + H(Y|X) ≤ H(X) + H(Y) in bits. Entropies may \
    be infinite. Both variables are discrete and neither independence nor full support is assumed."
