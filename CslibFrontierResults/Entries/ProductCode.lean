/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.ProductCode

/-!
# Parameters of product codes
-/

register_result "product-code-parameters" where
  title := "Product codes: dimension k₁k₂ and minimum distance d₁d₂"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 2.21, part 4; product code as defined in the Notes \
        to Chapter 5", locator := "Ch. 2, Problems, p. 44; Ch. 5, Notes, p. 178" }
  ]
  theorems := [Cslib.Code.finrank_productCode, Cslib.Code.minDist_productCode]
  review := .agentReviewed
  reviewNote := "REVIEW_NOTE_P"
  scope := "For linear codes C₁ of length n₁ and C₂ of length n₂ over a field, the product \
    code C₁ ∗ C₂ (words indexed by pairs whose slices in one direction lie in C₁ and in \
    the other in C₂) has dimension k₁k₂ and minimum distance d₁d₂. Roth works over GF(q), \
    and Problem 2.21 defines the code through systematic encoding; the Notes to Chapter \
    5 give the row-and-column definition used here, which needs no systematic generator \
    matrices. The distance is in ℕ∞: when either code is zero, both sides are ⊤. Parts \
    1–3 and 5–6 of Problem 2.21 and the identification with a concatenated code (p. 179) \
    are not covered."
