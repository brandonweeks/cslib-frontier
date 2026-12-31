/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Algorithms.LinearAlgebra.BinaryRoundoff
import CslibFrontierResults.Registry

/-!
# Nearest rounding on finite binary grids
-/

register_result "gvl-nearest-normal-roundoff" where
  title := "Relative error of nearest binary rounding and the underflow boundary"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Problem P2.7.2, equation (2.7.4)",
      locator := "Fourth edition, §2.7.3, p. 96 and §2.7 exercises, p. 102" }]
  theorems := [
    Cslib.LinearAlgebra.Binary.exists_nearest,
    Cslib.LinearAlgebra.Binary.Nearest.relative,
    Cslib.LinearAlgebra.Binary.underflow_counterexample]
  review := .recorded
  scope := "For the finite real grid determined by a binary format, any nearest value \
    has relative error at most 2^(-p) at zero or in the finite normal range. \
    A quarter of the least subnormal disproves the unrestricted extension. \
    No hardware or bit-level equivalence is claimed."
