/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Algorithms.LinearAlgebra.PackedLU
import CslibFrontierResults.Registry

/-!
# Unpivoted outer product LU
-/

register_result "gvl-packed-outer-product-lu" where
  title := "Packed LU with a possibly singular last pivot"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Theorem 3.2.1 and Algorithm 3.2.1",
      locator := "Fourth edition, §3.2.5, p. 114 and §3.2.8, p. 116" }]
  theorems := [
    Cslib.LinearAlgebra.packedLU_isSome_iff,
    Cslib.LinearAlgebra.packedLU_spec,
    Cslib.LinearAlgebra.packedLU_factorization,
    Cslib.LinearAlgebra.packedLUCounted_eq,
    Cslib.LinearAlgebra.packedLUCounted_flops]
  review := .recorded
  scope := "The exact field algorithm succeeds precisely for nonzero proper leading minors. \
    The packed matrix yields unit lower and upper factors, unique for nonsingular inputs. \
    The determinant formula also covers singular inputs. Materializing each column and \
    update gives exact scalar counts with leading term 2n³/3. In-place storage, \
    machine time and rounding remain open."
