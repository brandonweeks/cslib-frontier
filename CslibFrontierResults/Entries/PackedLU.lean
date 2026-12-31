/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Algorithms.LinearAlgebra.PackedLU
import CslibFrontier.Algorithms.LinearAlgebra.LUSolve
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
    Cslib.LinearAlgebra.packedLU_factorization]
  review := .recorded
  scope := "The exact field algorithm succeeds precisely for nonzero proper leading minors. \
    The packed matrix yields unit lower and upper factors, unique for nonsingular inputs. \
    The determinant formula also covers singular inputs. Physical storage, cost and \
    rounding remain open."

register_result "gvl-unpivoted-lu-solve" where
  title := "Solve the original system by two triangular substitutions"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Equation (3.2.1)",
      locator := "Fourth edition, §3.2, p. 111" }]
  theorems := [Cslib.LinearAlgebra.solvePackedLU_spec]
  review := .recorded
  scope := "The checked solve succeeds for precisely the matrices with all nonempty \
    leading principal blocks nonsingular. The exact upper solver is noncomputable. \
    No runtime or numerical accuracy claim."
