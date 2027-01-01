/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (execution tests)

public import CslibFrontier.Algorithms.LinearAlgebra.BlockLU
public meta import CslibFrontier.Algorithms.LinearAlgebra.BlockLU

/-!
# Execution checks for dense linear algebra

The examples exercise the compiled rational algorithms, separately from their proofs.
-/

-- This test module contains only executable checks.
set_option linter.hashCommand false
set_option linter.privateModule false

open Cslib.LinearAlgebra

-- The top block has upper rows [2, 1] and [0, 3]. The bottom row
-- [6, 15] gives multipliers 3 and (15 - 3)/3 = 4.
#guard match panelLU !![(2 : ℚ), 1; 4, 5] !![6, 15] with
  | none => false
  | some P => P (.inr 0) 0 == 3 && P (.inr 0) 1 == 4 && P (.inl 1) 0 == 2

#guard (panelLU !![(1 : ℚ), 2; 3, 6] !![1, 1]).isNone
#guard (gaxpyColumns !![(1 : ℚ), 2; 3, 6] 2 le_rfl).isSome
#guard (gaxpyColumns !![(0 : ℚ), 1; 1, 0] 2 le_rfl).isNone
