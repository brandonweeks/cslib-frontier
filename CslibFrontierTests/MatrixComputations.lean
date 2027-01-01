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

#guard match forwardSubstituteMany !![(2 : ℚ), 0; 3, 1] !![4, 6; 8, 10] with
  | none => false
  | some X => X 0 0 == 2 && X 1 0 == 2 && X 0 1 == 3 && X 1 1 == 1

#guard (forwardSubstituteMany !![(0 : ℚ)] (0 : Matrix (Fin 1) (Fin 0) ℚ)).isSome
#guard (forwardSubstituteMany !![(0 : ℚ)] !![0]).isNone

-- Width two followed by a one-row base case. The trailing pivot is zero.
#guard match blockLU 2 (by decide) !![(2 : ℚ), 1, 1; 4, 5, 5; 6, 15, 15] with
  | none => false
  | some T => T.lower 2 1 == 4 && T.upper 1 2 == 3 && T.upper 2 2 == 0

#guard (blockLU 1 (by decide) !![(1 : ℚ), 2, 3; 2, 4, 7; 3, 5, 3]).isNone
#guard (blockLU 1 (by decide) (0 : Matrix (Fin 0) (Fin 0) ℚ)).isSome
-- Even though 0 = I * 0, a proper zero pivot prevents a panel division.
#guard (blockLU 1 (by decide) (0 : Matrix (Fin 2) (Fin 2) ℚ)).isNone
