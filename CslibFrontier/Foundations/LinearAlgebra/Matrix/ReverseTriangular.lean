/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Reversing triangular matrices
-/

public section

namespace Cslib.ForMathlib.Matrix

/-- Reversing both axes exchanges the two triangular shapes. -/
theorem submatrix_rev_lower_iff {n : ℕ} {F : Type*} [Zero F]
    (A : Matrix (Fin n) (Fin n) F) :
    (A.submatrix Fin.revPerm Fin.revPerm).IsLowerTriangular ↔ A.IsUpperTriangular := by
  constructor
  · intro h i j hij
    have he := h (i := i.rev) (j := j.rev) (Fin.rev_lt_rev.mpr hij)
    change A i.rev.rev j.rev.rev = 0 at he
    simpa using he
  · intro h i j hij
    exact h (i := i.rev) (j := j.rev) (Fin.rev_lt_rev.mpr hij)

end Cslib.ForMathlib.Matrix
