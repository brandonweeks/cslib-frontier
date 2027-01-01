/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.FieldElimination
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Two-sided consistency via column stacking

The identity in [GolubVanLoan2013], (1.3.6), p. 28, gives a fallback for
P3.1.7 (p. 110) even if either factor is singular. Vectorization can enlarge
the system considerably. Prefer triangular solves when the factors are invertible.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix
open scoped Kronecker

variable {F : Type*} [Field F] {m n p q : ℕ}
  (L : Matrix (Fin m) (Fin n) F) (K : Matrix (Fin p) (Fin q) F)
  (B : Matrix (Fin m) (Fin q) F)

/-- Column-major stacking of X identifies LXK = B with one linear system.
Here the second coordinate of a pair is the row and varies fastest. -/
theorem vectorizedSystem_iff (x : Fin (p * n) → F) :
    (Kᵀ ⊗ₖ L).submatrix finProdFinEquiv.symm finProdFinEquiv.symm *ᵥ x =
      B.vec ∘ finProdFinEquiv.symm ↔
    L * Matrix.of (fun i j => x (finProdFinEquiv (j, i))) * K = B := by
  let X := Matrix.of fun (i : Fin n) (j : Fin p) => x (finProdFinEquiv (j, i))
  rw [submatrix_mulVec_equiv]
  change ((Kᵀ ⊗ₖ L) *ᵥ X.vec) ∘ finProdFinEquiv.symm = _ ↔ L * X * K = B
  rw [kronecker_mulVec_vec, transpose_transpose, ← vec_inj (A := L * X * K)]
  constructor
  · intro h
    funext a
    simpa using congrFun h (finProdFinEquiv a)
  · exact fun h => congrArg (fun v => v ∘ finProdFinEquiv.symm) h

variable [DecidableEq F]

/-- Decide consistency by elimination with free coordinates set to zero. -/
def solveVectorized : Option (Matrix (Fin n) (Fin p) F) :=
  (solveField ((Kᵀ ⊗ₖ L).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
    (B.vec ∘ finProdFinEquiv.symm)).map fun x =>
      Matrix.of fun i j => x (finProdFinEquiv (j, i))

theorem solveVectorized_spec :
    match solveVectorized L K B with
    | none => ∀ X, L * X * K ≠ B
    | some X => L * X * K = B := by
  unfold solveVectorized
  cases he : solveField ((Kᵀ ⊗ₖ L).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
      (B.vec ∘ finProdFinEquiv.symm) with
  | some x => exact (vectorizedSystem_iff L K B x).mp (solveField_sound he)
  | none =>
    intro X h
    apply (solveField_eq_none_iff _ _).mp he (X.vec ∘ finProdFinEquiv.symm)
    apply (vectorizedSystem_iff L K B _).mpr
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Matrix.vec]
    exact h

end Cslib.LinearAlgebra
