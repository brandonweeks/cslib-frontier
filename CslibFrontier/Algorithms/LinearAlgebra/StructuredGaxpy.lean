/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.Gaxpy
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Toeplitz
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Data.Fin.Rev

/-!
# Matrix-vector updates from one vector of coefficients

[GolubVanLoan2013], §1.2, P1.2.7–8, p. 21. Use the generators as lookup
functions in the existing column loop. The shifted cyclic sum is a circulant
with reversed columns. Arithmetic counts exclude index calculations.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

section
variable {F : Type*} {n : ℕ} (a : Vector F n)

/-- The absolute row-column difference selects the shared diagonal coefficient. -/
def symmetricToeplitz : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => a[i.val - j.val + (j.val - i.val)]'(by omega)

/-- The two opposite diagonals at each distance share a single generator slot. -/
theorem symmetricToeplitz_isSymm : (symmetricToeplitz a).IsSymm := by
  ext i j
  simp [symmetricToeplitz, Nat.add_comm]

/-- The length-n representation also satisfies the general Toeplitz specification. -/
theorem exists_toeplitz_eq_symmetricToeplitz : ∃ d, toeplitz d = symmetricToeplitz a := by
  by_cases hn : n = 0
  · subst n
    exact ⟨Fin.elim0, Subsingleton.elim _ _⟩
  apply (Matrix.exists_toeplitz_eq_iff hn hn).mpr
  intro i i' j j' he
  have h : i.val - j.val + (j.val - i.val) = i'.val - j'.val + (j'.val - i'.val) := by omega
  simp [symmetricToeplitz, h]

/-- Translating both input indices from one-based notation leaves a +1
inside the modulus. The output coefficient index is zero-based. -/
theorem circulant_rev_apply (i j : Fin n) :
    (circulant a.get).submatrix id Fin.revPerm i j =
      a[(i.val + j.val + 1) % n]'(Nat.mod_lt _ (Fin.pos i)) := by
  change a[(i - j.rev).val] = _
  have he : (i - j.rev).val = (i.val + j.val + 1) % n := by
    rw [Fin.val_sub, Fin.val_rev]
    congr 1
    omega
  simp only [he]

end

open Query FlopQuery

variable {F : Type} {n : ℕ} (a : Vector F n) [CommSemiring F] [Sub F] [Div F]
  (A : Matrix (Fin n) (Fin n) F) (x : Fin n → F) (y : Vector F n)

/-- P1.2.7. Run the column loop directly on the n distance coefficients. -/
theorem columnGaxpy_distance (h : ∀ i j : Fin n,
    A i j = a[i.val - j.val + (j.val - i.val)]'(by omega)) :
    (columnGaxpy (symmetricToeplitz a) x y n le_rfl).eval honest =
      Vector.ofFn (y.get + A.mulVec x) := by
  have he : A = symmetricToeplitz a := Matrix.ext h
  rw [he, columnGaxpy_eq]
  rfl

/-- P1.2.8. The reversed circulant reads precisely the shifted cyclic sums. -/
theorem columnGaxpy_circulant_rev (h : ∀ i j : Fin n,
    A i j = a[(i.val + j.val + 1) % n]'(Nat.mod_lt _ (Fin.pos i))) :
    (columnGaxpy ((circulant a.get).submatrix id Fin.revPerm) x y n le_rfl).eval honest =
      Vector.ofFn (y.get + A.mulVec x) := by
  have he : A = (circulant a.get).submatrix id Fin.revPerm :=
    Matrix.ext fun i j => (h i j).trans (circulant_rev_apply a i j).symm
  rw [he, columnGaxpy_eq]
  rfl

end Cslib.LinearAlgebra
