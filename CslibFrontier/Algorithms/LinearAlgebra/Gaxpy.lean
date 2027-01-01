/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.VectorFold
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Row and column schedules for a matrix-vector update

[GolubVanLoan2013], §1.1, Algorithms 1.1.2–1.1.4, printed pp. 4–5.
Use bounded vector writes for the output. The arithmetic model charges only
scalar operations, excluding indexing, reading inputs and allocating vectors.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {F : Type*} {m n : ℕ}

private def writeRows (f : Fin m → FlopCount F) (y : Vector F m) :
    (k : ℕ) → k ≤ m → FlopCount (Vector F m)
  | 0, _ => ⟨y, 0, 0, 0⟩
  | k + 1, h =>
    let s := writeRows f y k (Nat.le_of_succ_le h)
    let t := f ⟨k, h⟩
    ⟨s.value.set k t.value h, s.muls + t.muls, s.adds + t.adds, s.divs + t.divs⟩

private theorem writeRows_eq (f : Fin m → FlopCount F) (y : Vector F m)
    (z : Fin m → F) (p : ℕ) (hf : ∀ i, f i = ⟨z i, p, p, 0⟩) (k : ℕ) (h : k ≤ m) :
    writeRows f y k h =
      ⟨Vector.ofFn fun i => if i.val < k then z i else y.get i, k * p, k * p, 0⟩ := by
  induction k with
  | zero =>
    rw [writeRows]
    simp [Vector.get]
  | succ k ih =>
    rw [writeRows, ih, hf]
    simp only [Nat.succ_mul, Nat.add_zero]
    congr 1
    ext i hi
    by_cases he : k = i
    · subst i
      simp
    · have he' : i < k + 1 ↔ i < k := by omega
      simp only [Vector.getElem_set, he, ite_false, Vector.getElem_ofFn, he']

section

variable [Semiring F]

/-- Algorithm 1.1.2. Add a scalar multiple of x to the first k entries of y. -/
def saxpyPrefix (a : F) (x : Fin m → F) (y : Vector F m) :
    (k : ℕ) → k ≤ m → FlopCount (Vector F m) :=
  writeRows (fun i => ⟨y.get i + a * x i, 1, 1, 0⟩) y

/-- Every written entry costs one multiplication and one addition. -/
theorem saxpyPrefix_eq (a : F) (x : Fin m → F) (y : Vector F m) (k : ℕ) (h : k ≤ m) :
    saxpyPrefix a x y k h =
      ⟨Vector.ofFn fun i => if i.val < k then y.get i + a * x i else y.get i, k, k, 0⟩ := by
  unfold saxpyPrefix
  simpa only [Nat.mul_one] using writeRows_eq
    (fun i => ⟨y.get i + a * x i, 1, 1, 0⟩) y (fun i => y.get i + a * x i) 1 (fun _ => rfl) k h

/-- Algorithm 1.1.3. Complete each row's inner product before writing the next row. -/
def rowGaxpy (A : Matrix (Fin m) (Fin n) F) (x : Fin n → F) (y : Vector F m) :
    (k : ℕ) → k ≤ m → FlopCount (Vector F m) :=
  writeRows (fun i => dotPrefix (A i) x (y.get i) n le_rfl) y

/-- Exactly the first k rows have been updated. Each takes n products and n sums. -/
theorem rowGaxpy_eq (A : Matrix (Fin m) (Fin n) F) (x : Fin n → F) (y : Vector F m)
    (k : ℕ) (h : k ≤ m) :
    rowGaxpy A x y k h =
      ⟨Vector.ofFn fun i => if i.val < k then y.get i + (A *ᵥ x) i else y.get i,
        k * n, k * n, 0⟩ := by
  apply writeRows_eq _ _ (fun i => y.get i + (A *ᵥ x) i)
  intro i
  rw [dotPrefix_eq]
  rfl

end

variable [CommSemiring F]

/-- Algorithm 1.1.4. Each successive column updates the full output by saxpy. -/
def columnGaxpy (A : Matrix (Fin m) (Fin n) F) (x : Fin n → F) (y : Vector F m) :
    (k : ℕ) → k ≤ n → FlopCount (Vector F m)
  | 0, _ => ⟨y, 0, 0, 0⟩
  | k + 1, h =>
    let s := columnGaxpy A x y k (Nat.le_of_succ_le h)
    let t := saxpyPrefix (x ⟨k, h⟩) (A.col ⟨k, h⟩) s.value m le_rfl
    ⟨t.value, s.muls + t.muls, s.adds + t.adds, s.divs + t.divs⟩

/-- The output after k columns is the sum of precisely their contributions. -/
theorem columnGaxpy_eq (A : Matrix (Fin m) (Fin n) F) (x : Fin n → F) (y : Vector F m)
    (k : ℕ) (h : k ≤ n) :
    columnGaxpy A x y k h =
      ⟨Vector.ofFn fun i => y.get i + ∑ j : Fin k, A i (j.castLE h) * x (j.castLE h),
        m * k, m * k, 0⟩ := by
  induction k with
  | zero => simp [columnGaxpy, Vector.get]
  | succ k ih =>
    rw [columnGaxpy, ih]
    dsimp only
    rw [saxpyPrefix_eq]
    simp only [Nat.mul_succ, Nat.add_zero]
    congr 1
    congr 1
    funext i
    simp only [Fin.is_lt, ite_true, Vector.get, Vector.getElem_toArray, Vector.toArray_ofFn,
      Array.getElem_ofFn, col_apply, add_assoc, Fin.sum_univ_castSucc]
    rw [mul_comm (x ⟨k, h⟩)]
    rfl

/-- Both schedules produce y + Ax with the same exact counts, even for zero dimensions. -/
theorem gaxpy_eq (A : Matrix (Fin m) (Fin n) F) (x : Fin n → F) (y : Vector F m) :
    columnGaxpy A x y n le_rfl = rowGaxpy A x y m le_rfl ∧
      rowGaxpy A x y m le_rfl =
        ⟨Vector.ofFn (y.get + A *ᵥ x), m * n, m * n, 0⟩ := by
  rw [columnGaxpy_eq, rowGaxpy_eq]
  simp only [Fin.is_lt, ite_true]
  exact ⟨rfl, rfl⟩

end Cslib.LinearAlgebra
