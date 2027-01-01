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

section

variable [CommSemiring F]

/-- Algorithm 1.1.4. Each successive column updates the full output by saxpy. -/
def columnGaxpy (A : Matrix (Fin m) (Fin n) F) (x : Fin n → F) (y : Vector F m) :
    (k : ℕ) → k ≤ n → FlopCount (Vector F m)
  | 0, _ => ⟨y, 0, 0, 0⟩
  | k + 1, h =>
    let s := columnGaxpy A x y k (Nat.le_of_succ_le h)
    let t := saxpyPrefix (x ⟨k, h⟩) (A.col ⟨k, h⟩) s.value m le_rfl
    ⟨t.value, s.muls + t.muls, s.adds + t.adds, s.divs + t.divs⟩

/-- Each new column performs one whole-vector saxpy on the previous accumulator. -/
theorem columnGaxpy_step (A : Matrix (Fin m) (Fin n) F) (x : Fin n → F) (y : Vector F m)
    (k : ℕ) (h : k + 1 ≤ n) :
    (columnGaxpy A x y (k + 1) h).value = (saxpyPrefix (x ⟨k, h⟩) (A.col ⟨k, h⟩)
      (columnGaxpy A x y k (Nat.le_of_succ_le h)).value m le_rfl).value := by
  rw [columnGaxpy]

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

end

/-! ## Matrix updates

[GolubVanLoan2013], §§1.1.11–14, pp. 8–11. The output stores rows in
Algorithm 1.1.5 and columns in Algorithm 1.1.7. In both loops a completed
inner vector is written before processing the next one.
-/

private theorem read_ofFn {α : Type*} (f : Fin m → α) (i : Fin m) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

variable {r : ℕ} (A : Matrix (Fin m) (Fin r) F) (B : Matrix (Fin r) (Fin n) F)
  (C : Matrix (Fin m) (Fin n) F)

section

variable [Semiring F]

/-- Algorithm 1.1.5. Update row i by dot products, beginning each at C i j. -/
def ijkUpdate : (k : ℕ) → k ≤ m → FlopCount (Vector (Vector F n) m) :=
  writeRows (fun i =>
    writeRows (fun j => dotPrefix (A i) (B.col j) (C i j) r le_rfl)
      (Vector.ofFn (C i)) n le_rfl) (Vector.ofFn fun i => Vector.ofFn (C i))

/-- The first k rows hold C + AB. Later rows retain their initial values. -/
theorem ijkUpdate_eq (k : ℕ) (h : k ≤ m) :
    ijkUpdate A B C k h =
      ⟨Vector.ofFn fun i => Vector.ofFn (if i.val < k then (C + A * B) i else C i),
        k * (n * r), k * (n * r), 0⟩ := by
  unfold ijkUpdate
  rw [writeRows_eq _ _ (fun i => Vector.ofFn ((C + A * B) i)) (n * r)]
  · congr 1
    ext i hi
    by_cases hl : i < k <;> simp [hl, read_ofFn]
  · intro i
    rw [writeRows_eq _ _ ((C + A * B) i) r]
    · simp only [Fin.is_lt, ite_true]
    · intro j
      rw [dotPrefix_eq]
      rfl

/-- Algorithm 1.1.8. Apply the first k outer products in order. -/
def outerUpdate : (k : ℕ) → k ≤ r → FlopCount (Vector (Vector F n) m)
  | 0, _ => ⟨Vector.ofFn fun i => Vector.ofFn (C i), 0, 0, 0⟩
  | k + 1, h =>
    let s := outerUpdate k (Nat.le_of_succ_le h)
    let t := writeRows (fun i =>
      saxpyPrefix (A i ⟨k, h⟩) (B ⟨k, h⟩) (s.value.get i) n le_rfl) s.value m le_rfl
    ⟨t.value, s.muls + t.muls, s.adds + t.adds, s.divs + t.divs⟩

/-- The kth outer update completes one more term of every inner product. -/
theorem outerUpdate_eq (k : ℕ) (h : k ≤ r) :
    outerUpdate A B C k h =
      ⟨Vector.ofFn fun i => Vector.ofFn fun j => C i j +
        ∑ t : Fin k, A i (t.castLE h) * B (t.castLE h) j,
        k * (m * n), k * (m * n), 0⟩ := by
  induction k with
  | zero => simp [outerUpdate]
  | succ k ih =>
    rw [outerUpdate, ih]
    dsimp only
    let z := fun i => Vector.ofFn fun j => C i j +
      ∑ t : Fin (k + 1), A i (t.castLE h) * B (t.castLE h) j
    rw [writeRows_eq _ _ z n]
    · simp only [Fin.is_lt, ite_true, Nat.add_zero, Nat.succ_mul, z]
    · intro i
      rw [saxpyPrefix_eq, read_ofFn]
      simp only [Fin.is_lt, ite_true, read_ofFn, z, Fin.sum_univ_castSucc, add_assoc]
      rfl

/-- The outer-product schedule agrees with scalar ijk, including operation counts. -/
theorem outerUpdate_eq_ijkUpdate :
    outerUpdate A B C r le_rfl = ijkUpdate A B C m le_rfl := by
  rw [outerUpdate_eq, ijkUpdate_eq, Nat.mul_comm r, Nat.mul_assoc]
  simp only [Fin.is_lt, ite_true]
  rfl

end

variable [CommSemiring F]

/-- Algorithm 1.1.7. For each output column perform a sequence of saxpys. -/
def saxpyUpdate : (k : ℕ) → k ≤ n → FlopCount (Vector (Vector F m) n) :=
  writeRows (fun j => columnGaxpy A (B.col j) (Vector.ofFn (C.col j)) r le_rfl)
    (Vector.ofFn fun j => Vector.ofFn (C.col j))

/-- The first k output columns are complete after k column updates. -/
theorem saxpyUpdate_eq (k : ℕ) (h : k ≤ n) :
    saxpyUpdate A B C k h =
      ⟨Vector.ofFn fun j => Vector.ofFn (if j.val < k then (C + A * B).col j else C.col j),
        k * (m * r), k * (m * r), 0⟩ := by
  unfold saxpyUpdate
  rw [writeRows_eq _ _ (fun j => Vector.ofFn ((C + A * B).col j)) (m * r)]
  · congr 1
    ext j hj
    by_cases hl : j < k <;> simp [hl, read_ofFn]
  · intro j
    rw [columnGaxpy_eq]
    congr 1
    ext i hi
    simp [read_ofFn, Matrix.mul_apply]

/-- Reading the column-major buffer by rows gives the same entries as ijk. -/
theorem saxpyUpdate_entry (i : Fin m) (j : Fin n) :
    ((saxpyUpdate A B C n le_rfl).value.get j).get i =
      ((ijkUpdate A B C m le_rfl).value.get i).get j := by
  rw [saxpyUpdate_eq, ijkUpdate_eq]
  simp [read_ofFn]

end Cslib.LinearAlgebra
