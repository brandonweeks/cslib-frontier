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
import Mathlib.Tactic.Ring

/-!
# Row and column schedules for a matrix-vector update

[GolubVanLoan2013], §1.1, Algorithms 1.1.2–1.1.4, printed pp. 4–5.
Use bounded vector writes for the output. The arithmetic model charges only
scalar operations, excluding indexing, reading inputs and allocating vectors.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

open Query FlopQuery

variable {F α : Type} {m n : ℕ}

private def writeRows (f : Fin m → FreeM (FlopQuery F) α) (y : Vector α m) :
    (k : ℕ) → k ≤ m → FreeM (FlopQuery F) (Vector α m)
  | 0, _ => pure y
  | k + 1, h => do
    let s ← writeRows f y k (Nat.le_of_succ_le h)
    let t ← f ⟨k, h⟩
    return s.set k t h

private theorem writeRows_eq [Semiring F] (f : Fin m → FreeM (FlopQuery F) α)
    (y : Vector α m) (z : Fin m → α) (hf : ∀ i, (f i).eval evalAddMul = z i) (k : ℕ) (h : k ≤ m) :
    (writeRows f y k h).eval evalAddMul =
      Vector.ofFn fun i => if i.val < k then z i else y.get i := by
  induction k with
  | zero => simp [writeRows, Vector.get]
  | succ k ih =>
    rw [writeRows, FreeM.eval_bind, ih, FreeM.eval_bind, hf, FreeM.eval_pure]
    ext i hi
    by_cases he : k = i
    · subst i
      simp
    · have he' : i < k + 1 ↔ i < k := by omega
      simp only [Vector.getElem_set, he, ite_false, Vector.getElem_ofFn, he']

private theorem writeRows_cost (o : {ι : Type} → FlopQuery F ι → ι) (a b d : ℕ)
    (f : Fin m → FreeM (FlopQuery F) α) (y : Vector α m) (c : ℕ)
    (hf : ∀ i, (f i).cost o (weight a b d) = c) (k : ℕ) (h : k ≤ m) :
    (writeRows f y k h).cost o (weight a b d) = k * c := by
  induction k with
  | zero => simp [writeRows]
  | succ k ih =>
    rw [writeRows, FreeM.cost_bind, ih, FreeM.cost_bind, hf, FreeM.cost_pure,
      Nat.add_zero, Nat.succ_mul]

/-- Algorithm 1.1.2 with bounded output writes. -/
def saxpyPrefix (a : F) (x : Fin m → F) (y : Vector F m) :=
  writeRows (fun i => do
    let t ← FreeM.lift (FlopQuery.arith (.mul a (x i)))
    FreeM.lift (.arith (.add (y.get i) t))) y

theorem saxpyPrefix_eq [Semiring F] (a : F) (x : Fin m → F) (y : Vector F m)
    (k : ℕ) (h : k ≤ m) :
    (saxpyPrefix a x y k h).eval evalAddMul =
      Vector.ofFn fun i => if i.val < k then y.get i + a * x i else y.get i := by
  apply writeRows_eq _ _ (fun i => y.get i + a * x i)
  intro i
  rw [FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_lift]
  rfl

theorem saxpyPrefix_cost (o : {ι : Type} → FlopQuery F ι → ι) (c b d : ℕ)
    (a : F) (x : Fin m → F) (y : Vector F m) (k : ℕ) (h : k ≤ m) :
    (saxpyPrefix a x y k h).cost o (weight c b d) = k * (c + b) := by
  apply writeRows_cost
  intro i
  simp [weight, ArithQuery.weight, add_comm]

section
variable (A : Matrix (Fin m) (Fin n) F) (x : Fin n → F) (y : Vector F m)

/-- Algorithm 1.1.3. Complete each row's dot product before writing the next. -/
def rowGaxpy := writeRows (fun i => dotPrefix (A i) x (y.get i) n le_rfl) y

/-- Algorithm 1.1.4. Each column updates the full output by saxpy. -/
@[expose] def columnGaxpy : (k : ℕ) → k ≤ n → FreeM (FlopQuery F) (Vector F m)
  | 0, _ => pure y
  | k + 1, h => do
    let s ← columnGaxpy k (Nat.le_of_succ_le h)
    saxpyPrefix (x ⟨k, h⟩) (A.col ⟨k, h⟩) s m le_rfl

theorem rowGaxpy_cost (o : {ι : Type} → FlopQuery F ι → ι) (a b d k : ℕ) (h : k ≤ m) :
    (rowGaxpy A x y k h).cost o (weight a b d) = k * (n * (a + b)) :=
  writeRows_cost o a b d _ _ _ (fun _ => dotPrefix_cost o a b d _ _ _ _ _) k h

theorem columnGaxpy_cost (o : {ι : Type} → FlopQuery F ι → ι) (a b d k : ℕ) (h : k ≤ n) :
    (columnGaxpy A x y k h).cost o (weight a b d) = m * k * (a + b) := by
  induction k with
  | zero => simp [columnGaxpy]
  | succ k ih =>
    rw [columnGaxpy, FreeM.cost_bind, ih, saxpyPrefix_cost]
    ring

theorem rowGaxpy_eq [Semiring F] (k : ℕ) (h : k ≤ m) :
    (rowGaxpy A x y k h).eval evalAddMul =
      Vector.ofFn fun i => if i.val < k then y.get i + (A *ᵥ x) i else y.get i := by
  apply writeRows_eq _ _ (fun i => y.get i + (A *ᵥ x) i)
  intro i
  rw [dotPrefix_eq evalAddMul (fun _ _ => rfl) (fun _ _ => rfl)]
  rfl

variable [CommSemiring F]

theorem columnGaxpy_step (k : ℕ) (h : k + 1 ≤ n) :
    (columnGaxpy A x y (k + 1) h).eval evalAddMul = (saxpyPrefix (x ⟨k, h⟩) (A.col ⟨k, h⟩)
      ((columnGaxpy A x y k (Nat.le_of_succ_le h)).eval evalAddMul) m le_rfl).eval evalAddMul := by
  rw [columnGaxpy, FreeM.eval_bind]

theorem columnGaxpy_eq (k : ℕ) (h : k ≤ n) :
    (columnGaxpy A x y k h).eval evalAddMul =
      Vector.ofFn fun i => y.get i + ∑ j : Fin k, A i (j.castLE h) * x (j.castLE h) := by
  induction k with
  | zero => simp [columnGaxpy, Vector.get]
  | succ k ih =>
    rw [columnGaxpy_step, ih, saxpyPrefix_eq]
    congr 1
    funext i
    simp only [Fin.is_lt, ite_true, Vector.get, Vector.getElem_toArray, Vector.toArray_ofFn,
      Array.getElem_ofFn, col_apply, add_assoc, Fin.sum_univ_castSucc]
    rw [mul_comm (x ⟨k, h⟩)]
    rfl

theorem gaxpy_eq :
    (columnGaxpy A x y n le_rfl).eval evalAddMul = (rowGaxpy A x y m le_rfl).eval evalAddMul ∧
      (rowGaxpy A x y m le_rfl).eval evalAddMul = Vector.ofFn (y.get + A *ᵥ x) := by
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

/-- Algorithm 1.1.5. Update row i by dot products, beginning each at C i j. -/
def ijkUpdate : (k : ℕ) → k ≤ m → FreeM (FlopQuery F) (Vector (Vector F n) m) :=
  writeRows (fun i =>
    writeRows (fun j => dotPrefix (A i) (B.col j) (C i j) r le_rfl)
      (Vector.ofFn (C i)) n le_rfl) (Vector.ofFn fun i => Vector.ofFn (C i))

/-- Algorithm 1.1.8. Apply the first k outer products in order. -/
def outerUpdate : (k : ℕ) → k ≤ r → FreeM (FlopQuery F) (Vector (Vector F n) m)
  | 0, _ => pure (Vector.ofFn fun i => Vector.ofFn (C i))
  | k + 1, h => do
    let s ← outerUpdate k (Nat.le_of_succ_le h)
    writeRows (fun i =>
      saxpyPrefix (A i ⟨k, h⟩) (B ⟨k, h⟩) (s.get i) n le_rfl) s m le_rfl
/-- Algorithm 1.1.7. For each output column perform a sequence of saxpys. -/
def saxpyUpdate : (k : ℕ) → k ≤ n → FreeM (FlopQuery F) (Vector (Vector F m) n) :=
  writeRows (fun j => columnGaxpy A (B.col j) (Vector.ofFn (C.col j)) r le_rfl)
    (Vector.ofFn fun j => Vector.ofFn (C.col j))

theorem ijkUpdate_cost (o : {ι : Type} → FlopQuery F ι → ι) (a b d k : ℕ) (h : k ≤ m) :
    (ijkUpdate A B C k h).cost o (weight a b d) = k * (n * r) * (a + b) := by
  rw [mul_assoc, mul_assoc]
  apply writeRows_cost
  intro i
  apply writeRows_cost
  exact fun j => dotPrefix_cost o a b d _ _ _ _ _

theorem outerUpdate_cost (o : {ι : Type} → FlopQuery F ι → ι) (a b d k : ℕ) (h : k ≤ r) :
    (outerUpdate A B C k h).cost o (weight a b d) = k * (m * n) * (a + b) := by
  induction k with
  | zero => simp [outerUpdate]
  | succ k ih =>
    rw [outerUpdate, FreeM.cost_bind, ih, writeRows_cost o a b d _ _ (n * (a + b))]
    · ring
    · exact fun _ => saxpyPrefix_cost _ _ _ _ _ _ _ _ _

theorem saxpyUpdate_cost (o : {ι : Type} → FlopQuery F ι → ι) (a b d k : ℕ) (h : k ≤ n) :
    (saxpyUpdate A B C k h).cost o (weight a b d) = k * (m * r) * (a + b) := by
  rw [mul_assoc]
  apply writeRows_cost
  exact fun _ => columnGaxpy_cost _ _ _ _ _ _ _ _ _

section

variable [Semiring F]

/-- The first k rows hold C + AB. Later rows retain their initial values. -/
theorem ijkUpdate_eq (k : ℕ) (h : k ≤ m) :
    (ijkUpdate A B C k h).eval evalAddMul =
      Vector.ofFn fun i => Vector.ofFn (if i.val < k then (C + A * B) i else C i) := by
  unfold ijkUpdate
  rw [writeRows_eq _ _ (fun i => Vector.ofFn ((C + A * B) i))]
  · ext i hi
    by_cases hl : i < k <;> simp [hl, read_ofFn]
  · intro i
    rw [writeRows_eq _ _ ((C + A * B) i)]
    · simp only [Fin.is_lt, ite_true]
    · intro j
      rw [dotPrefix_eq evalAddMul (fun _ _ => rfl) (fun _ _ => rfl)]
      rfl

/-- The kth outer update completes one more term of every inner product. -/
theorem outerUpdate_eq (k : ℕ) (h : k ≤ r) :
    (outerUpdate A B C k h).eval evalAddMul =
      Vector.ofFn fun i => Vector.ofFn fun j => C i j +
        ∑ t : Fin k, A i (t.castLE h) * B (t.castLE h) j := by
  induction k with
  | zero => simp [outerUpdate]
  | succ k ih =>
    rw [outerUpdate, FreeM.eval_bind, ih]
    let z := fun i => Vector.ofFn fun j => C i j +
      ∑ t : Fin (k + 1), A i (t.castLE h) * B (t.castLE h) j
    rw [writeRows_eq _ _ z]
    · simp only [Fin.is_lt, ite_true, z]
    · intro i
      rw [saxpyPrefix_eq, read_ofFn]
      simp only [Fin.is_lt, ite_true, read_ofFn, z, Fin.sum_univ_castSucc, add_assoc]
      rfl

/-- The outer-product schedule agrees with scalar ijk, on all entries. -/
theorem outerUpdate_eq_ijkUpdate :
    (outerUpdate A B C r le_rfl).eval evalAddMul = (ijkUpdate A B C m le_rfl).eval evalAddMul := by
  rw [outerUpdate_eq, ijkUpdate_eq]
  simp only [Fin.is_lt, ite_true]
  rfl

end

variable [CommSemiring F]

/-- The first k output columns are complete after k column updates. -/
theorem saxpyUpdate_eq (k : ℕ) (h : k ≤ n) :
    (saxpyUpdate A B C k h).eval evalAddMul =
      Vector.ofFn fun j => Vector.ofFn (if j.val < k then (C + A * B).col j else C.col j) := by
  unfold saxpyUpdate
  rw [writeRows_eq _ _ (fun j => Vector.ofFn ((C + A * B).col j))]
  · ext j hj
    by_cases hl : j < k <;> simp [hl, read_ofFn]
  · intro j
    rw [columnGaxpy_eq]
    ext i hi
    simp [read_ofFn, Matrix.mul_apply]

/-- Reading the column-major buffer by rows gives the same entries as ijk. -/
theorem saxpyUpdate_entry (i : Fin m) (j : Fin n) :
    (((saxpyUpdate A B C n le_rfl).eval evalAddMul).get j).get i =
      (((ijkUpdate A B C m le_rfl).eval evalAddMul).get i).get j := by
  rw [saxpyUpdate_eq, ijkUpdate_eq]
  simp [read_ofFn]

end Cslib.LinearAlgebra
