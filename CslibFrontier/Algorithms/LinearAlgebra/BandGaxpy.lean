/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import CslibFrontier.Algorithms.LinearAlgebra.VectorFold
import Mathlib.Algebra.BigOperators.Fin

/-!
# Band storage and column updates

[GolubVanLoan2013], §1.2.5, equation (1.2.1) and Algorithm 1.2.2, p. 17.
For P1.2.4 (p. 21), an m by n matrix uses n columns of p + q + 1 slots.
Column j stores row i in slot i + q − j (zero based). Padding may contain arbitrary values.
-/

public section

namespace Cslib.LinearAlgebra

variable {F : Type*} {m n : ℕ} (p q : ℕ)
  (B : Vector (Vector F (p + q + 1)) n)

/-- Length of the active segment of column j, clipped at both boundaries. -/
def bandLength (m : ℕ) (j : Fin n) : ℕ :=
  min m (j.val + p + 1) - (j.val - q)

/-- Dense interpretation of the band format with lower width p and upper width q. -/
def bandMatrix [Zero F] (m : ℕ) : Matrix (Fin m) (Fin n) F :=
  Matrix.of fun i j =>
    if h : j.val ≤ i.val + q ∧ i.val ≤ j.val + p then
      (B.get j)[i.val + q - j.val]'(by omega)
    else 0

section
variable [Semiring F]

section

variable (A : Matrix (Fin m) (Fin n) F)

private def updateSegment (j : Fin n) (x : F) (y : Vector F m) :
    (r : ℕ) → r ≤ bandLength p q m j → FlopCount (Vector F m)
  | 0, _ => ⟨y, 0, 0, 0⟩
  | r + 1, h =>
    let s := updateSegment j x y r (Nat.le_of_succ_le h)
    let i := j.val - q + r
    have hi : i < m := by unfold bandLength at h; omega
    ⟨s.value.set i (s.value[i] + A ⟨i, hi⟩ j * x), s.muls + 1, s.adds + 1, s.divs⟩

private theorem updateSegment_eq (j : Fin n) (x : F) (y : Vector F m)
    (r : ℕ) (h : r ≤ bandLength p q m j) :
    updateSegment p q A j x y r h =
      ⟨Vector.ofFn fun i => if j.val - q ≤ i.val ∧ i.val < j.val - q + r then
        y.get i + A i j * x else y.get i, r, r, 0⟩ := by
  induction r with
  | zero =>
    rw [updateSegment]
    congr 1
    ext i hi
    simp [Vector.get]
  | succ r ih =>
    rw [updateSegment, ih]
    dsimp only
    congr 1
    ext i hi
    unfold bandLength at h
    by_cases he : j.val - q + r = i
    · simp [he, Vector.get, show j.val ≤ i + q by omega, show i < j.val - q + (r + 1) by omega]
    · have hh : (j.val ≤ i + q ∧ i < j.val - q + (r + 1)) ↔
          (j.val ≤ i + q ∧ i < j.val - q + r) := by omega
      simp [he, hh]

/-- Perform the first k clipped column updates directly from compact storage. -/
private def bandLoop (x : Vector F n) (y : Vector F m) : (k : ℕ) → k ≤ n → FlopCount (Vector F m)
  | 0, _ => ⟨y, 0, 0, 0⟩
  | k + 1, h =>
    let s := bandLoop x y k (Nat.le_of_succ_le h)
    let j : Fin n := ⟨k, h⟩
    let t := updateSegment p q A j (x.get j) s.value (bandLength p q m j) le_rfl
    ⟨t.value, s.muls + t.muls, s.adds + t.adds, s.divs + t.divs⟩

/-- One multiply and one add for every active position in the processed prefix. -/
private theorem bandLoop_eq (hzA : ∀ i : Fin m, ∀ j : Fin n,
    ¬(j.val ≤ i.val + q ∧ i.val ≤ j.val + p) → A i j = 0)
    (x : Vector F n) (y : Vector F m) (k : ℕ) (h : k ≤ n) :
    bandLoop p q A x y k h =
      let c := ∑ j : Fin k, bandLength p q m (j.castLE h)
      ⟨Vector.ofFn fun i => y.get i +
        ∑ j : Fin k, A i (j.castLE h) * x.get (j.castLE h), c, c, 0⟩ := by
  induction k with
  | zero => simp [bandLoop, Vector.get]
  | succ k ih =>
    rw [bandLoop, ih]
    dsimp only
    rw [updateSegment_eq]
    simp only [Fin.sum_univ_castSucc, Nat.add_zero]
    congr 1
    apply congrArg Vector.ofFn
    funext i
    by_cases hb : k ≤ i.val + q ∧ i.val ≤ k + p
    · have hi : k - q ≤ i.val ∧ i.val < k - q + bandLength p q m (⟨k, h⟩ : Fin n) := by
        dsimp only [bandLength]
        omega
      rw [ite_eq_left hi, ← add_assoc]
      simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
      rfl
    · have hi : ¬(k - q ≤ i.val ∧ i.val < k - q + bandLength p q m (⟨k, h⟩ : Fin n)) := by
        dsimp only [bandLength]
        omega
      rw [ite_eq_right hi]
      have hz : A i (Fin.castLE h (Fin.last k)) = 0 := hzA i _ hb
      rw [hz, zero_mul, add_zero]
      simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
      rfl

end

/-- Perform the first k clipped column updates directly from compact storage. -/
def bandGaxpy (x : Vector F n) (y : Vector F m) : (k : ℕ) → k ≤ n → FlopCount (Vector F m) :=
  bandLoop p q (bandMatrix p q B m) x y

/-- One multiply and one add for every active position in the processed prefix. -/
theorem bandGaxpy_eq (x : Vector F n) (y : Vector F m) (k : ℕ) (h : k ≤ n) :
    bandGaxpy p q B x y k h =
      let c := ∑ j : Fin k, bandLength p q m (j.castLE h)
      ⟨Vector.ofFn fun i => y.get i +
        ∑ j : Fin k, bandMatrix p q B m i (j.castLE h) * x.get (j.castLE h), c, c, 0⟩ := by
  exact bandLoop_eq p q (bandMatrix p q B m) (fun i j h => by simp [bandMatrix, h]) x y k h

/-- At the final column the compact algorithm computes the dense matrix action. -/
theorem bandGaxpy_value (x : Vector F n) (y : Vector F m) :
    (bandGaxpy p q B x y n le_rfl).value =
      Vector.ofFn (y.get + (bandMatrix p q B m).mulVec x.get) := by
  rw [bandGaxpy_eq]
  rfl

/-- The estimate on p. 18 is an upper bound because the boundary columns omit padding. -/
theorem bandGaxpy_work_le (x : Vector F n) (y : Vector F m) :
    let t := bandGaxpy p q B x y n le_rfl
    t.muls + t.adds ≤ 2 * (n * (p + q + 1)) := by
  rw [bandGaxpy_eq]
  dsimp only
  rw [two_mul]
  have h : (∑ j : Fin n, bandLength p q m (j.castLE (le_refl n))) ≤ n * (p + q + 1) := by
    calc
      _ ≤ ∑ _ : Fin n, (p + q + 1) := by
        apply Finset.sum_le_sum
        intro i _
        unfold bandLength
        omega
      _ = _ := by simp
  exact Nat.add_le_add h h

end

/-! ## Symmetric band storage (P1.2.9, p. 21) -/

section
variable [Zero F]

/-- Store only the diagonal and p lower diagonals, padding short columns with zero. -/
def packSymmetricBand (A : Matrix (Fin n) (Fin n) F) : Vector (Vector F (p + 1)) n :=
  Vector.ofFn fun j => Vector.ofFn fun d =>
    if h : j.val + d.val < n then A ⟨j.val + d.val, h⟩ j else 0

/-- Reflect lookups above the diagonal into the stored lower band. -/
def symmetricBandView (V : Vector (Vector F (p + 1)) n) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j =>
    if h : j.val ≤ i.val + p ∧ i.val ≤ j.val + p then
      if j ≤ i then V[j][i.val - j.val]'(by omega) else V[i][j.val - i.val]'(by omega)
    else 0

/-- Symmetry makes the lower bandwidth condition sufficient for reconstruction. -/
theorem symmetricBandView_pack (A : Matrix (Fin n) (Fin n) F) (hs : A.IsSymm)
    (hb : ∀ i j : Fin n, j.val + p < i.val → A i j = 0) :
    symmetricBandView p (packSymmetricBand p A) = A := by
  ext i j
  rw [symmetricBandView, Matrix.of_apply]
  split
  · split
    · rename_i h
      simp [packSymmetricBand, Nat.add_sub_of_le (show j.val ≤ i.val from h)]
    · rename_i h
      simp [packSymmetricBand, Nat.add_sub_of_le (show i.val ≤ j.val from le_of_not_ge h),
        hs.apply i j]
  · by_cases h : j.val + p < i.val
    · exact (hb i j h).symm
    · exact ((hb j i (by omega)).symm.trans (hs.apply i j))

end

section

variable [Semiring F]

/-- Apply the clipped column algorithm to the compact symmetric storage directly. -/
def symmetricBandGaxpy (V : Vector (Vector F (p + 1)) n) (x y : Vector F n) :
    FlopCount (Vector F n) :=
  bandLoop p p (symmetricBandView p V) x y n le_rfl

/-- Count the diagonal once and every active strict lower slot twice. -/
theorem symmetricBandGaxpy_eq (A : Matrix (Fin n) (Fin n) F) (hs : A.IsSymm)
    (hb : ∀ i j : Fin n, j.val + p < i.val → A i j = 0) (x y : Vector F n) :
    symmetricBandGaxpy p (packSymmetricBand p A) x y =
      let c := ∑ j : Fin n, bandLength p p n j
      ⟨Vector.ofFn (y.get + A.mulVec x.get), c, c, 0⟩ := by
  rw [symmetricBandGaxpy, bandLoop_eq p p _ (fun i j h => by simp [symmetricBandView, h]),
    symmetricBandView_pack p A hs hb]
  rfl

end

end Cslib.LinearAlgebra
