/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.Gaxpy
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric storage in column order

Equation (1.2.2) and Algorithm 1.2.3 of [GolubVanLoan2013], pp. 18–19.
The vector contains the lower triangle, including the diagonal.
-/

public section

namespace Cslib.LinearAlgebra

section
variable {F : Type*} {n : ℕ}

private theorem slots (n : ℕ) :
    n + 1 + n * (n + 1) / 2 = (n + 1) * (n + 1 + 1) / 2 := by
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

/-- Zero-based slot for a lower triangular entry, with the subtraction performed
after multiplying the two consecutive column indices. -/
def lowerSlot (i j : Fin n) (h : j ≤ i) : Fin (n * (n + 1) / 2) :=
  ⟨j.val * n + i.val - j.val * (j.val + 1) / 2, by
    have hi := i.isLt
    have hj : j.val < n := Nat.lt_of_le_of_lt h hi
    have he : 2 * (j.val * n + i.val) + 2 ≤ n * (n + 1) + j.val * (j.val + 1) := by
      nlinarith [sq_nonneg ((n : ℤ) - j.val - 1)]
    have hp : 0 < n * (n + 1) / 2 := by
      have : 2 ≤ n * (n + 1) := by nlinarith
      omega
    have ht : j.val * (j.val + 1) % 2 = 0 := by
      have hmod : j.val % 2 = 0 ∨ (j.val + 1) % 2 = 0 := by omega
      rcases hmod with h0 | h0 <;> simp [Nat.mul_mod, h0]
    omega⟩

private theorem lowerSlot_succ (i j : Fin n) (h : j.succ ≤ i.succ) :
    (lowerSlot i.succ j.succ h).val =
      n + 1 + (lowerSlot i j (Fin.succ_le_succ_iff.mp h)).val := by
  simp only [lowerSlot, Fin.val_succ]
  have hj := j.isLt
  have hb : j.val * (j.val + 1) ≤ j.val * n := Nat.mul_le_mul_left _ hj
  have h₁ : (j.val + 1) * (n + 1) = j.val * n + j.val + n + 1 := by ring
  have h₂ : (j.val + 1) * (j.val + 1 + 1) = j.val * (j.val + 1) + 2 * (j.val + 1) := by ring
  omega

/-- Every slot is used, even when the order is zero. -/
theorem lowerSlot_surjective (k : Fin (n * (n + 1) / 2)) :
    ∃ i j : Fin n, ∃ h : j ≤ i, lowerSlot i j h = k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    by_cases hk : k.val < n + 1
    · refine ⟨⟨k.val, hk⟩, 0, Fin.zero_le _, ?_⟩
      ext
      simp [lowerSlot]
    · have hs := slots n
      obtain ⟨i, j, h, he⟩ := ih ⟨k.val - (n + 1), by omega⟩
      refine ⟨i.succ, j.succ, Fin.succ_le_succ_iff.mpr h, ?_⟩
      apply Fin.ext
      rw [lowerSlot_succ, he]
      exact Nat.add_sub_of_le (not_lt.mp hk)

/-- Concatenate each column starting at its diagonal entry. -/
def packLower : {m : ℕ} → Matrix (Fin m) (Fin m) F → Vector F (m * (m + 1) / 2)
  | 0, _ => #v[]
  | m + 1, A => Vector.cast (slots m)
      (Vector.ofFn (A.col 0) ++ packLower (A.submatrix Fin.succ Fin.succ))

theorem packLower_get (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) (h : j ≤ i) :
    (packLower A)[(lowerSlot i j h).val] = A i j := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [packLower, Vector.getElem_cast]
    cases j using Fin.cases with
    | zero =>
      simp [lowerSlot, Vector.getElem_append, Matrix.col_apply,
        Nat.not_lt.mpr (Nat.le_of_lt_succ i.isLt)]
    | succ j =>
      cases i using Fin.cases with
      | zero => exact (not_lt_of_ge h (Fin.succ_pos j)).elim
      | succ i =>
        have hij := Fin.succ_le_succ_iff.mp h
        have he := lowerSlot_succ i j h
        simp only [Vector.getElem_append, he, Nat.not_lt_of_ge (Nat.le_add_right _ _),
          dite_false, Nat.add_sub_cancel_left]
        exact ih _ i j hij

/-- Reflect strictly upper entries, so each diagonal entry is read directly. -/
def symmetricView (v : Vector F (n * (n + 1) / 2)) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j =>
    if h : i < j then v[(lowerSlot j i h.le).val]
    else v[(lowerSlot i j (not_lt.mp h)).val]

theorem symmetricView_packLower (A : Matrix (Fin n) (Fin n) F) (h : A.IsSymm) :
    symmetricView (n := n) (packLower A) = A := by
  ext i j
  rw [symmetricView, Matrix.of_apply]
  split
  · rw [packLower_get]
    exact h.apply i j
  · rw [packLower_get]

theorem packLower_symmetricView (v : Vector F (n * (n + 1) / 2)) :
    packLower (symmetricView (n := n) v) = v := by
  ext k hk
  obtain ⟨i, j, h, he⟩ := lowerSlot_surjective (n := n) ⟨k, hk⟩
  have hv : (lowerSlot i j h).val = k := congrArg Fin.val he
  subst k
  rw [packLower_get, symmetricView, Matrix.of_apply, dite_eq_right (not_lt.mpr h)]

end

open Query FlopQuery Matrix

variable {F : Type} {n p : ℕ}

/-- Algorithm 1.2.3 delegates the column loops to the dense kernel on a lookup view.
The two ranges in each column are separated by the strict comparison in the view. -/
theorem columnGaxpy_packLower [CommSemiring F]
    (A : Matrix (Fin n) (Fin n) F)
    (h : A.IsSymm) (x : Fin n → F) (y : Vector F n) :
    (columnGaxpy (symmetricView (n := n) (packLower A)) x y n le_rfl).eval evalAddMul =
      Vector.ofFn (y.get + A.mulVec x) := by
  rw [symmetricView_packLower A h, columnGaxpy_eq]
  rfl

/-! ## Packed congruence (P1.2.6, p. 21) -/

/-- Compute XᵀAX from the packed lower triangle. Materialize AX once and
evaluate one dot per lower slot, without forming the upper output triangle. -/
def packedCongruence [Zero F] (v : Vector F (n * (n + 1) / 2)) (X : Matrix (Fin n) (Fin p) F) :
    FreeM (FlopQuery F) (Vector F (p * (p + 1) / 2)) := do
  let T ← ijkUpdate (symmetricView (n := n) v) X 0 n le_rfl
  let indices := packLower (Matrix.of fun i j : Fin p => (i, j))
  let cells ← FreeM.tabulate (p * (p + 1) / 2) fun r =>
    let (i, j) := indices[r.val]
    dotProductCounted (X.col i) (fun k : Fin n => T[k][j])
  return Vector.ofFn cells

/-- The first stage computes np dots and the second p(p+1)/2 dots, all of
length n and accumulated from zero. Packing and indexing are not charged. -/
theorem packedCongruence_cost [Zero F] (v : Vector F (n * (n + 1) / 2))
    (X : Matrix (Fin n) (Fin p) F) (o : {ι : Type} → FlopQuery F ι → ι) (a b d : ℕ) :
    (packedCongruence v X).cost o (weight a b d) =
      (n * (p * n) + p * (p + 1) / 2 * n) * (a + b) := by
  simp only [packedCongruence, FreeM.cost_bind, ijkUpdate_cost, FreeM.cost_tabulate,
    dotProductCounted_cost, FreeM.cost_pure, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]


/-- Each output slot stores its lower-triangular entry in the congruence. -/
theorem packedCongruence_eq [Semiring F] (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm)
    (X : Matrix (Fin n) (Fin p) F) :
    (packedCongruence (packLower A) X).eval evalAddMul = packLower (Xᵀ * A * X) := by
  rw [packedCongruence, FreeM.eval_bind, symmetricView_packLower A hA, ijkUpdate_eq,
    FreeM.eval_bind, FreeM.eval_tabulate, FreeM.eval_pure]
  ext k hk
  obtain ⟨i, j, h, he⟩ := lowerSlot_surjective (n := p) ⟨k, hk⟩
  have hv : (lowerSlot i j h).val = k := congrArg Fin.val he
  subst k
  rw [Vector.getElem_ofFn, packLower_get]
  simp only [packLower_get, Matrix.of_apply,
    dotProductCounted_eq (F := F) evalAddMul (fun _ _ => rfl) (fun _ _ => rfl), Fin.is_lt,
    ite_true, zero_add, Fin.getElem_fin, Vector.getElem_ofFn, Matrix.mul_assoc]
  rfl

/-- Reflecting the packed output recovers the entire congruence. -/
theorem symmetricView_packedCongruence [CommSemiring F]
    (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm)
    (X : Matrix (Fin n) (Fin p) F) :
    symmetricView (n := p) ((packedCongruence (packLower A) X).eval evalAddMul) = Xᵀ * A * X := by
  rw [packedCongruence_eq A hA]
  apply symmetricView_packLower
  change (Xᵀ * A * X)ᵀ = _
  rw [transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

end Cslib.LinearAlgebra
