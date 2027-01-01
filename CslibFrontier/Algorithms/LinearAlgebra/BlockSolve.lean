/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.ForwardSubstitution
import Mathlib.Algebra.BigOperators.Fin

/-!
# Block forward substitution with arbitrary row partitions

[GolubVanLoan2013], (3.1.3)–(3.1.4), pp. 108–109 and P3.1.3, p. 110.
Each list entry specifies a diagonal block size. A short last block needs no padding.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {F : Type*} [Field F] [DecidableEq F] {q : ℕ}

/-- Solve the leading diagonal block and subtract its contribution from all remaining
right-hand sides with one rectangular matrix update. -/
def blockForward : (sizes : List ℕ) → Matrix (Fin sizes.sum) (Fin sizes.sum) F →
    Matrix (Fin sizes.sum) (Fin q) F → Option (Matrix (Fin sizes.sum) (Fin q) F)
  | [], _, B => some B
  | r :: rs, L, B => do
    let u : Fin r → Fin (r + rs.sum) := Fin.castAdd rs.sum
    let v : Fin rs.sum → Fin (r + rs.sum) := Fin.natAdd r
    let X ← forwardSubstituteMany (L.submatrix u u) (B.submatrix u id)
    let Y ← blockForward rs (L.submatrix v v)
      (B.submatrix v id - L.submatrix v u * X)
    return Matrix.of (Fin.append X Y)

omit [DecidableEq F] in
private theorem blockForward_join {r s : ℕ}
    (L : Matrix (Fin (r + s)) (Fin (r + s)) F)
    (B : Matrix (Fin (r + s)) (Fin q) F)
    (X : Matrix (Fin r) (Fin q) F) (Y : Matrix (Fin s) (Fin q) F)
    (hl : L.IsLowerTriangular)
    (hx : L.submatrix (Fin.castAdd s) (Fin.castAdd s) * X = B.submatrix (Fin.castAdd s) id)
    (hy : L.submatrix (Fin.natAdd r) (Fin.natAdd r) * Y =
      B.submatrix (Fin.natAdd r) id - L.submatrix (Fin.natAdd r) (Fin.castAdd s) * X) :
    L * Matrix.of (Fin.append X Y) = B := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [Matrix.of_apply, Fin.append_left X Y, Fin.append_right X Y]
  cases i using Fin.addCases with
  | left i =>
    have hz (k : Fin s) : L (Fin.castAdd s i) (Fin.natAdd r k) = 0 :=
      hl (i := Fin.castAdd s i) (j := Fin.natAdd r k) (by
        change (Fin.castAdd s i).val < (Fin.natAdd r k).val
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        omega)
    simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
    exact congrFun (congrFun hx i) j
  | right i =>
    have h := congrFun (congrFun hy i) j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.submatrix_apply, id_eq] at h
    rw [h, add_sub_cancel]

/-- Any partition, including zero-sized blocks, gives the same answer and the same
zero-pivot rejection as solving the columns independently. -/
theorem blockForward_eq (sizes : List ℕ) (L : Matrix (Fin sizes.sum) (Fin sizes.sum) F)
    (B : Matrix (Fin sizes.sum) (Fin q) F) (hl : L.IsLowerTriangular) :
    blockForward sizes L B = forwardSubstituteMany L B := by
  have h := forwardSubstituteMany_spec L B hl
  induction sizes with
  | nil =>
    rw [blockForward]
    cases he : forwardSubstituteMany L B with
    | none =>
      rw [he] at h
      exact (hl.det_ne_zero_iff.mpr (fun i => i.elim0) h.2).elim
    | some Y => exact congrArg some (by ext i; exact i.elim0)
  | cons r rs ih =>
    let u : Fin r → Fin (r + rs.sum) := Fin.castAdd rs.sum
    let v : Fin rs.sum → Fin (r + rs.sum) := Fin.natAdd r
    have hu : (L.submatrix u u).IsLowerTriangular := by
      intro i j hij
      exact hl (i := u i) (j := u j) (show (u i).val < (u j).val from hij)
    have hv : (L.submatrix v v).IsLowerTriangular := by
      intro i j hij
      exact hl (i := v i) (j := v j) (show (v i).val < (v j).val from
        Nat.add_lt_add_left (show i.val < j.val from hij) r)
    have ha := forwardSubstituteMany_spec _ (B.submatrix u id) hu
    have fail (hq : q ≠ 0) (hd : L.det = 0) : none = forwardSubstituteMany L B := by
      cases hy : forwardSubstituteMany L B with
      | none => rfl
      | some Y =>
        rw [hy] at h
        exact (h.1 hq hd).elim
    rw [blockForward]
    dsimp only
    cases hx : forwardSubstituteMany (L.submatrix u u) (B.submatrix u id) with
    | none =>
      rw [hx] at ha
      apply fail ha.1
      by_contra hn
      exact hu.det_ne_zero_iff.mpr (fun i => hl.det_ne_zero_iff.mp hn (u i)) ha.2
    | some X =>
      rw [hx] at ha
      simp only [Option.bind_eq_bind, Option.bind_some]
      let R := B.submatrix v id - L.submatrix v u * X
      have hb := forwardSubstituteMany_spec _ R hv
      rw [ih _ R hv hb]
      cases hy : forwardSubstituteMany (L.submatrix v v) R with
      | none =>
        rw [hy] at hb
        apply fail hb.1
        by_contra hn
        exact hv.det_ne_zero_iff.mpr (fun i => hl.det_ne_zero_iff.mp hn (v i)) hb.2
      | some Y =>
        rw [hy] at hb
        have he := blockForward_join (r := r) (s := rs.sum) L B X Y hl
          ((ha.2 X).mpr rfl) ((hb.2 Y).mpr rfl)
        cases hz : forwardSubstituteMany L B with
        | some Z =>
          rw [hz] at h
          exact congrArg some ((h.2 _).mp he)
        | none =>
          rw [hz] at h
          apply False.elim
          apply absurd h.2
          apply hl.det_ne_zero_iff.mpr
          intro i
          cases i using Fin.addCases with
          | left i => exact hu.det_ne_zero_iff.mp (ha.1 h.1) i
          | right i => exact hv.det_ne_zero_iff.mp (hb.1 h.1) i

end Cslib.LinearAlgebra
