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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Shifted products of two upper triangular matrices

[GolubVanLoan2013], P3.1.5, p. 110. Keep the intermediate image T x for the
trailing subsystem to avoid computing any off-diagonal entries of S T.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

/-- State retained by the shifted triangular solve. -/
structure ShiftedPairState (F : Type*) (n : ℕ) where
  /-- The solved tail of the unknown. -/
  solution : Fin n → F
  /-- The second upper triangular factor applied to the solved tail. -/
  image : Fin n → F

variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ}

/-- Solve the tail first, then form the new first components from two row contractions.
A vanishing shifted diagonal entry is rejected before division. -/
def solveShiftedPair (z : F) : {m : ℕ} → Matrix (Fin m) (Fin m) F →
    Matrix (Fin m) (Fin m) F → (Fin m → F) → Option (FlopCount (ShiftedPairState F m))
  | 0, _, _, _ => some ⟨⟨Fin.elim0, Fin.elim0⟩, 0, 0, 0⟩
  | _ + 1, S, T, b => do
    let d := S 0 0 * T 0 0 - z
    if d = 0 then none else
      let t ← solveShiftedPair z (S.submatrix Fin.succ Fin.succ)
        (T.submatrix Fin.succ Fin.succ) (Fin.tail b)
      let v := dotProductCounted (Fin.tail (T 0)) t.value.solution
      let u := dotProductCounted (Fin.tail (S 0)) t.value.image
      let g := (b 0 - S 0 0 * v.value - u.value) / d
      let w := T 0 0 * g + v.value
      return ⟨⟨Fin.cons g t.value.solution, Fin.cons w t.value.image⟩,
        t.muls + u.muls + v.muls + 3, t.adds + u.adds + v.adds + 4, t.divs + 1⟩

omit [DecidableEq F] in
private theorem upperCons (T : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (ht : T.IsUpperTriangular) (g : F) (x : Fin n → F) :
    T *ᵥ Fin.cons g x = Fin.cons (T 0 0 * g + Fin.tail (T 0) ⬝ᵥ x)
      (T.submatrix Fin.succ Fin.succ *ᵥ x) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]
  | succ i =>
    have h : T i.succ 0 = 0 := ht (i := i.succ) (j := 0) (Fin.succ_pos i)
    simp [mulVec, dotProduct, Fin.sum_univ_succ, h]

variable (z : F) (S T : Matrix (Fin n) (Fin n) F) (b : Fin n → F)

theorem solveShiftedPair_isSome_iff :
    (solveShiftedPair z S T b).isSome ↔ ∀ i, S i i * T i i - z ≠ 0 := by
  induction n with
  | zero => simp [solveShiftedPair]
  | succ n ih =>
    rw [solveShiftedPair, Fin.forall_fin_succ]
    by_cases h : S 0 0 * T 0 0 - z = 0
    · simp [h]
    · specialize ih (S.submatrix Fin.succ Fin.succ) (T.submatrix Fin.succ Fin.succ) (Fin.tail b)
      simp only [Option.bind_eq_bind, h, ite_false, ne_eq, not_false_eq_true, true_and]
      rw [← show _ ↔ ∀ i : Fin n, S i.succ i.succ * T i.succ i.succ - z ≠ 0 from ih]
      cases solveShiftedPair z (S.submatrix Fin.succ Fin.succ) (T.submatrix Fin.succ Fin.succ)
        (Fin.tail b) <;> simp

/-- No factor needs to be invertible. It is the shifted product that must be nonsingular. -/
theorem solveShiftedPair_success (hs : S.IsUpperTriangular) (ht : T.IsUpperTriangular) :
    (solveShiftedPair z S T b).isSome ↔ (S * T - z • (1 : Matrix (Fin n) (Fin n) F)).det ≠ 0 := by
  have hu : (z • (1 : Matrix (Fin n) (Fin n) F)).IsUpperTriangular := by
    intro i j h
    have hne : i ≠ j := (show j < i from h).ne'
    simp [hne]
  rw [solveShiftedPair_isSome_iff, IsUpperTriangular.det_ne_zero_iff ((hs.mul ht).sub hu)]
  apply forall_congr'
  intro i
  have he := congrFun (BlockTriangular.diag_mul Function.injective_id hs ht) i
  change (S * T) i i = S i i * T i i at he
  simp [he]

/-- The intermediate image is correct, the solution satisfies the shifted system,
and the count charges both full dot products and all scalar combinations. -/
theorem solveShiftedPair_spec (hs : S.IsUpperTriangular) (ht : T.IsUpperTriangular)
    (s : FlopCount (ShiftedPairState F n)) (hr : solveShiftedPair z S T b = some s) :
    T *ᵥ s.value.solution = s.value.image ∧
    (S * T - z • (1 : Matrix (Fin n) (Fin n) F)) *ᵥ s.value.solution = b ∧
    s.muls + s.adds + s.divs = 2 * n ^ 2 + 6 * n := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec]
  induction n with
  | zero =>
    simp only [solveShiftedPair, Option.some.injEq] at hr
    subst s
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, rfl⟩
  | succ n ih =>
    have hp := (solveShiftedPair_isSome_iff z S T b).mp (by simp [hr]) 0
    rw [solveShiftedPair] at hr
    simp only [hp, ite_false, Option.bind_eq_bind] at hr
    cases hx : solveShiftedPair z (S.submatrix Fin.succ Fin.succ)
        (T.submatrix Fin.succ Fin.succ) (Fin.tail b) with
    | none => simp [hx] at hr
    | some t =>
      have hl (A : Matrix (Fin (n+1)) (Fin (n+1)) F) (ha : A.IsUpperTriangular) :
          (A.submatrix Fin.succ Fin.succ).IsUpperTriangular := by
        intro i j h
        exact ha (i := i.succ) (j := j.succ) (Fin.succ_lt_succ_iff.mpr h)
      obtain ⟨hi, he, hc⟩ := ih _ _ _ (hl S hs) (hl T ht) t hx
      simp only [hx, Option.bind_some, pure, Option.some.injEq, dotProductCounted_eq] at hr
      subst s
      dsimp only
      rw [upperCons T ht, hi, upperCons S hs]
      refine ⟨rfl, ?_, ?_⟩
      · funext i
        cases i using Fin.cases with
        | zero =>
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero]
          field_simp
          ring
        | succ i =>
          rw [hi] at he
          simpa [Fin.tail] using congrFun he i
      · ring_nf at hc ⊢
        omega

end Cslib.LinearAlgebra
