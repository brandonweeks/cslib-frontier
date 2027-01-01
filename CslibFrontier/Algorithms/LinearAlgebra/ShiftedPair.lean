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

open Matrix Query FlopQuery

/-- State retained by the shifted triangular solve. -/
structure ShiftedPairState (F : Type) (n : ℕ) where
  /-- The solved tail of the unknown. -/
  solution : Fin n → F
  /-- The second upper triangular factor applied to the solved tail. -/
  image : Fin n → F

variable {F : Type} {n : ℕ}

/-- Solve the tail first, then form the new first components from two row contractions.
A vanishing shifted diagonal entry is rejected before division. -/
def solveShiftedPair [Zero F] [DecidableEq F] (z : F) : {m : ℕ} →
    Matrix (Fin m) (Fin m) F → Matrix (Fin m) (Fin m) F → (Fin m → F) →
    FreeM (FlopQuery F) (Option (ShiftedPairState F m))
  | 0, _, _, _ => pure (some ⟨Fin.elim0, Fin.elim0⟩)
  | _ + 1, S, T, b => do
    let some t ← solveShiftedPair z (S.submatrix Fin.succ Fin.succ)
        (T.submatrix Fin.succ Fin.succ) (Fin.tail b) | return none
    let a ← FreeM.lift (FlopQuery.arith (.mul (S 0 0) (T 0 0)))
    let d ← FreeM.lift (FlopQuery.arith (.sub a z))
    if d = 0 then return none
    let v ← dotProductCounted (Fin.tail (T 0)) t.solution
    let u ← dotProductCounted (Fin.tail (S 0)) t.image
    let c ← FreeM.lift (FlopQuery.arith (.mul (S 0 0) v))
    let r ← FreeM.lift (FlopQuery.arith (.sub (b 0) c))
    let y ← FreeM.lift (FlopQuery.arith (.sub r u))
    let g ← FreeM.lift (FlopQuery.div y d)
    let l ← FreeM.lift (FlopQuery.arith (.mul (T 0 0) g))
    let w ← FreeM.lift (FlopQuery.arith (.add l v))
    return some ⟨Fin.cons g t.solution, Fin.cons w t.image⟩

/-- Successful schedules pay for both contractions and all scalar combinations. -/
theorem solveShiftedPair_cost [Zero F] [DecidableEq F] (z : F)
    (S T : Matrix (Fin n) (Fin n) F) (b : Fin n → F)
    (o : {ι : Type} → FlopQuery F ι → ι) (a m d : ℕ)
    (h : ((solveShiftedPair z S T b).eval o).isSome) :
    (solveShiftedPair z S T b).cost o (weight a m d) =
      n * (n + 3) * a + n * (n + 2) * m + n * d := by
  induction n with
  | zero => simp [solveShiftedPair]
  | succ n ih =>
    rw [solveShiftedPair, FreeM.eval_bind] at h
    rw [solveShiftedPair, FreeM.cost_bind]
    cases he : (solveShiftedPair z (S.submatrix Fin.succ Fin.succ)
        (T.submatrix Fin.succ Fin.succ) (Fin.tail b)).eval o with
    | none => simp [he] at h
    | some t =>
      specialize ih (S.submatrix Fin.succ Fin.succ) (T.submatrix Fin.succ Fin.succ)
        (Fin.tail b) (by simp [he])
      simp only [he, FreeM.eval_bind, FreeM.eval_lift, FreeM.cost_bind, FreeM.cost_lift,
        weight, ArithQuery.weight, ih] at h ⊢
      by_cases hp : o (.arith (.sub (o (.arith (.mul (S 0 0) (T 0 0)))) z)) = 0
      · simp [hp] at h
      simp only [hp, ite_false, FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure,
        dotProductCounted_cost, weight, ArithQuery.weight]
      ring

/-- Both zero-seeded dot products and the scalar updates cost 2n² + 6n flops. -/
theorem solveShiftedPair_flops [Zero F] [DecidableEq F] (z : F)
    (S T : Matrix (Fin n) (Fin n) F) (b : Fin n → F)
    (o : {ι : Type} → FlopQuery F ι → ι)
    (h : ((solveShiftedPair z S T b).eval o).isSome) :
    (solveShiftedPair z S T b).cost o (weight 1 1 1) = 2 * n ^ 2 + 6 * n := by
  rw [solveShiftedPair_cost z S T b o 1 1 1 h]
  ring

variable [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem upperCons (T : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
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
    ((solveShiftedPair z S T b).eval honest).isSome ↔ ∀ i, S i i * T i i - z ≠ 0 := by
  induction n with
  | zero => simp [solveShiftedPair]
  | succ n ih =>
    rw [solveShiftedPair, FreeM.eval_bind, Fin.forall_fin_succ]
    specialize ih (S.submatrix Fin.succ Fin.succ) (T.submatrix Fin.succ Fin.succ) (Fin.tail b)
    rw [← show _ ↔ ∀ i : Fin n, S i.succ i.succ * T i.succ i.succ - z ≠ 0 from ih]
    cases (solveShiftedPair z (S.submatrix Fin.succ Fin.succ) (T.submatrix Fin.succ Fin.succ)
        (Fin.tail b)).eval honest with
    | none => simp
    | some t =>
      by_cases hp : S 0 0 * T 0 0 - z = 0 <;>
        simp [FreeM.eval_bind, honest, ArithQuery.honest, hp]

/-- No factor needs to be invertible. It is the shifted product that must be nonsingular. -/
theorem solveShiftedPair_success (hs : S.IsUpperTriangular) (ht : T.IsUpperTriangular) :
    ((solveShiftedPair z S T b).eval honest).isSome ↔
      (S * T - z • (1 : Matrix (Fin n) (Fin n) F)).det ≠ 0 := by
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

/-- The intermediate image is correct and the solution satisfies the shifted system. -/
theorem solveShiftedPair_spec (hs : S.IsUpperTriangular) (ht : T.IsUpperTriangular)
    (s : ShiftedPairState F n) (hr : (solveShiftedPair z S T b).eval honest = some s) :
    T *ᵥ s.solution = s.image ∧
    (S * T - z • (1 : Matrix (Fin n) (Fin n) F)) *ᵥ s.solution = b := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec]
  induction n with
  | zero =>
    simp only [solveShiftedPair, FreeM.eval_pure, Option.some.injEq] at hr
    subst s
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ n ih =>
    have hp := (solveShiftedPair_isSome_iff z S T b).mp (by simp [hr]) 0
    rw [solveShiftedPair, FreeM.eval_bind] at hr
    cases hx : (solveShiftedPair z (S.submatrix Fin.succ Fin.succ)
        (T.submatrix Fin.succ Fin.succ) (Fin.tail b)).eval honest with
    | none => simp [hx] at hr
    | some t =>
      have hl (A : Matrix (Fin (n+1)) (Fin (n+1)) F) (ha : A.IsUpperTriangular) :
          (A.submatrix Fin.succ Fin.succ).IsUpperTriangular := by
        intro i j h
        exact ha (i := i.succ) (j := j.succ) (Fin.succ_lt_succ_iff.mpr h)
      obtain ⟨hi, he⟩ := ih _ _ _ (hl S hs) (hl T ht) t hx
      simp only [hx, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, honest, ArithQuery.honest,
        hp, ite_false, Option.some.injEq,
        dotProductCounted_eq (F := F) honest (fun _ _ => rfl) (fun _ _ => rfl)] at hr
      subst s
      dsimp only
      rw [upperCons T ht, hi, upperCons S hs]
      refine ⟨rfl, ?_⟩
      · funext i
        cases i using Fin.cases with
        | zero =>
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero]
          field_simp
          ring
        | succ i =>
          rw [hi] at he
          simpa [Fin.tail] using congrFun he i

end Cslib.LinearAlgebra
