/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.Gaxpy
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Vector-register traffic

[GolubVanLoan2013], §1.5.2, printed p. 45. One full vector fits in one
register. Queries count whole-vector loads and stores. Register arithmetic
and register-to-register transfers incur no memory traffic in this model.
The matrix starts in column storage. Initial tabulation describes this memory
image and carries no register transfers. At dimension zero the model still
charges the explicitly scheduled transfers of empty vectors.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {F : Type} {n : ℕ}

/-- Whole-vector transfers between memory and registers. -/
inductive VectorTransfer (F : Type) (n : ℕ) : Type → Type where
  /-- Read one memory vector into a register. -/
  | load (v : Vector F n) : VectorTransfer F n (Vector F n)
  /-- Write a register to memory and return the stored vector. -/
  | store (v : Vector F n) : VectorTransfer F n (Vector F n)

namespace VectorTransfer

/-- Transfers preserve the vector contents. -/
@[expose] def honest {ι : Type} : VectorTransfer F n ι → ι
  | .load v => v
  | .store v => v

/-- Charge each memory direction independently. -/
@[expose] def weight (r w : ℕ) {ι : Type} : VectorTransfer F n ι → ℕ
  | .load _ => r
  | .store _ => w

end VectorTransfer

open VectorTransfer

variable [CommSemiring F] [Sub F] [Div F]

private def gaxpySteps (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n) :
    (k : ℕ) → k ≤ n → FreeM (VectorTransfer F n) (Vector F n)
  | 0, _ => pure y
  | k + 1, h => do
    let z ← gaxpySteps A x y k (by omega)
    let a ← FreeM.lift <| VectorTransfer.load (Vector.ofFn (A.col ⟨k, h⟩))
    return (saxpyPrefix (x.get ⟨k, h⟩) a.get z n le_rfl).eval Query.FlopQuery.honest

/-- Load the input and accumulator once, then store the final accumulator. -/
def registerGaxpy (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n) :
    FreeM (VectorTransfer F n) (Vector F n) := do
  let rx ← FreeM.lift <| VectorTransfer.load x
  let ry ← FreeM.lift <| VectorTransfer.load y
  let z ← gaxpySteps A rx ry n le_rfl
  FreeM.lift (.store z)

private theorem gaxpySteps_eq (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n)
    (k : ℕ) (h : k ≤ n) :
    (gaxpySteps A x y k h).eval honest =
      (columnGaxpy A x.get y k h).eval Query.FlopQuery.honest := by
  induction k with
  | zero =>
    rw [columnGaxpy_eq]
    simp [gaxpySteps, Vector.get]
  | succ k ih =>
    have he : (Vector.ofFn (A.col ⟨k, h⟩)).get = A.col ⟨k, h⟩ :=
      funext fun i => Vector.getElem_ofFn i.isLt
    simp only [gaxpySteps, FreeM.eval_bind, FreeM.eval_lift, honest, FreeM.eval_pure,
      ih, he, columnGaxpy_step]

/-- Value of the register gaxpy. -/
theorem registerGaxpy_eq (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n) :
    (registerGaxpy A x y).eval honest = Vector.ofFn (y.get + A *ᵥ x.get) := by
  simp only [registerGaxpy, FreeM.eval_bind, FreeM.eval_lift, honest, gaxpySteps_eq,
    (gaxpy_eq A x.get y).1, (gaxpy_eq A x.get y).2]

/-- Read two inputs and n columns, then write the result once. -/
theorem registerGaxpy_cost (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n)
    (o : {ι : Type} → VectorTransfer F n ι → ι) (r w : ℕ) :
    (registerGaxpy A x y).cost o (weight r w) = (n + 2) * r + w := by
  have hc (u v : Vector F n) (k : ℕ) (h : k ≤ n) :
      (gaxpySteps A u v k h).cost o (weight r w) = k * r := by
    induction k with
    | zero => simp [gaxpySteps]
    | succ k ih => simp [gaxpySteps, ih, weight, Nat.succ_mul]
  simp only [registerGaxpy, FreeM.cost_bind, FreeM.cost_lift, weight, hc]
  ring

private def rankOneSteps (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n) :
    (k : ℕ) → k ≤ n → FreeM (VectorTransfer F n) (Vector (Vector F n) n)
  | 0, _ => pure (Vector.ofFn fun j => Vector.ofFn (A.col j))
  | k + 1, h => do
    let cols ← rankOneSteps A x y k (by omega)
    let a ← FreeM.lift <| VectorTransfer.load (cols.get ⟨k, h⟩)
    let b ← FreeM.lift <| VectorTransfer.store
      ((saxpyPrefix (x.get ⟨k, h⟩) y.get a n le_rfl).eval Query.FlopQuery.honest)
    return cols.set k b h

/-- Keep both vectors resident and transfer each column into and out of a register. -/
def registerRankOne (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n) :
    FreeM (VectorTransfer F n) (Vector (Vector F n) n) := do
  let rx ← FreeM.lift <| VectorTransfer.load x
  let ry ← FreeM.lift <| VectorTransfer.load y
  rankOneSteps A rx ry n le_rfl

private theorem rankOneSteps_eq (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n)
    (k : ℕ) (h : k ≤ n) :
    (rankOneSteps A x y k h).eval honest =
      Vector.ofFn (fun j => Vector.ofFn fun i =>
        if j.val < k then A i j + x.get j * y.get i else A i j) := by
  induction k with
  | zero => simp [rankOneSteps, show ∀ j, A.col j = fun i => A i j from fun _ => rfl]
  | succ k ih =>
    simp only [rankOneSteps, FreeM.eval_bind, FreeM.eval_lift, honest, FreeM.eval_pure,
      ih, saxpyPrefix_eq, Fin.is_lt, ite_true]
    ext j hj i hi
    by_cases he : k = j
    · subst j
      have read {α : Type} (f : Fin n → α) (j : Fin n) :
          (Vector.ofFn f).get j = f j := Vector.getElem_ofFn j.isLt
      simp [read]
    · have hc : j < k + 1 ↔ j < k := by omega
      simp only [Vector.getElem_set, he, ite_false, Vector.getElem_ofFn, hc]

/-- Rank-one update in column storage. Each of the n columns is transferred twice. -/
theorem registerRankOne_eq (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n) :
    (registerRankOne A x y).eval honest =
      Vector.ofFn fun j => Vector.ofFn fun i => A i j + y.get i * x.get j := by
  simp [registerRankOne, honest, rankOneSteps_eq, mul_comm]

/-- Read two inputs, then load and store each column. -/
theorem registerRankOne_cost (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n)
    (o : {ι : Type} → VectorTransfer F n ι → ι) (r w : ℕ) :
    (registerRankOne A x y).cost o (weight r w) = (n + 2) * r + n * w := by
  have hc (u v : Vector F n) (k : ℕ) (h : k ≤ n) :
      (rankOneSteps A u v k h).cost o (weight r w) = k * (r + w) := by
    induction k with
    | zero => simp [rankOneSteps]
    | succ k ih => simp [rankOneSteps, ih, weight, Nat.succ_mul]
  simp only [registerRankOne, FreeM.cost_bind, FreeM.cost_lift, weight, hc]
  ring

/-- At finite positive dimension the outer product uses exactly n−1 more
full-vector transfers than gaxpy, including equality at dimension one. -/
theorem registerTraffic_gap (hn : 0 < n) (A : Matrix (Fin n) (Fin n) F)
    (x y : Vector F n) :
    (registerRankOne A x y).cost honest (weight 1 1) =
      (registerGaxpy A x y).cost honest (weight 1 1) + (n - 1) := by
  rw [registerRankOne_cost, registerGaxpy_cost]
  omega

open Filter Topology

/-- The transfer ratio tends to two. At finite n its shortfall is exactly 4/(n+3). -/
theorem registerTraffic_ratio :
    Tendsto (fun n : ℕ => (2 + 2 * (n : ℝ)) / (n + 3)) atTop (𝓝 2) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds (x := (2 : ℝ))).sub
    ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop h)
  rw [sub_zero] at ht
  refine ht.congr fun n => ?_
  field_simp
  ring

end Cslib.LinearAlgebra
