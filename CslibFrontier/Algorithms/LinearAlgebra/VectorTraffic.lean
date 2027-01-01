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
register. The state counts whole-vector loads and stores. Register arithmetic
and register-to-register transfers incur no memory traffic in this model.
The matrix starts in column storage. Initial tabulation describes this memory
image and carries no register transfers. At dimension zero the model still
charges the explicitly scheduled transfers of empty vectors.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {F : Type} {n : ℕ}

private def transfer (v : Vector F n) : StateM ℕ (Vector F n) :=
  fun c => (v, c + 1)

variable [CommSemiring F] [Sub F] [Div F]

private def gaxpySteps (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n) :
    (k : ℕ) → k ≤ n → StateM ℕ (Vector F n)
  | 0, _ => pure y
  | k + 1, h => do
    let z ← gaxpySteps A x y k (by omega)
    let a ← transfer (Vector.ofFn (A.col ⟨k, h⟩))
    return (saxpyPrefix (x.get ⟨k, h⟩) a.get z n le_rfl).eval Query.FlopQuery.honest

/-- Load the input and accumulator once, then store the final accumulator. -/
def registerGaxpy (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n) :
    StateM ℕ (Vector F n) := do
  let rx ← transfer x
  let ry ← transfer y
  let z ← gaxpySteps A rx ry n le_rfl
  transfer z

private theorem gaxpySteps_eq (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n)
    (k : ℕ) (h : k ≤ n) (c : ℕ) :
    (gaxpySteps A x y k h).run c =
      ((columnGaxpy A x.get y k h).eval Query.FlopQuery.honest, c + k) := by
  induction k with
  | zero =>
    rw [columnGaxpy_eq]
    simp [gaxpySteps, Vector.get, pure, StateT.pure, StateT.run]
  | succ k ih =>
    rw [gaxpySteps, StateT.run_bind, ih]
    have he : (Vector.ofFn (A.col ⟨k, h⟩)).get = A.col ⟨k, h⟩ :=
      funext fun i => Vector.getElem_ofFn i.isLt
    conv_rhs => rw [columnGaxpy_step, ← he]
    rfl

/-- Full-vector transfer count and value of the register gaxpy. -/
theorem registerGaxpy_eq (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n) :
    (registerGaxpy A x y).run 0 = (Vector.ofFn (y.get + A *ᵥ x.get), n + 3) := by
  have h := gaxpySteps_eq A x y n le_rfl 2
  change (do let z ← gaxpySteps A x y n le_rfl; transfer z : StateM ℕ _).run 2 = _
  rw [StateT.run_bind, h, (gaxpy_eq A x.get y).1, (gaxpy_eq A x.get y).2]
  rw [Nat.add_comm 2]
  rfl

private def rankOneSteps (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n) :
    (k : ℕ) → k ≤ n → StateM ℕ (Vector (Vector F n) n)
  | 0, _ => pure (Vector.ofFn fun j => Vector.ofFn (A.col j))
  | k + 1, h => do
    let cols ← rankOneSteps A x y k (by omega)
    let a ← transfer (cols.get ⟨k, h⟩)
    let b ← transfer ((saxpyPrefix (x.get ⟨k, h⟩) y.get a n le_rfl).eval Query.FlopQuery.honest)
    return cols.set k b h

/-- Keep both vectors resident and transfer each column into and out of a register. -/
def registerRankOne (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n) :
    StateM ℕ (Vector (Vector F n) n) := do
  let rx ← transfer x
  let ry ← transfer y
  rankOneSteps A rx ry n le_rfl

private theorem rankOneSteps_eq (A : Matrix (Fin n) (Fin n) F) (x y : Vector F n)
    (k : ℕ) (h : k ≤ n) (c : ℕ) :
    (rankOneSteps A x y k h).run c =
      (Vector.ofFn (fun j => Vector.ofFn fun i =>
        if j.val < k then A i j + x.get j * y.get i else A i j), c + 2 * k) := by
  induction k with
  | zero => simp [rankOneSteps, pure, StateT.pure, StateT.run,
      show ∀ j, A.col j = fun i => A i j from fun _ => rfl]
  | succ k ih =>
    rw [rankOneSteps, StateT.run_bind, ih]
    simp only [bind, pure, StateT.run, StateT.bind, StateT.pure,
      transfer, saxpyPrefix_eq, Fin.is_lt, ite_true, Nat.mul_succ, Nat.add_assoc]
    congr 1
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
    (registerRankOne A x y).run 0 =
      (Vector.ofFn fun j => Vector.ofFn fun i => A i j + y.get i * x.get j, 2 + 2 * n) := by
  change (rankOneSteps A x y n le_rfl).run 2 = _
  rw [rankOneSteps_eq]
  simp [mul_comm]

/-- At finite positive dimension the outer product uses exactly n−1 more
full-vector transfers than gaxpy, including equality at dimension one. -/
theorem registerTraffic_gap (hn : 0 < n) (A : Matrix (Fin n) (Fin n) F)
    (x y : Vector F n) :
    ((registerRankOne A x y).run 0).2 = ((registerGaxpy A x y).run 0).2 + (n - 1) := by
  rw [registerRankOne_eq, registerGaxpy_eq]
  dsimp only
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
