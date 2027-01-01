/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Arith.MatMul
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Hermitian matrix-vector multiplication with real queries

[GolubVanLoan2013], P1.2.5, p. 21. A single real array holds the lower real part
and the strict upper imaginary part. Expand one imaginary row at a time.
-/

public section

namespace Cslib.Query

open Matrix

variable {n : ℕ} {F : Type}

/-- Preserve exactly one real scalar at each matrix position. -/
noncomputable def packHermitian (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j ≤ i then (A i j).re else (A i j).im

private def imagRow [Zero F] (P : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    FreeM (ArithQuery F) (Fin n → F) :=
  FreeM.tabulate n fun j =>
    if j < i then ArithQuery.doSub 0 (P j i)
    else pure (if i = j then 0 else P i j)

private theorem imagRow_eval (A : Matrix (Fin n) (Fin n) ℂ) (ha : A.IsHermitian) (i : Fin n) :
    (imagRow (packHermitian A) i).eval ArithQuery.honest = fun j => (A i j).im := by
  rw [imagRow, FreeM.eval_tabulate]
  funext j
  have h := congrArg Complex.im (ha.apply i j)
  simp only [Complex.star_def, Complex.conj_im] at h
  rcases lt_trichotomy j i with hj | rfl | hj
  · simpa [hj, packHermitian, not_le.mpr hj, ArithQuery.doSub, ArithQuery.honest] using h
  · simp
    linarith
  · simp [packHermitian, not_le.mpr hj, not_lt.mpr hj.le, hj.ne]

/-- Each output row uses four real dot products. A subtraction from zero for
each reflected imaginary entry is shared between both components. -/
def hermitianAction [Zero F] (P : Matrix (Fin n) (Fin n) F) (x y : Fin n → F) :
    FreeM (ArithQuery F) (Fin n → F × F) :=
  FreeM.tabulate n fun i => do
    let c ← imagRow P i
    let b := fun j => if j ≤ i then P i j else P j i
    let bx ← schoolbookDot n b x
    let cy ← schoolbookDot n c y
    let by' ← schoolbookDot n b y
    let cx ← schoolbookDot n c x
    let u ← ArithQuery.doSub bx cy
    let v ← ArithQuery.doAdd by' cx
    return (u, v)

private theorem realRow_eq (A : Matrix (Fin n) (Fin n) ℂ) (ha : A.IsHermitian) (i : Fin n) :
    (fun j => if j ≤ i then packHermitian A i j else packHermitian A j i) =
      fun j => (A i j).re := by
    funext j
    by_cases h : j ≤ i
    · simp [packHermitian, h]
    · simpa [packHermitian, h, (lt_of_not_ge h).le] using congrArg Complex.re (ha.apply i j)

/-- No information is lost on the Hermitian domain. -/
theorem packHermitian_inj {A B : Matrix (Fin n) (Fin n) ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    packHermitian A = packHermitian B ↔ A = B := by
  refine ⟨fun h => ?_, congrArg _⟩
  ext i j
  apply Complex.ext
  · exact congrFun ((realRow_eq A ha i).symm.trans (h.symm ▸ realRow_eq B hb i)) j
  · exact congrFun ((imagRow_eval A ha i).symm.trans (h.symm ▸ imagRow_eval B hb i)) j

theorem eval_hermitianAction (A : Matrix (Fin n) (Fin n) ℂ) (ha : A.IsHermitian)
    (x : Fin n → ℂ) (i : Fin n) :
    (hermitianAction (packHermitian A) (Complex.re ∘ x) (Complex.im ∘ x)).eval
      ArithQuery.honest i = (((A *ᵥ x) i).re, ((A *ᵥ x) i).im) := by
  simp only [hermitianAction, FreeM.eval_tabulate, FreeM.eval_bind, imagRow_eval A ha,
    realRow_eq A ha,
    eval_schoolbookDot (S := ℝ) ArithQuery.honest (fun _ _ => rfl) (fun _ _ => rfl),
    ArithQuery.doSub, ArithQuery.doAdd, FreeM.eval_lift, ArithQuery.honest, FreeM.eval_pure,
    Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Function.comp_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem imagRow_cost [Zero F] (P : Matrix (Fin n) (Fin n) F) (i : Fin n)
    (oracle : {ι : Type} → ArithQuery F ι → ι) (a b : ℕ) :
    (imagRow P i).cost oracle (ArithQuery.weight a b) = i.val * a := by
  rw [imagRow, FreeM.cost_tabulate]
  calc
    _ = ∑ j : Fin n, if j < i then a else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp [ArithQuery.doSub, ArithQuery.weight]
    _ = _ := by
      rw [← Finset.sum_filter]
      have he : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext; simp
      rw [he, Finset.sum_const, Fin.card_Iio, smul_eq_mul]

/-- The cost includes n(n−1)/2 sign changes, each charged as a subtraction. -/
theorem cost_hermitianAction [Zero F] (P : Matrix (Fin n) (Fin n) F) (x y : Fin n → F)
    (oracle : {ι : Type} → ArithQuery F ι → ι) (a b : ℕ) :
    (hermitianAction P x y).cost oracle (ArithQuery.weight a b) =
      n * (n - 1) / 2 * a + n * (4 * (n * b + (n - 1) * a) + 2 * a) := by
  simp only [hermitianAction, FreeM.cost_tabulate, FreeM.cost_bind, imagRow_cost,
    cost_schoolbookDot, ArithQuery.doSub, ArithQuery.doAdd, FreeM.cost_lift,
    FreeM.cost_pure, ArithQuery.weight]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have he : (∑ i : Fin n, i.val) = n * (n - 1) / 2 := by
    simpa using (Fin.sum_univ_eq_sum_range (fun i => i) n).trans (Finset.sum_range_id n)
  rw [he]
  ring

end Cslib.Query
