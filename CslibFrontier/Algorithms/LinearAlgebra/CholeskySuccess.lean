/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.GaxpyCholesky
import CslibFrontier.Foundations.Algebra.BigOperators.InitialSegment
import Mathlib.Algebra.Order.Star.Real

/-!
# Exact Cholesky success criterion

[GolubVanLoan2013], §4.2.6, pp. 164–165. A completed run of Algorithm 4.2.1
certifies the lower triangle without assuming a factorization. Symmetry then
determines the other half. This criterion is for exact arithmetic only.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Finset

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

private theorem prefix_entries {k : ℕ} {hk : k ≤ n}
    (hr : gaxpyCholesky A k hk = some B) :
    (∀ j : Fin n, k ≤ j.val → ∀ i, B i j = A i j) ∧
    ∀ j : Fin n, j.val < k → 0 < B j j ∧ ∀ i, j ≤ i →
      A i j = B i j * B j j + ∑ l ∈ Iio j, B i l * B j l := by
  induction k generalizing B with
  | zero =>
    rw [gaxpyCholesky_zero, Option.some.injEq] at hr
    subst B
    simp
  | succ k ih =>
    rw [gaxpyCholesky_succ] at hr
    cases hs : gaxpyCholesky A k (Nat.le_of_succ_le hk) with
    | none => simp [hs] at hr
    | some P =>
      obtain ⟨hu, he⟩ := ih hs
      let p : Fin n := ⟨k, hk⟩
      have hpv : p.val = k := rfl
      let v := choleskyResidual P p
      have hp : 0 < v p := by
        by_contra h
        simp [hs, show ¬0 < choleskyResidual P ⟨k, hk⟩ ⟨k, hk⟩ from h] at hr
      have hb : B = Matrix.of fun i j =>
          if j = p ∧ p ≤ i then v i / Real.sqrt (v p) else P i j := by
        simpa [hs, p, v, show 0 < choleskyResidual P ⟨k, hk⟩ ⟨k, hk⟩ from hp] using hr.symm
      have hold (i j : Fin n) (hj : j ≠ p) : B i j = P i j := by simp [hb, hj]
      constructor
      · intro j hj i
        rw [hold i j (by omega), hu j (by omega)]
      intro j hj
      have hsum (i : Fin n) : (∑ l ∈ Iio j, B i l * B j l) = ∑ l ∈ Iio j, P i l * P j l := by
        apply sum_congr rfl
        intro l hl
        have := mem_Iio.mp hl
        have hn : l ≠ p := by omega
        rw [hold i l hn, hold j l hn]
      by_cases h : j = p
      · subst j
        have hd : B p p = Real.sqrt (v p) := by
          rw [hb, of_apply, ite_eq_left ⟨rfl, le_rfl⟩]
          exact (div_eq_iff (Real.sqrt_pos.2 hp).ne').mpr (Real.mul_self_sqrt hp.le).symm
        refine ⟨hd.symm ▸ Real.sqrt_pos.2 hp, fun i hi => ?_⟩
        rw [hsum, hd, hb, of_apply, ite_eq_left ⟨rfl, hi⟩,
          div_mul_cancel₀ _ (Real.sqrt_pos.2 hp).ne']
        unfold v choleskyResidual
        rw [hu p le_rfl, sub_add_cancel]
      · obtain ⟨hd, hi⟩ := he j (by omega)
        rw [hold j j h]
        refine ⟨hd, fun i hij => ?_⟩
        rw [hsum, hold i j h, hi i hij]

/-- Any completed symmetric run reconstructs its input from the returned lower triangle. -/
theorem gaxpyCholesky_reconstruct (ha : A.IsSymm) (hr : gaxpyCholesky A n le_rfl = some B) :
    let G := Matrix.of fun i j => if j ≤ i then B i j else 0
    G.IsLowerTriangular ∧ (∀ i, 0 < G i i) ∧ A = G * Gᵀ := by
  intro G
  have ht : G.IsLowerTriangular := fun i j h => ite_eq_right (not_le.mpr h)
  have hp := (prefix_entries hr).2
  refine ⟨ht, fun i => by simpa [G] using (hp i i.isLt).1, ?_⟩
  have hl (i j : Fin n) (h : j ≤ i) : A i j = (G * Gᵀ) i j := by
    rw [Matrix.mul_apply, Cslib.ForMathlib.Finset.sum_eq_add_sum_Iio j _
      (fun l hl => by rw [transpose_apply, ht (i := j) (j := l) hl, mul_zero])]
    rw [(hp j j.isLt).2 i h]
    congr 1
    · simp [G, h]
    · refine sum_congr rfl fun l hl => ?_
      have hlj := (mem_Iio.mp hl).le
      simp [G, hlj, hlj.trans h]
  ext i j
  rcases le_total j i with h | h
  · exact hl i j h
  · rw [ha.apply j i, hl j i h, Matrix.mul_apply, Matrix.mul_apply]
    simp [mul_comm]

/-- Exact termination with positive pivots characterizes positive definiteness
when both triangles of the input agree. -/
theorem gaxpyCholesky_isSome_iff (ha : A.IsSymm) :
    (gaxpyCholesky A n le_rfl).isSome ↔ A.PosDef := by
  constructor
  · intro h
    obtain ⟨B, hb⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨ht, hd, he⟩ := gaxpyCholesky_reconstruct ha hb
    rw [he]
    have hu := ht.det_ne_zero_iff.mpr (fun i => (hd i).ne')
    simpa using PosDef.mul_conjTranspose_self _
      (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu)))
  · intro hp
    obtain ⟨B, hb, _⟩ := gaxpyCholesky_full hp
    simp [hb]

private example (A : Matrix (Fin 0) (Fin 0) ℝ) :
    (gaxpyCholesky A 0 le_rfl).isSome ∧ A.PosDef := by
  have h : A.IsSymm := Subsingleton.elim _ _
  have hs : (gaxpyCholesky A 0 le_rfl).isSome := by simp [gaxpyCholesky_zero]
  exact ⟨hs, (gaxpyCholesky_isSome_iff h).mp hs⟩

/-- A nonpositive residual diagonal stops the run, even if more columns remain. -/
theorem gaxpyCholesky_eq_none_of_nonpos (j : Fin n)
    (hr : gaxpyCholesky A j.val j.isLt.le = some B) (hp : choleskyResidual B j j ≤ 0) :
    gaxpyCholesky A n le_rfl = none := by
  suffices ∀ k (hk : k ≤ n), j.val < k → gaxpyCholesky A k hk = none from this n le_rfl j.isLt
  intro k hk hj
  induction k with
  | zero => omega
  | succ k ih =>
    rw [gaxpyCholesky_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h
    · simp [hr, not_lt.mpr hp]
    · simp [ih (by omega) h]

-- Only the lower triangle is read. The strict upper entry destroys symmetry.
private example :
    let M := !![(1 : ℝ), 2; 0, 1]
    (gaxpyCholesky M 2 le_rfl).isSome ∧ ¬ M.PosDef := by
  intro M
  constructor
  · have hz : Iio (0 : Fin 2) = ∅ := by decide
    have ho : Iio (1 : Fin 2) = {0} := by decide
    simp [gaxpyCholesky_succ, gaxpyCholesky_zero, choleskyResidual, M, hz, ho]
  · intro hp
    have h := (isHermitian_iff_isSymm.mp hp.isHermitian).apply 0 1
    norm_num [M] at h

end Cslib.LinearAlgebra
