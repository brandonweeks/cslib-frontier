/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.PackedLUError
public import CslibFrontier.Algorithms.LinearAlgebra.UpperSolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Backward error of the complete LU solve

[GolubVanLoan2013], §3.3.2, proof of Theorem 3.3.2, p. 124.
This entrywise estimate retains the product of the two perturbations.
-/

public section

namespace Cslib.LinearAlgebra

/-- Two componentwise relative perturbations of size s contribute at most
2s + s² times the entry of the product of absolute values. -/
private theorem productPerturbation {n : ℕ} (L U F G : Matrix (Fin n) (Fin n) ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hf : ∀ i j, |F i j| ≤ s * |L i j|) (hg : ∀ i j, |G i j| ≤ s * |U i j|)
    (i j : Fin n) :
    |((L + F) * (U + G)) i j - (L * U) i j| ≤ (2 * s + s ^ 2) * ∑ k, |L i k * U k j| := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Matrix.add_apply, Matrix.add_apply, show
    (L i k + F i k) * (U k j + G k j) - L i k * U k j =
      F i k * U k j + L i k * G k j + F i k * G k j by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  linarith only [mul_le_mul_of_nonneg_right (hf i k) (abs_nonneg (U k j)),
    mul_le_mul_of_nonneg_left (hg k j) (abs_nonneg (L i k)),
    mul_le_mul (hf i k) (hg k j) (abs_nonneg _) (mul_nonneg hs (abs_nonneg _))]

open Matrix

variable {n : ℕ}

/-- Each arithmetic step actually performed in the triangular solve has relative
error at most u. The upper solve uses the reverse traversal order. -/
@[expose] def ForwardErrors.Bounded (e : ForwardErrors n) (u : ℝ) : Prop :=
  (∀ i j, |e.product i j| ≤ u) ∧
  (∀ (i : Fin n) (j : Fin i.val), j.val ≠ 0 → |e.addition i j| ≤ u) ∧
  (∀ i : Fin n, i.val ≠ 0 → |e.subtraction i| ≤ u) ∧ (∀ i, |e.division i| ≤ u)

variable (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
  (e : LUErrors n) (f g : ForwardErrors n)

/-- Run rounded elimination followed by both rounded solves. A zero final
pivot is harmless in the factorization but prevents back substitution. -/
@[expose] noncomputable def roundedLUSolve : Option (Fin n → ℝ) := do
  let P ← roundedLU A e
  if ∀ i, P i i ≠ 0 then
    return roundedBack (packedUpper P) (roundedForward (packedLower P) b f) g
  else none

private theorem solvePerturbation (P : Matrix (Fin n) (Fin n) ℝ) {u : ℝ}
    (hp : ∀ i, P i i ≠ 0) (hu : 0 ≤ u) (hn : n * u ≤ 0.01)
    (hf : f.Bounded u) (hg : g.Bounded u) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ,
      M *ᵥ roundedBack (packedUpper P) (roundedForward (packedLower P) b f) g = b ∧
      ∀ i j, |M i j - (packedLower P * packedUpper P) i j| ≤
        (let s := n * u + 8 * (n * u) ^ 2
         (2 * s + s ^ 2) * ∑ k, |packedLower P i k * packedUpper P k j|) := by
  have hl := packedLower_isLowerTriangular P
  have hr := packedUpper_isUpperTriangular P
  obtain ⟨F, hF, hFb⟩ := roundedForward_backward (packedLower P) b f hl
    (hl.det_ne_zero_iff.mpr fun i => by simp [packedLower]) hu hn
    hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
  obtain ⟨G, hG, hGb⟩ := roundedBack_backward
    (packedUpper P) (roundedForward (packedLower P) b f) g hr
    (hr.det_ne_zero_iff.mpr fun i => by simpa [packedUpper] using hp i) hu hn
    hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
  refine ⟨(packedLower P + F) * (packedUpper P + G), ?_,
    productPerturbation _ _ _ _ (by positivity) hFb hGb⟩
  rw [← mulVec_mulVec, hG, hF]

/-- Theorem 3.3.2, equation (3.3.14), with all higher-order terms retained.
Here q bounds elimination error and s bounds each substitution. The two
coefficients have leading terms 2(n−1)u and (4n−2)u for positive order. -/
theorem roundedLUSolve_backward {u : ℝ} (hu : 0 ≤ u) (hn : n * u ≤ 0.01)
    (hs : ((2 * (n - 1) : ℕ) : ℝ) * u ≤ 0.01)
    (he : e.Bounded u) (hf : f.Bounded u) (hg : g.Bounded u) {x : Fin n → ℝ}
    (hx : roundedLUSolve A b e f g = some x) :
    ∃ P E : Matrix (Fin n) (Fin n) ℝ, roundedLU A e = some P ∧
      (A + E) *ᵥ x = b ∧ ∀ i j,
        let t := ((2 * (n - 1) : ℕ) : ℝ) * u
        let q := t + t ^ 2
        let s := n * u + 8 * (n * u) ^ 2
        |E i j| ≤ q * |A i j| +
          (q + 2 * s + s ^ 2) * ∑ k, |packedLower P i k * packedUpper P k j| := by
  unfold roundedLUSolve at hx
  obtain ⟨P, hp, hx⟩ := Option.bind_eq_some_iff.mp hx
  split at hx
  · rename_i hd
    cases hx
    obtain ⟨M, hm, hm'⟩ := solvePerturbation b f g P hd hu hn hf hg
    refine ⟨P, M - A, hp, by rw [add_sub_cancel, hm], ?_⟩
    intro i j
    rw [Matrix.sub_apply, ← sub_add_sub_cancel (M i j) ((packedLower P * packedUpper P) i j)
      (A i j)]
    apply (abs_add_le _ _).trans
    refine (add_le_add (hm' i j) (roundedLU_backward_quadratic A P e hu he hp hs i j)).trans ?_
    dsimp only
    exact le_of_eq (by ring)
  · contradiction

private example (b : Fin 1 → ℝ) (e : LUErrors 1) (f g : ForwardErrors 1) :
    roundedLUSolve !![0] b e f g = none := by
  simp [roundedLUSolve, roundedLU_succ, roundedLU_zero, Fin.forall_fin_one]

private example :
    let f : ForwardErrors 1 := ⟨fun _ _ => 0, fun _ _ => 0, 0, 0⟩
    f.Bounded 0 ∧ roundedLUSolve !![2] ![6] ⟨0, 0, 0⟩ f f = some ![3] := by
  constructor
  · simp [ForwardErrors.Bounded]
  · simp only [roundedLUSolve, roundedLU_succ, roundedLU_zero, Option.map_some,
      Fin.forall_fin_one, of_apply]
    norm_num [roundedBack, packedUpper, packedLower]
    funext i
    rw [Subsingleton.elim i 0]
    norm_num [roundedForward_apply, Fin.rev]

end Cslib.LinearAlgebra
