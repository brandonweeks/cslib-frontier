/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.DotProductError
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# Finite componentwise error bounds for dense kernels

[GolubVanLoan2013], §2.7.8, p. 100, equations (2.7.17)–(2.7.19).
Each multiplication and each addition has its own bounded relative error.
The quadratic remainders are original. This model excludes fused operations
and does not certify the range of a specific floating-point format.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Finset

variable {m n r : ℕ} {u : ℝ}

/-- Saxpy with a rounded multiplication followed by a rounded addition. -/
noncomputable def roundedSaxpy (a : ℝ) (x y δ ε : Fin n → ℝ) (i : Fin n) : ℝ :=
  (y i + a * x i * (1 + δ i)) * (1 + ε i)

/-- Equation (2.7.17) with a finite remainder. -/
theorem roundedSaxpy_error_le (a : ℝ) (x y δ ε : Fin n → ℝ)
    (hu : 0 ≤ u) (hδ : ∀ i, |δ i| ≤ u) (hε : ∀ i, |ε i| ≤ u) (i : Fin n) :
    |roundedSaxpy a x y δ ε i - (y i + a * x i)| ≤
      u * |y i| + (2 * u + u^2) * |a * x i| := by
  rw [show roundedSaxpy a x y δ ε i - (y i + a * x i) =
      ε i * y i + (δ i + ε i + δ i * ε i) * (a * x i) by unfold roundedSaxpy; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hε i) (abs_nonneg _)
  · rw [abs_mul, two_mul, sq]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hδ i) (hε i))) ?_)) (abs_nonneg _)
    rw [abs_mul]
    exact mul_le_mul (hδ i) (hε i) (abs_nonneg _) hu

/-- Outer product update by one saxpy per row. -/
noncomputable def roundedOuter (C : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (δ ε : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i => roundedSaxpy (x i) y (C i) (δ i) (ε i)

/-- Equation (2.7.18) for a rectangular rank-one update. -/
theorem roundedOuter_error_le (C : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (δ ε : Matrix (Fin m) (Fin n) ℝ)
    (hu : 0 ≤ u) (hδ : ∀ i j, |δ i j| ≤ u) (hε : ∀ i j, |ε i j| ≤ u)
    (i : Fin m) (j : Fin n) :
    |roundedOuter C x y δ ε i j - (C + vecMulVec x y) i j| ≤
      u * |C i j| + (2 * u + u^2) * |x i * y j| :=
  roundedSaxpy_error_le (x i) y (C i) (δ i) (ε i) hu (hδ i) (hε i) j

/-- Form the product by a left-to-right dot product at each output position.
No addition of an existing output matrix is charged or rounded here. -/
noncomputable def roundedMul (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin n) ℝ)
    (δ ε : Fin m → Fin n → Fin r → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => roundedDot (A i) (fun k => B k j) (δ i j) (ε i j)

/-- Equation (2.7.19) for dot-product multiplication. The factor uses the inner
dimension and multiplies the product of the entrywise absolute matrices. -/
theorem roundedMul_error_le (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin n) ℝ)
    (δ ε : Fin m → Fin n → Fin r → ℝ) (hr : r * u ≤ 0.01)
    (hδ : ∀ i j k, |δ i j k| ≤ u) (hε : ∀ i j k, k.val ≠ 0 → |ε i j k| ≤ u)
    (i : Fin m) (j : Fin n) :
    |roundedMul A B δ ε i j - (A * B) i j| ≤
      (r * u + (r * u)^2) * (A.map abs * B.map abs) i j := by
  obtain ⟨w, hw, hb⟩ := roundedDot_backward (A i) (fun k => B k j) (δ i j) (ε i j)
    (hδ i j) (hε i j) hr
  rw [roundedMul, of_apply, hw, Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib,
    Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [show A i k * w k * B k j - A i k * B k j = (w k - 1) * (A i k * B k j) by ring,
    abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb k) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Algorithm 1.1.6 in the relative-error model. The output entries are updated
only after the dot products have been formed. -/
noncomputable def roundedMulAdd (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (δ ε : Fin m → Fin n → Fin r → ℝ)
    (η : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (C i j + roundedMul A B δ ε i j) * (1 + η i j)

/-- An original bound for the additional rounding in Algorithm 1.1.6.
The update error includes the contribution from the preexisting output. -/
theorem roundedMulAdd_error_le (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (δ ε : Fin m → Fin n → Fin r → ℝ)
    (η : Matrix (Fin m) (Fin n) ℝ) (hu : 0 ≤ u) (hr : r * u ≤ 0.01)
    (hδ : ∀ i j k, |δ i j k| ≤ u) (hε : ∀ i j k, k.val ≠ 0 → |ε i j k| ≤ u)
    (hη : ∀ i j, |η i j| ≤ u) (i : Fin m) (j : Fin n) :
    |roundedMulAdd A B C δ ε η i j - (C + A * B) i j| ≤
      u * |(C + A * B) i j| +
        (1 + u) * ((r * u + (r * u)^2) * (A.map abs * B.map abs) i j) := by
  have h : |1 + η i j| ≤ 1 + u :=
    (abs_add_le _ _).trans (add_le_add (le_of_eq abs_one) (hη i j))
  rw [show roundedMulAdd A B C δ ε η i j - (C + A * B) i j =
      η i j * (C + A * B) i j +
      (1 + η i j) * (roundedMul A B δ ε i j - (A * B) i j) by
        rw [roundedMulAdd, of_apply, Matrix.add_apply]
        ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hη i j) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul h (roundedMul_error_le A B δ ε hr hδ hε i j)
      (abs_nonneg _) (add_nonneg zero_le_one hu)

-- With exact cancellation, a local multiplication error survives the addition.
private example :
    roundedSaxpy 2 (fun _ : Fin 1 => 3) (fun _ => -6)
      (fun _ => 1 / 1000) (fun _ => 0) 0 = 3 / 500 := by
  norm_num [roundedSaxpy]

private example (A : Matrix (Fin m) (Fin 0) ℝ) (B : Matrix (Fin 0) (Fin n) ℝ)
    (δ ε : Fin m → Fin n → Fin 0 → ℝ) : roundedMul A B δ ε = 0 := by
  ext i j
  exact roundedDot_empty _ _ _ _

end Cslib.LinearAlgebra
