/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Mathlib/LinearAlgebra/Matrix/PosDef.lean)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PositiveQuadraticForm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SymmetricPart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A symmetric and skew-symmetric Schur update

[GolubVanLoan2013], §4.2.2, Theorem 4.2.5, pp. 161–162. The scalar pivot
has index type Unit. The trailing index type may be empty.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) (v w : ι → ℝ)
  (B C : Matrix ι ι ℝ)

omit [DecidableEq ι] in
private theorem block_quad (hc : Cᵀ = -C) (u : ℝ) (z : ι → ℝ) :
    let A := fromBlocks (of fun _ _ : Unit => a) (of fun _ => v - w)
      (of fun i _ => v i + w i) (B + C)
    let x := Sum.elim (fun _ : Unit => u) z
    x ⬝ᵥ A *ᵥ x = u ^ 2 * a + 2 * u * (v ⬝ᵥ z) + z ⬝ᵥ B *ᵥ z := by
  have hC : z ⬝ᵥ C *ᵥ z = 0 := by
    rw [← dotProduct_mulVec_symmPart, hc, add_neg_cancel, smul_zero, zero_mulVec,
      dotProduct_zero]
  have hcol : (of fun i (_ : Unit) => v i + w i) *ᵥ (fun _ => u) = u • (v + w) := by
    ext i
    simp [mulVec, dotProduct, mul_comm]
  simp only [fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    sumElim_dotProduct_sumElim, hcol, add_mulVec, dotProduct_add, hC, dotProduct_smul,
    smul_eq_mul]
  have hr : (fun _ : Unit => u) ⬝ᵥ (of fun _ : Unit => v - w) *ᵥ (z : ι → ℝ) =
      u * ((v ⬝ᵥ z) - (w ⬝ᵥ z)) := by
    rw [← sub_dotProduct]
    simp [mulVec, dotProduct]
  rw [hr, dotProduct_comm z v, dotProduct_comm z w]
  simp only [mulVec, dotProduct, of_apply, Fintype.sum_unique]
  ring

/-- Equations (4.2.1)–(4.2.4). Eliminating the positive scalar pivot leaves a
positive definite symmetric part and a skew-symmetric part. -/
theorem positive_skew_schur (hb : B.IsSymm) (hc : Cᵀ = -C)
    (ha : (fromBlocks (of fun _ _ : Unit => a) (of fun _ => v - w)
      (of fun i _ => v i + w i) (B + C)).toQuadraticForm'.PosDef) :
    let B₁ := B - a⁻¹ • (vecMulVec v v - vecMulVec w w)
    let C₁ := C - a⁻¹ • (vecMulVec w v - vecMulVec v w)
    0 < a ∧
      fromBlocks (of fun _ _ : Unit => a) (of fun _ => v - w)
          (of fun i _ => v i + w i) (B + C) =
        fromBlocks 1 0 (of fun i (_ : Unit) => (v i + w i) / a) 1 *
        fromBlocks (of fun _ _ : Unit => a) (of fun _ => v - w) 0 (B₁ + C₁) ∧
      B₁.PosDef ∧ C₁ᵀ = -C₁ ∧
      ∀ z : ι → ℝ, z ≠ 0 → 0 < z ⬝ᵥ B₁ *ᵥ z ∧
        z ⬝ᵥ B₁ *ᵥ z = z ⬝ᵥ B *ᵥ z - a⁻¹ * (v ⬝ᵥ z) ^ 2 + a⁻¹ * (w ⬝ᵥ z) ^ 2 := by
  intro B₁ C₁
  have hp : 0 < a := diag_pos_of_toQuadraticForm'_posDef ha (Sum.inl ())
  have hq (z : ι → ℝ) (hz : z ≠ 0) : 0 < z ⬝ᵥ B₁ *ᵥ z ∧
      z ⬝ᵥ B₁ *ᵥ z = z ⬝ᵥ B *ᵥ z - a⁻¹ * (v ⬝ᵥ z) ^ 2 + a⁻¹ * (w ⬝ᵥ z) ^ 2 := by
    have hv (y : ι → ℝ) : vecMulVec y y *ᵥ z = (y ⬝ᵥ z) • y := by
      rw [vecMulVec_mulVec]
      ext i
      exact mul_comm _ _
    have he : z ⬝ᵥ B₁ *ᵥ z = z ⬝ᵥ B *ᵥ z - a⁻¹ * (v ⬝ᵥ z) ^ 2 +
        a⁻¹ * (w ⬝ᵥ z) ^ 2 := by
      simp only [B₁, sub_mulVec, smul_mulVec, hv, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, dotProduct_comm z v, dotProduct_comm z w]
      ring
    refine ⟨?_, he⟩
    rw [he]
    let u := -(v ⬝ᵥ z) / a
    have hx : Sum.elim (fun _ : Unit => u) z ≠ 0 :=
      fun h => hz (funext fun i => congrFun h (Sum.inr i))
    have ht := ha _ hx
    simp only [toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      toLinearMap₂'_apply', block_quad a v w B C hc] at ht
    apply add_pos_of_pos_of_nonneg _ (mul_nonneg (inv_nonneg.mpr hp.le) (sq_nonneg _))
    convert ht using 1
    unfold u
    field_simp
    ring
  refine ⟨hp, ?_, ?_, ?_, hq⟩
  · rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    congr 1
    · ext i j
      simp [Matrix.mul_apply, hp.ne']
    · ext i j
      simp [B₁, C₁, Matrix.mul_apply, vecMulVec_apply]
      ring
  · apply PosDef.of_dotProduct_mulVec_pos
    · rw [isHermitian_iff_isSymm, IsSymm]
      ext i j
      simp [B₁, vecMulVec_apply, hb.apply i j, mul_comm]
    · intro z hz
      simpa using (hq z hz).1
  · ext i j
    have ht : C j i = -C i j := congrArg (fun M => M i j) hc
    simp [C₁, ht, vecMulVec_apply]
    ring

-- Order one has an empty trailing block and no nonzero trailing direction.
private example (t : ℝ) (ht : 0 < t) :
    let z : Fin 0 → ℝ := 0
    let O : Matrix (Fin 0) (Fin 0) ℝ := 0
    (O - t⁻¹ • (vecMulVec z z - vecMulVec z z)).PosDef := by
  intro z O
  refine (positive_skew_schur t z z O O (by simp [O]) (by simp [O]) ?_).2.2.1
  intro x hx
  have hn : x (Sum.inl ()) ≠ 0 := by
    intro he
    apply hx
    funext i
    cases i with
    | inl => exact he
    | inr i => exact i.elim0
  simp only [toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    toLinearMap₂'_apply', mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, fromBlocks_apply₁₁, of_apply]
  nlinarith [mul_pos ht (sq_pos_of_ne_zero hn)]

-- With v = 0 and w = 1 the skew part increases the trailing pivot from one to two.
private example :
    let v : Unit → ℝ := 0
    let w : Unit → ℝ := 1
    let B : Matrix Unit Unit ℝ := 1
    let C : Matrix Unit Unit ℝ := 0
    (fromBlocks (of fun _ _ : Unit => (1 : ℝ)) (of fun _ => v - w)
      (of fun i _ => v i + w i) (B + C)).toQuadraticForm'.PosDef ∧
      (B - (1 : ℝ)⁻¹ • (vecMulVec v v - vecMulVec w w)) () () = 2 := by
  intro v w B C
  constructor
  · intro x hx
    have hn : x (Sum.inl ()) ≠ 0 ∨ x (Sum.inr ()) ≠ 0 := by
      by_contra! h
      exact hx (funext fun i => by cases i <;> simp [h])
    have he : x = Sum.elim (fun _ => x (Sum.inl ())) (fun _ => x (Sum.inr ())) := by
      funext i
      cases i <;> rfl
    simp only [toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, toLinearMap₂'_apply']
    rw [he, block_quad 1 v w B C (by simp [C])]
    simp only [v, B, Pi.zero_apply, zero_mul, one_mulVec, mul_one, mul_zero, add_zero,
      dotProduct, Fintype.sum_unique]
    rcases hn with h | h <;> nlinarith [sq_pos_of_ne_zero h]
  · norm_num [B, v, w, vecMulVec_apply]

end Cslib.ForMathlib.Matrix
