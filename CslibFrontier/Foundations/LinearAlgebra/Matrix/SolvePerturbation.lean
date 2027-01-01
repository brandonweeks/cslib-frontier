/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/Matrix/Normed.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbing a square linear system

[GolubVanLoan2013], §2.6.4, Lemma 2.6.1 and Theorem 2.6.2, pp. 89–90.
Compatibility with matrix-vector multiplication suffices. The bounds avoid
division by the original solution norm and include the homogeneous system.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A E : Matrix ι ι ℝ} {x y b f : ι → ℝ} {ε : ℝ}

private theorem norm_le_inv_mul (v : AddGroupNorm (ι → ℝ)) (m : AddGroupNorm (Matrix ι ι ℝ))
    (hc : ∀ M z, v (M *ᵥ z) ≤ m M * v z)
    (ha : IsUnit A) (z : ι → ℝ) : v z ≤ m A⁻¹ * v (A *ᵥ z) := by
  simpa only [mulVec_mulVec, nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp ha),
    one_mulVec] using hc A⁻¹ (A *ᵥ z)

/-- If the perturbation expands vectors by at most a factor below the
reciprocal inverse norm, the perturbed matrix remains invertible. -/
theorem isUnit_add_of_mulVec_le
    (v : AddGroupNorm (ι → ℝ)) (m : AddGroupNorm (Matrix ι ι ℝ))
    (hc : ∀ M z, v (M *ᵥ z) ≤ m M * v z)
    (ha : IsUnit A) (he : ∀ z, v (E *ᵥ z) ≤ ε * v z) (hr : ε * m A⁻¹ < 1) :
    IsUnit (A + E) := by
  apply mulVec_injective_iff_isUnit.mp
  intro s t h
  by_contra hst
  have hz : A *ᵥ (s - t) = -(E *ᵥ (s - t)) := by
    rw [eq_neg_iff_add_eq_zero, ← add_mulVec, mulVec_sub, h, sub_self]
  have hz' := norm_le_inv_mul v m hc ha (s - t)
  rw [hz, map_neg_eq_map] at hz'
  apply (mul_lt_mul_of_pos_right hr (map_pos_of_ne_zero v (sub_ne_zero.mpr hst))).not_ge
  rw [one_mul]
  exact hz'.trans ((mul_le_mul_of_nonneg_left (he _) (apply_nonneg m _)).trans_eq (by ring))

/-- The nonsingularity assertion of Lemma 2.6.1 needs only the matrix perturbation.
It applies before choosing either right-hand side. -/
theorem isUnit_add_of_relative_error
    (v : AddGroupNorm (ι → ℝ)) (m : AddGroupNorm (Matrix ι ι ℝ))
    (hc : ∀ M z, v (M *ᵥ z) ≤ m M * v z)
    (ha : IsUnit A) (he : m E ≤ ε * m A) (hr : ε * (m A * m A⁻¹) < 1) :
    IsUnit (A + E) := by
  refine isUnit_add_of_mulVec_le v m hc ha (ε := ε * m A) (fun z => ?_) ?_
  · exact (hc E z).trans (mul_le_mul_of_nonneg_right he (apply_nonneg v _))
  · rwa [mul_assoc]

/-- Lemma 2.6.1 and (2.6.10) for any compatible pair of norms.
The proof only needs their additive norm properties. -/
theorem solvePerturbation (v : AddGroupNorm (ι → ℝ)) (m : AddGroupNorm (Matrix ι ι ℝ))
    (hc : ∀ M z, v (M *ᵥ z) ≤ m M * v z)
    (ha : IsUnit A) (hx : A *ᵥ x = b) (hy : (A + E) *ᵥ y = b + f)
    (he : m E ≤ ε * m A) (hf : v f ≤ ε * v b)
    (hr : ε * (m A * m A⁻¹) < 1) :
    let r := ε * (m A * m A⁻¹)
    IsUnit (A + E) ∧ v y ≤ (1 + r) / (1 - r) * v x ∧
      v (y - x) ≤ 2 * r / (1 - r) * v x := by
  intro r
  have hi := norm_le_inv_mul v m hc ha
  have hE := (hc E y).trans (mul_le_mul_of_nonneg_right he (apply_nonneg v _))
  have hu := isUnit_add_of_relative_error v m hc ha he hr
  by_cases hA : A = 0
  · have hz (z : ι → ℝ) : v z = 0 := by
      have h := hi z
      rw [hA, zero_mulVec, map_zero, mul_zero] at h
      exact le_antisymm h (apply_nonneg v _)
    exact ⟨hu, by simp [hz], by simp [hz]⟩
  have hε := nonneg_of_mul_nonneg_left ((apply_nonneg m E).trans he) (map_pos_of_ne_zero m hA)
  have hd : A *ᵥ (y - x) = f - E *ᵥ y := by
    rw [add_mulVec] at hy
    rw [mulVec_sub, hx, eq_sub_iff_add_eq, add_comm, ← add_sub_assoc, add_comm (E *ᵥ y), hy]
    abel
  have hb := hf.trans (mul_le_mul_of_nonneg_left (hx ▸ hc A x : v b ≤ m A * v x) hε)
  have hdiff : v (y - x) ≤ r * (v x + v y) := by
    refine (hi _).trans ?_
    rw [hd]
    refine (mul_le_mul_of_nonneg_left
      ((map_sub_le_add v _ _).trans (add_le_add hb hE)) (apply_nonneg m _)).trans_eq ?_
    unfold r
    ring
  have hsum := map_add_le_add v (y - x) x
  rw [sub_add_cancel] at hsum
  have hp : 0 < 1 - r := sub_pos.mpr hr
  refine ⟨hu, ?_, ?_⟩ <;> rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  · linarith only [hsum, hdiff]
  · have hn : 0 ≤ r := mul_nonneg hε (mul_nonneg (apply_nonneg m _) (apply_nonneg m _))
    linarith only [hdiff, mul_le_mul_of_nonneg_left hsum hn]

/-- Finite Taylor remainder for the perturbed solve of §2.6.2, p. 87.
Here `q` is linear in the absolute step size, making the last bound quadratic. -/
theorem solvePerturbation_remainder
    (v : AddGroupNorm (ι → ℝ)) (m : AddGroupNorm (Matrix ι ι ℝ))
    (hc : ∀ M z, v (M *ᵥ z) ≤ m M * v z)
    (hv : ∀ (t : ℝ) z, v (t • z) = |t| * v z)
    (ha : IsUnit A) (hx : A *ᵥ x = b)
    (hq : |ε| * m E * m A⁻¹ < 1) (f : ι → ℝ) :
    let q := |ε| * m E * m A⁻¹
    let y := (A + ε • E)⁻¹ *ᵥ (b + ε • f)
    let d := A⁻¹ *ᵥ (f - E *ᵥ x)
    IsUnit (A + ε • E) ∧ v (y - x) ≤ |ε| * v d / (1 - q) ∧
      v (y - x - ε • d) ≤ q * (|ε| * v d / (1 - q)) := by
  intro q y d
  have he (z : ι → ℝ) : v ((ε • E) *ᵥ z) ≤ |ε| * m E * v z := by
    rw [smul_mulVec, hv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc E z) (abs_nonneg _)
  have hu := isUnit_add_of_mulVec_le v m hc ha he hq
  have hy : (A + ε • E) *ᵥ y = b + ε • f := by
    unfold y
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), one_mulVec]
  have hd : A *ᵥ d = f - E *ᵥ x := by
    unfold d
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ha), one_mulVec]
  have hres : A *ᵥ (y - x - ε • d) = -((ε • E) *ᵥ (y - x)) := by
    rw [add_mulVec, smul_mulVec] at hy
    rw [mulVec_sub, mulVec_sub, hx, mulVec_smul, hd, smul_sub, smul_mulVec,
      mulVec_sub, smul_sub, eq_sub_of_add_eq hy]
    abel
  have hn := norm_le_inv_mul v m hc ha (y - x - ε • d)
  rw [hres, map_neg_eq_map] at hn
  have hr : v (y - x - ε • d) ≤ q * v (y - x) :=
    hn.trans ((mul_le_mul_of_nonneg_left (he _) (apply_nonneg m _)).trans_eq
      (by unfold q; ring))
  have ht := map_add_le_add v (y - x - ε • d) (ε • d)
  rw [sub_add_cancel, hv] at ht
  have hmain : v (y - x) ≤ |ε| * v d / (1 - q) := by
    rw [le_div_iff₀ (sub_pos.mpr hq)]
    linarith only [ht, hr]
  have hnn := mul_nonneg (mul_nonneg (abs_nonneg ε) (apply_nonneg m E)) (apply_nonneg m A⁻¹)
  exact ⟨hu, hmain, hr.trans (mul_le_mul_of_nonneg_left hmain hnn)⟩

/-- Finite versions of (2.6.2) and (2.6.4). The factor `1 / (1 - q)`
retains the higher-order terms in both relative bounds. -/
theorem solvePerturbation_relative
    (v : AddGroupNorm (ι → ℝ)) (m : AddGroupNorm (Matrix ι ι ℝ))
    (hc : ∀ M z, v (M *ᵥ z) ≤ m M * v z)
    (hv : ∀ (t : ℝ) z, v (t • z) = |t| * v z)
    (ha : IsUnit A) (hx : A *ᵥ x = b) (hb : b ≠ 0)
    (hq : |ε| * m E * m A⁻¹ < 1) (f : ι → ℝ) :
    let q := |ε| * m E * m A⁻¹
    let y := (A + ε • E)⁻¹ *ᵥ (b + ε • f)
    v (y - x) / v x ≤ |ε| * m A⁻¹ * (v f / v x + m E) / (1 - q) ∧
      v (y - x) / v x ≤ m A * m A⁻¹ * (|ε| * m E / m A + |ε| * v f / v b) / (1 - q) := by
  intro q y
  have hx' := map_pos_of_ne_zero v (show x ≠ 0 from fun h => hb (by simp [← hx, h]))
  have ha' := map_pos_of_ne_zero m (show A ≠ 0 from fun h => hb (by simp [← hx, h]))
  have hb' := map_pos_of_ne_zero v hb
  have hq' : 0 < 1 - q := sub_pos.mpr hq
  have hn := apply_nonneg m A⁻¹
  have hd := (hc A⁻¹ (f - E *ᵥ x)).trans (mul_le_mul_of_nonneg_left
    ((map_sub_le_add v _ _).trans (add_le_add le_rfl (hc E x))) hn)
  have h := (solvePerturbation_remainder v m hc hv ha hx hq f).2.1
  have h₁ : v (y - x) / v x ≤ |ε| * m A⁻¹ * (v f / v x + m E) / (1 - q) := by
    refine (div_le_div_of_nonneg_right (h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) hq'.le)) hx'.le).trans_eq ?_
    change _ / (1 - q) / v x = _
    field_simp
  refine ⟨h₁, h₁.trans (div_le_div_of_nonneg_right ?_ hq'.le)⟩
  have hfx : v f / v x ≤ m A * (v f / v b) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hx' hb']
    exact (mul_le_mul_of_nonneg_left (hx ▸ hc A x : v b ≤ m A * v x)
      (apply_nonneg v f)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (add_le_add hfx (le_refl (m E)))
    (mul_nonneg (abs_nonneg ε) hn)).trans_eq ?_
  field_simp
  ring

open scoped Matrix.Norms.Operator

/-- Maximum absolute row sum and vector infinity norm specialization. -/
theorem solvePerturbation_infty
    (ha : IsUnit A) (hx : A *ᵥ x = b) (hy : (A + E) *ᵥ y = b + f)
    (he : ‖E‖ ≤ ε * ‖A‖) (hf : ‖f‖ ≤ ε * ‖b‖)
    (hr : ε * (‖A‖ * ‖A⁻¹‖) < 1) :
    let r := ε * (‖A‖ * ‖A⁻¹‖)
    IsUnit (A + E) ∧ ‖y‖ ≤ (1 + r) / (1 - r) * ‖x‖ ∧
      ‖y - x‖ ≤ 2 * r / (1 - r) * ‖x‖ :=
  solvePerturbation (normAddGroupNorm _) (normAddGroupNorm _) linfty_opNorm_mulVec
    ha hx hy he hf hr

-- With the identity and zero data, any perturbation below one still forces y = 0.
private example [Nonempty ι] (he : ‖E‖ < 1) (hy : (1 + E) *ᵥ y = 0) : y = 0 := by
  have h := solvePerturbation_infty (A := 1) (x := 0) (b := 0) (f := 0) (ε := ‖E‖)
    isUnit_one (by simp) (by simpa using hy) (by simp) (by simp)
    (by simpa using he)
  simpa using h.2.1

end Cslib.ForMathlib.Matrix
