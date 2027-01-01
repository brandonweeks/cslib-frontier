/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.GaxpyLDL
public import CslibFrontier.Algorithms.LinearAlgebra.UpperSolve
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Solving with a symmetric LDLᵀ factorization

[GolubVanLoan2013], §4.1.2, p. 157, following Theorem 4.1.3.
Given the factors, solve Lz = b, Dy = z and Lᵀx = y in turn. The diagonal
may contain negative entries. A zero diagonal entry prevents unique recovery.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Query FlopQuery GershgorinAndMMatrix

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  (A L : Matrix (Fin n) (Fin n) F) (d b : Fin n → F)

/-- Reuse the lower factor in reverse substitution. Check the diagonal of D
before computing the componentwise quotients. -/
def solveLDLTFactors : Option (Fin n → F) := do
  let z ← forwardSubstitute L b
  if ∀ i, d i ≠ 0 then
    (checkedBackSubstitute Lᵀ (fun i => z i / d i)).eval honest
  else none

/-- With unit lower L the only possible failure is a singular diagonal factor. -/
theorem solveLDLTFactors_spec (hl : L.IsLowerTriangular) (hd : ∀ i, L i i = 1)
    (he : A = L * diagonal d * Lᵀ) :
    match solveLDLTFactors L d b with
    | none => A.det = 0
    | some x => A.det ≠ 0 ∧ ∀ w, A *ᵥ w = b ↔ w = x := by
  have hL := hl.det_ne_zero_iff.mpr fun i => by rw [diag_apply, hd]; exact one_ne_zero
  have ht : Lᵀ.IsUpperTriangular := fun _ _ hij => hl hij
  have hdet : A.det ≠ 0 ↔ ∀ i, d i ≠ 0 := by
    rw [he, det_mul, det_mul, det_transpose, det_diagonal]
    simp [hL, Finset.prod_ne_zero_iff]
  have hs := forwardSubstitute_spec L b hl
  unfold solveLDLTFactors
  cases hz : forwardSubstitute L b with
  | none => rw [hz] at hs; exact (hL hs).elim
  | some z =>
    rw [hz] at hs
    simp only [Option.bind_eq_bind, Option.bind_some]
    by_cases hp : ∀ i, d i ≠ 0
    · rw [ite_eq_left hp]
      let y := fun i => z i / d i
      have hy : diagonal d *ᵥ y = z := by
        funext i
        rw [mulVec_diagonal]
        exact mul_div_cancel₀ _ (hp i)
      have hu := checkedBackSubstitute_spec Lᵀ y ht
      cases hx : (checkedBackSubstitute Lᵀ y).eval honest with
      | none => rw [hx, det_transpose] at hu; exact (hL hu).elim
      | some x =>
        rw [hx] at hu
        have hv : A *ᵥ x = b := by
          rw [he, ← mulVec_mulVec, hu.2.1, mulVec_backSubstitute _ _ ht
            (ht.det_ne_zero_iff.mp hu.1), ← mulVec_mulVec, hy]
          exact (hs.2 z).mpr rfl
        have ha := hdet.mpr hp
        have hi := mulVec_injective_iff_isUnit.mpr
          (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ha))
        exact ⟨ha, fun w => ⟨fun hw => hi (hw.trans hv.symm), fun hw => hw.symm ▸ hv⟩⟩
    · rw [ite_eq_right hp]
      exact Classical.byContradiction fun ha => hp (hdet.mp ha)

/-- Obtain the symmetric factors by checked gaxpy LDLᵀ, then perform
the three solves using only the lower triangle and diagonal of the packed result. -/
def solveLDLT : Option (Fin n → F) := do
  let P ← gaxpyLDL A n le_rfl
  solveLDLTFactors (packedLower P) P.diag b

/-- On symmetric inputs the solve requires all proper leading minors to be
nonzero and the full matrix to be nonsingular. -/
theorem solveLDLT_spec (hs : A.IsSymm) :
    let ok := (∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0) ∧ A.det ≠ 0
    match solveLDLT A b with
    | none => ¬ok
    | some x => ok ∧ ∀ w, A *ᵥ w = b ↔ w = x := by
  unfold solveLDLT
  by_cases hm : ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0
  · obtain ⟨P, hp, _, he⟩ := gaxpyLDL_spec hs hm
    have ht := solveLDLTFactors_spec A (packedLower P) P.diag b
      (packedLower_isLowerTriangular P) (fun i => by simp [packedLower]) he
    rw [hp, Option.bind_eq_bind, Option.bind_some]
    cases hx : solveLDLTFactors (packedLower P) P.diag b <;> rw [hx] at ht
    · exact fun h => h.2 ht
    · exact ⟨⟨hm, ht.1⟩, ht.2⟩
  · have hp : gaxpyLDL A n le_rfl = none := by
      simpa using (gaxpyLDL_isSome_iff hs).not.mpr hm
    rw [hp]
    exact fun h => hm h.1

/-- Equivalently, the solve succeeds exactly when every leading minor is nonzero. -/
theorem solveLDLT_isSome_iff (hs : A.IsSymm) :
    (solveLDLT A b).isSome ↔
      (∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0) ∧ A.det ≠ 0 := by
  have h := solveLDLT_spec A b hs
  cases hx : solveLDLT A b <;> rw [hx] at h
  · exact iff_of_false (by simp) h
  · exact iff_of_true rfl h.1

private example (b : Fin 0 → ℚ) : (solveLDLT 1 b).isSome := by
  rw [solveLDLT_isSome_iff _ _ isSymm_one]
  exact ⟨fun k => k.elim0, by simp⟩

-- Elimination accepts a zero final pivot, but diagonal solution cannot divide by it.
private example (b : Fin 1 → ℚ) :
    (gaxpyLDL (0 : Matrix (Fin 1) (Fin 1) ℚ) 1 le_rfl).isSome ∧ solveLDLT 0 b = none := by
  constructor
  · rw [gaxpyLDL_isSome_iff isSymm_zero]
    intro i hi
    omega
  · simpa using (solveLDLT_isSome_iff (0 : Matrix (Fin 1) (Fin 1) ℚ) b isSymm_zero).not

private example (b : Fin 1 → ℚ) : (solveLDLT (-1) b).isSome := by
  rw [solveLDLT_isSome_iff _ _ isSymm_one.neg]
  exact ⟨fun i hi => by omega, by simp⟩

end Cslib.LinearAlgebra
