/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.ForwardSubstitution
public import CslibFrontier.Algorithms.LinearAlgebra.FieldElimination
public import CslibFrontier.Algorithms.LinearAlgebra.ForwardSubstitutionError
public import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Reverse row traversal for upper triangular systems

[GolubVanLoan2013], §3.1.2, p. 107. Reversing both indices reduces Algorithm
3.1.2 to Algorithm 3.1.1. Within a dot product we accumulate in decreasing
column order. Rounding perturbations are indexed by traversal order.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {n : ℕ} {F : Type*} [Field F] (U : Matrix (Fin n) (Fin n) F) (b : Fin n → F)

private theorem reverse_lower (h : U.IsUpperTriangular) :
    (U.submatrix Fin.revPerm Fin.revPerm).IsLowerTriangular := by
  intro i j hij
  exact h (i := i.rev) (j := j.rev) (Fin.rev_lt_rev.mpr hij)

private theorem reverse_solution (x : Fin n → F)
    (h : U.submatrix Fin.revPerm Fin.revPerm *ᵥ x = b ∘ Fin.rev) :
    U *ᵥ (x ∘ Fin.rev) = b := by
  rw [submatrix_mulVec_equiv] at h
  funext i
  change (U *ᵥ (x ∘ Fin.rev)) ∘ Fin.rev = b ∘ Fin.rev at h
  simpa only [Function.comp_apply, Fin.rev_rev] using congrFun h i.rev

variable [DecidableEq F]

/-- Check pivots from the last row to the first, with exact arithmetic counts. -/
def checkedBackSubstitute : Option (FlopCount (Fin n → F)) :=
  (forwardSubstituteCounted (U.submatrix Fin.revPerm Fin.revPerm) (b ∘ Fin.rev)
    n le_rfl).map fun s => { s with value := s.value ∘ Fin.rev }

theorem checkedBackSubstitute_eq_reverse :
    checkedBackSubstitute U b =
      (forwardSubstituteCounted (U.submatrix Fin.revPerm Fin.revPerm) (b ∘ Fin.rev)
        n le_rfl).map fun s => { s with value := s.value ∘ Fin.rev } := by
  rw [checkedBackSubstitute]

/-- On upper triangular inputs the checked procedure rejects singular matrices.
Otherwise it agrees with the existing recursive upper solver and uses n² flops. -/
theorem checkedBackSubstitute_spec (hU : U.IsUpperTriangular) :
    match checkedBackSubstitute U b with
    | none => U.det = 0
    | some s => U.det ≠ 0 ∧ s.value = backSubstitute U b ∧
        s.muls + s.adds + s.divs = n ^ 2 := by
  have hl := reverse_lower U hU
  have hd := det_submatrix_equiv_self Fin.revPerm U
  unfold checkedBackSubstitute
  by_cases hu : U.det = 0
  · rw [forwardSubstituteCounted_eq]
    have h := forwardSubstituteRows_spec _ (b ∘ Fin.rev) hl n le_rfl
    cases hx : forwardSubstituteRows (U.submatrix Fin.revPerm Fin.revPerm) (b ∘ Fin.rev)
        n le_rfl with
    | none => exact hu
    | some x =>
      rw [hx] at h
      exact (hl.det_ne_zero_iff.mpr (fun i => (h.1 i i.isLt).1) (hd.trans hu)).elim
  · obtain ⟨s, hs, he, _, _, _, hc⟩ := forwardSubstituteCounted_flops _
      (b ∘ Fin.rev) hl (hd.symm ▸ hu)
    rw [hs, Option.map_some]
    have hi := U.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hu)
    refine ⟨hu, mulVec_injective_of_isUnit hi ?_, hc⟩
    exact (reverse_solution U b s.value he).trans
      (mulVec_backSubstitute U b hU (hU.det_ne_zero_iff.mp hu)).symm

section

variable (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (e : ForwardErrors n)

/-- Back substitution with local relative errors in reverse row and column order. -/
@[expose] noncomputable def roundedBack : Fin n → ℝ :=
  roundedForward (A.submatrix Fin.revPerm Fin.revPerm) (c ∘ Fin.rev) e ∘ Fin.rev

/-- Equation (3.1.2) with the same finite remainder as the lower solve. -/
theorem roundedBack_backward (hA : A.IsUpperTriangular) (hd : A.det ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) (hn : n * u ≤ 0.01)
    (hp : ∀ i j, |e.product i j| ≤ u)
    (ha : ∀ (i : Fin n) (j : Fin i.val), j.val ≠ 0 → |e.addition i j| ≤ u)
    (hs : ∀ i : Fin n, i.val ≠ 0 → |e.subtraction i| ≤ u) (hv : ∀ i, |e.division i| ≤ u) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, (A + E) *ᵥ roundedBack A c e = c ∧
      ∀ i j, |E i j| ≤ (n * u + 8 * (n * u) ^ 2) * |A i j| := by
  obtain ⟨E, he, hb⟩ := roundedForward_backward _ (c ∘ Fin.rev) e (reverse_lower A hA)
    (by rwa [det_submatrix_equiv_self]) hu hn hp ha hs hv
  refine ⟨E.submatrix Fin.rev Fin.rev, ?_, ?_⟩
  · apply reverse_solution
    have hh : (A + E.submatrix Fin.rev Fin.rev).submatrix Fin.revPerm Fin.revPerm =
        A.submatrix Fin.revPerm Fin.revPerm + E := by
      ext i j
      change A i.rev j.rev + E i.rev.rev j.rev.rev = A i.rev j.rev + E i j
      rw [Fin.rev_rev, Fin.rev_rev]
    rw [hh]
    exact he
  · intro i j
    have h := hb i.rev j.rev
    change |E i.rev j.rev| ≤ _ * |A i.rev.rev j.rev.rev| at h
    rwa [Fin.rev_rev, Fin.rev_rev] at h

end

end Cslib.LinearAlgebra
