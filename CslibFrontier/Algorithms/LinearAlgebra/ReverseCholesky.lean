/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.GaxpyCholesky
public import Mathlib.Data.Fin.Rev
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ReverseTriangular

/-!
# Upper factors with the transpose on the right

[GolubVanLoan2013], P4.2.2, printed p. 173. Both axes are reversed before
factorization and the stored lower triangle is reversed back afterwards.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Cslib.ForMathlib.Matrix

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

/-- Compute the upper factor in A = RRᵀ. -/
noncomputable def reverseCholesky : Option (Matrix (Fin n) (Fin n) ℝ) :=
  (gaxpyCholesky (A.submatrix Fin.revPerm Fin.revPerm) n le_rfl).map fun B =>
    Matrix.of fun i j => if i ≤ j then B i.rev j.rev else 0

private theorem rev_rev :
    (A.submatrix Fin.revPerm Fin.revPerm).submatrix Fin.revPerm Fin.revPerm = A := by
  ext i j
  change A i.rev.rev j.rev.rev = _
  simp

theorem reverseCholesky_spec (ha : A.PosDef) :
    ∃ R, reverseCholesky A = some R ∧ R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧
      A = R * Rᵀ ∧ ∀ T : Matrix (Fin n) (Fin n) ℝ,
        T.IsUpperTriangular → (∀ i, 0 < T i i) → A = T * Tᵀ → T = R := by
  let e := (Fin.revPerm : Equiv.Perm (Fin n))
  obtain ⟨B, hb, _, G, ⟨hl, hd, he, hs⟩, _⟩ := gaxpyCholesky_full (ha.submatrix e.injective)
  refine ⟨G.submatrix e e, ?_, ?_, fun i => hd _, ?_, ?_⟩
  · rw [reverseCholesky, hb, Option.map_some, Option.some.injEq]
    ext i j
    rw [of_apply]
    split
    · exact hs _ _ (Fin.rev_le_rev.mpr ‹_›)
    · exact (hl (i := i.rev) (j := j.rev) (Fin.rev_lt_rev.mpr (lt_of_not_ge ‹_›))).symm
  · rw [← submatrix_rev_lower_iff, rev_rev]
    exact hl
  · rw [transpose_submatrix, submatrix_mul_equiv, ← he]
    exact (rev_rev A).symm
  · intro T ht hp h
    have ht' := (submatrix_rev_lower_iff T).mpr ht
    have hu := cholesky_unique ht' (fun i => hp _) hl hd (by
      rw [transpose_submatrix, submatrix_mul_equiv, ← h, he])
    exact (rev_rev T).symm.trans (congrArg (fun M => Matrix.submatrix M e e) hu)

end Cslib.LinearAlgebra
