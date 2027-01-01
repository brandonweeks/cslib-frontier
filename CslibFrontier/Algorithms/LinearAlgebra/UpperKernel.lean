/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.UpperSolve
import Mathlib.Algebra.BigOperators.Fin

/-!
# A kernel witness for a singular triangular matrix

[GolubVanLoan2013], P3.1.1, p. 110. With the last coordinate fixed at −1,
the remaining coordinates solve the nonsingular leading system with the
last column as right hand side.
-/

public section

namespace Cslib.LinearAlgebra

open Query FlopQuery Matrix

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  (U : Matrix (Fin (n + 1)) (Fin (n + 1)) F)

/-- Solve the leading triangular system, then append the constant −1. -/
def upperKernelCandidate {K : Type} [Zero K] [DecidableEq K] [One K] [Neg K]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
  Option.map (fun (s : Fin n → K) => Fin.snoc (α := fun _ => K) s (-1 : K)) <$>
    (checkedBackSubstitute (A.submatrix Fin.castSucc Fin.castSucc)
      (fun i => A i.castSucc (Fin.last n)))

/-- If only the last pivot vanishes, the candidate is a nonzero null vector.
The leading solve costs n² scalar operations. Appending a constant costs no arithmetic. -/
theorem upperKernelCandidate_spec (hu : U.IsUpperTriangular)
    (hd : ∀ i : Fin n, U i.castSucc i.castSucc ≠ 0)
    (hz : U (Fin.last n) (Fin.last n) = 0) :
    ∃ s, (upperKernelCandidate U).eval honest = some s ∧ s (Fin.last n) = -1 ∧
      s ≠ 0 ∧ U *ᵥ s = 0 ∧
        (upperKernelCandidate U).cost honest (weight 1 1 1) = n ^ 2 := by
  let T := U.submatrix Fin.castSucc Fin.castSucc
  let b := fun i : Fin n => U i.castSucc (Fin.last n)
  have ht : T.IsUpperTriangular := by
    intro i j h
    exact hu (i := i.castSucc) (j := j.castSucc) (Fin.castSucc_lt_castSucc_iff.mpr h)
  have h := checkedBackSubstitute_spec T b ht
  simp only [upperKernelCandidate, FreeM.eval_map, FreeM.cost_map]
  cases he : (checkedBackSubstitute T b).eval honest with
  | none =>
    rw [he] at h
    exact (ht.det_ne_zero_iff.mpr hd h).elim
  | some s =>
    rw [he] at h
    refine ⟨Fin.snoc (α := fun _ => F) s (-1 : F), ?_, ?_, ?_, ?_, h.2.2⟩
    · rfl
    · simp
    · intro hv
      simpa using congrFun hv (Fin.last n)
    · have hs : T *ᵥ s = b := h.2.1.symm ▸ mulVec_backSubstitute T b ht hd
      funext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      cases i using Fin.lastCases with
      | last =>
        have heq (j : Fin n) : U (Fin.last n) j.castSucc = 0 :=
          hu (i := Fin.last n) (j := j.castSucc) (Fin.castSucc_lt_last j)
        simp [heq, hz]
      | cast i =>
        have hi := congrFun hs i
        simp only [Matrix.mulVec, dotProduct, T, b, submatrix_apply] at hi
        simp [hi]

end Cslib.LinearAlgebra
