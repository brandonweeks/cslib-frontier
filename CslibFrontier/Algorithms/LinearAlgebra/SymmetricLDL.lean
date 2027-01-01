/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.PackedLU
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitUpperTriangular
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LDL

/-!
# Symmetric indefinite LDLᵀ from checked LU

[GolubVanLoan2013], §4.1.2, Theorem 4.1.3, p. 157. The diagonal of the upper
factor supplies D even if its last entry vanishes. No sign assumption is needed.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix GershgorinAndMMatrix
open Cslib.ForMathlib.Matrix

variable {ι R : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq ι] [CommRing R]
  {L U : Matrix ι ι R}

/-- For a symmetric product, the upper factor is the row-scaled transpose
of the unit lower factor. This identity needs no nonzero pivots. -/
theorem upper_eq_diagonal_mul_transpose (hs : (L * U).IsSymm)
    (hl : L.IsLowerTriangular) (hd : ∀ i, L i i = 1) (hu : U.IsUpperTriangular) :
    U = diagonal U.diag * Lᵀ := by
  have h : IsUnitUpperTriangular (V := ιᵒᵈ) L :=
    isUnitUpperTriangular_iff.mpr ⟨hl, hd⟩
  let := (Matrix.isUnit_of_isLowerTriangular hl hd).invertible
  have ht : (L⁻¹)ᵀ.IsUpperTriangular := fun i j hij =>
    h.inv.apply_of_lt (i := j) (j := i) hij
  have he : U * (L⁻¹)ᵀ = L⁻¹ * (L * U) * (L⁻¹)ᵀ := by
    rw [inv_mul_cancel_left_of_invertible]
  have hs' : (U * (L⁻¹)ᵀ).IsSymm := by
    rw [he]
    change _ᵀ = _
    rw [transpose_mul, transpose_transpose, transpose_mul, hs.eq, ← Matrix.mul_assoc]
  have hz := hu.mul ht
  have hh : U * (L⁻¹)ᵀ = diagonal U.diag := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hs'.apply j i, hz hij, diagonal_apply_ne _ hij.ne]
    · have hi := congrFun (hu.diag_mul ht) i
      have hii : L⁻¹ i i = 1 := h.inv.apply_diag i
      simpa [diag_apply, hii] using hi
    · rw [hz hij, diagonal_apply_ne _ hij.ne']
  rw [← hh, Matrix.mul_assoc, ← transpose_mul, mul_inv_of_invertible, transpose_one,
    Matrix.mul_one]

variable {F : Type*} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}

/-- Theorem 4.1.3. The checked packed output gives the unique unit lower
and diagonal factors whenever the proper leading minors are nonzero. -/
theorem packedLU_ldlt [DecidableEq F] (hs : A.IsSymm)
    (hm : ∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0) :
    ∃ P, packedLU A = some P ∧
      (packedLower P).IsLowerTriangular ∧ (∀ i, packedLower P i i = 1) ∧
      A = packedLower P * diagonal P.diag * (packedLower P)ᵀ ∧
      ∀ M : Matrix (Fin n) (Fin n) F, ∀ d : Fin n → F,
        M.IsLowerTriangular → (∀ i, M i i = 1) → A = M * diagonal d * Mᵀ →
        M = packedLower P ∧ d = P.diag := by
  obtain ⟨P, hp, hl, hd, hu, he, _, huniq⟩ := packedLU_factorization A hm
  refine ⟨P, hp, hl, hd, ?_, ?_⟩
  · have ht := upper_eq_diagonal_mul_transpose
      (he.symm ▸ hs : (packedLower P * packedUpper P).IsSymm)
      hl hd hu
    have hdiag : (packedUpper P).diag = P.diag := by ext; simp [packedUpper]
    rw [← he, Matrix.mul_assoc, ← hdiag, ← ht]
  · intro M d hM hdM hA
    have ht : (diagonal d * Mᵀ).IsUpperTriangular := by
      intro i j hij
      rw [diagonal_mul, transpose_apply, hM (i := j) (j := i) hij, mul_zero]
    rw [Matrix.mul_assoc] at hA
    obtain ⟨hL, hU⟩ := huniq M _ hM hdM ht hA.symm
    refine ⟨hL, funext fun i => ?_⟩
    simpa [diagonal_mul, hdM, packedUpper] using
      congrArg (fun X : Matrix (Fin n) (Fin n) F => X i i) hU

-- A negative first pivot and a zero final pivot are both permitted.
private example :
    let M : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![-1, 0]
    ∃ P, packedLU M = some P ∧ M = packedLower P * diagonal P.diag * (packedLower P)ᵀ := by
  intro M
  have hs : M.IsSymm := by simp [M, Matrix.IsSymm]
  have hm : ∀ k : Fin 2, k.val + 1 < 2 → sylvesterLeadingMinor M k ≠ 0 := by
    intro k hk
    have : k = 0 := by omega
    rw [this, sylvesterLeadingMinor_zero]
    simp [M]
  obtain ⟨P, hp, _, _, he, _⟩ := packedLU_ldlt hs hm
  exact ⟨P, hp, he⟩

end Cslib.LinearAlgebra
