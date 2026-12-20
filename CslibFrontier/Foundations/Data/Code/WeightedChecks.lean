/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ErasureDecoding
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ReedSolomonDual

/-!
# Mixed decoding of generalized Reed–Solomon codes

Multiplying each received symbol by its parity-check weight turns the matrix syndrome
into consecutive power checks starting at exponent zero. Over a field, nonzero weights preserve
the locations of errors. After decoding, divide out the weights to recover the full word.

## Main definitions

* `grsParityCheck` is the matrix with a prescribed multiplier for each column.

## Main results

* `syndrome_grsParityCheck` identifies the matrix syndrome with polynomial coefficients.
* `grs_erasureBMDecode_eq` recovers the word and characterizes a zero syndrome.
* `reedSolomon_erasureBMDecode_eq` uses the Lagrange weights at arbitrary distinct
  nonzero evaluation points.

## References

* [Roth2006], §§6.1–6.2, pp. 183–185, for the definitions of the check matrix,
  syndrome entries and syndrome polynomial. Here the identification of the library's
  matrix and polynomial APIs and the mixed decoding consequences of `erasureBMDecode_eq`
  are original derivations.
-/

public section

namespace Cslib.Code

open Polynomial Finset BerlekampMasseyBCHForney

variable {F : Type*} [Field F] {n r b : ℕ} {loc v c : Fin n → F}

/-- The parity-check matrix of [Roth2006], §6.1, pp. 183–184. Rows start at exponent zero.
The multipliers are parity-check weights. -/
@[expose] def grsParityCheck {ι R : Type*} [Monoid R] (loc v : ι → R) (r : ℕ) :
    Matrix (Fin r) ι R :=
  Matrix.of fun j i => v i * loc i ^ j.val

/-- The library's matrix syndrome agrees with the coefficients returned by
`bchSyndromePrefix` on the weighted word. -/
theorem syndrome_grsParityCheck (loc v w : Fin n → F) (j : Fin r) :
    syndrome (grsParityCheck loc v r) w j =
      (bchSyndromePrefix loc 0 r (w * v)).coeff j.val := by
  rw [syndrome_eq, bchSyndromePrefix_coeff _ _ _ _ j.isLt, zero_add]
  simp only [Matrix.mulVec, dotProduct, grsParityCheck, Matrix.of_apply, Pi.mul_apply]
  exact sum_congr rfl fun i _ => by rw [mul_comm _ (w i), mul_assoc]

/-- Diagonal scaling of the word eliminates arbitrary column multipliers. -/
theorem mem_parityCheckCode_grsParityCheck {ι R : Type*} [Fintype ι] [CommRing R]
    {loc v c : ι → R} :
    c ∈ parityCheckCode (grsParityCheck loc v r) ↔
      ∀ j < r, ∑ i, (c * v) i * loc i ^ (0 + j) = 0 := by
  rw [mem_parityCheckCode_iff_forall_dotProduct, Fin.forall_iff]
  simp [grsParityCheck, dotProduct, mul_comm, mul_left_comm, mul_assoc]

variable [DecidableEq F]

/-- Within the mixed decoding radius the raw syndrome vanishes exactly when the received
word agrees with the codeword even at the erased positions. -/
theorem bchSyndromePrefix_eq_zero_iff (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    {w c : Fin n → F} {E : Finset (Fin n)}
    (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ r) :
    bchSyndromePrefix loc b r w = 0 ↔ w = c := by
  constructor
  · intro hz
    rw [← erasureBMDecode_eq hne hinj hc budget]
    funext i
    simp [erasureBMDecode, hz]
  · rintro rfl
    unfold bchSyndromePrefix
    exact sum_eq_zero fun i hi => by rw [hc i (mem_range.mp hi), map_zero]

/-- Scaling preserves disagreements on unerased coordinates. The mixed decoder
recovers the entire word and the syndrome vanishes precisely for an unchanged
word, including the values supplied at erased coordinates. -/
theorem grs_erasureBMDecode_eq (hn : ∀ i, loc i ≠ 0) (hi : Function.Injective loc)
    (hv : ∀ i, v i ≠ 0) (hc : c ∈ parityCheckCode (grsParityCheck loc v r))
    {w : Fin n → F} {E : Finset (Fin n)}
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ r) :
    erasureBMDecode loc 0 r E (w * v) / v = c ∧
      (bchSyndromePrefix loc 0 r (w * v) = 0 ↔ w = c) := by
  have checks := mem_parityCheckCode_grsParityCheck.mp hc
  have h : disagreementsOutside E (w * v) (c * v) = disagreementsOutside E w c := by
    ext i
    simp [disagreementsOutside, hv i]
  rw [← h] at budget
  rw [erasureBMDecode_eq hn hi checks budget, bchSyndromePrefix_eq_zero_iff hn hi checks budget]
  refine ⟨funext fun i => mul_div_cancel_right₀ _ (hv i), ?_⟩
  simp only [funext_iff, Pi.mul_apply, mul_left_inj' (hv _)]

/-- Mixed decoding of the evaluation code on arbitrary distinct nonzero points.
The inverse Lagrange denominators supply the parity-check weights. -/
theorem reedSolomon_erasureBMDecode_eq {k : ℕ}
    (hn : ∀ i, loc i ≠ 0) (hi : Function.Injective loc) (hc : c ∈ reedSolomon loc k)
    {w : Fin n → F} {E : Finset (Fin n)}
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ n - k) :
    let v := Lagrange.nodalWeight univ loc
    erasureBMDecode loc 0 (n - k) E (w * v) / v = c := by
  intro v
  have hv (i) : v i ≠ 0 := Lagrange.nodalWeight_ne_zero hi.injOn (mem_univ i)
  have h : c ∈ parityCheckCode (grsParityCheck loc v (n - k)) := by
    apply mem_parityCheckCode_grsParityCheck.mpr
    intro j hj
    simpa only [v, Pi.mul_apply, Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
      Lagrange.eval_nodal, zero_add] using
      (LinearCodeIOPP.mem_reedSolomon_iff_orthog (by omega : k ≤ n) hi c).mp hc ⟨j, hj⟩
  exact (grs_erasureBMDecode_eq hn hi hv h budget).1

end Cslib.Code
