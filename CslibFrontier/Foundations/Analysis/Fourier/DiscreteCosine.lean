/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The discrete cosine transform

The discrete cosine transform writes a real signal on `n` points as a sum of `n` cosines. It is used
in the compression of speech, sound and images, because the energy of a signal is often concentrated
in the first coefficients.

## Main definitions

* `Cslib.DiscreteTime.dct`, `Cslib.DiscreteTime.idct`: the transform and its inverse.

## Main results

* `Cslib.DiscreteTime.idct_dct`, `Cslib.DiscreteTime.dct_idct`: each undoes the other.
* `Cslib.DiscreteTime.sum_sq_eq_dct`: Parseval's identity.

## References

* [A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, third
  edition][OppenheimSchafer2026], the DCT-2, equations (8.155) to (8.157) (pp. 675-676). The
  coefficients there are `2 * n` times those of `dct`, and the weights are half of `dctWeight`.
  Parseval's theorem (8.177) (p. 679) is printed with the factor `1 / N`, but with these definitions
  the factor is `1 / (2 * N)`: for `N = 1` the only coefficient is `2 * x 0` and its weight is
  `1 / 2`. `sum_sq_eq_dct` is the corrected identity.
-/

public section
open Finset Real
namespace Cslib.DiscreteTime
variable {n : ℕ}

/-- The cosine with number `k` at time `j`, on `n` points. -/
@[expose] noncomputable def dctCos (k j : Fin n) : ℝ := cos (π * k * (j + 1 / 2) / n)

/-- The weight of the coefficient `k` in the inverse transform. -/
@[expose] def dctWeight (k : Fin n) : ℝ := if (k : ℕ) = 0 then 1 else 2

/-- The **discrete cosine transform** (DCT-2) on `n` points: the mean of the signal times each
cosine. -/
@[expose] noncomputable def dct (x : Fin n → ℝ) (k : Fin n) : ℝ := (∑ j, x j * dctCos k j) / n

/-- The inverse of `dct`. -/
@[expose] noncomputable def idct (c : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ k, dctWeight k * c k * dctCos k j

/-- A cosine whose frequency is a nonzero multiple of `1 / (2 * n)` below `1` sums to zero over the
midpoints. Mathlib's `Polynomial.Chebyshev.sumZeroes_T_of_not_dvd` has the same content, but the
body of `sumZeroes` is not exposed to modules. -/
private theorem sum_cos_eq_zero {m : ℤ} (hm : m ≠ 0) (hlt : |m| < 2 * n) :
    ∑ j : Fin n, cos (π * m * (j + 1 / 2) / n) = 0 := by
  have hn : (0 : ℝ) < n := by have := abs_nonneg m; exact_mod_cast (by omega : 0 < n)
  have hlt' : |(m : ℝ)| < 2 * n := by exact_mod_cast hlt
  obtain ⟨hl, hr⟩ := abs_lt.1 hlt'
  have hs : sin (π * m / n / 2) ≠ 0 := by
    rw [Ne, sin_eq_zero_iff_of_lt_of_lt]
    · have : (m : ℝ) ≠ 0 := mod_cast hm
      positivity
    · rw [div_div, lt_div_iff₀ (by positivity)]; nlinarith [pi_pos]
    · rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have h := sin_mul_sum_cos n (π * m / n) (π * m / (2 * n))
  rw [show (n : ℝ) * (π * m / n) / 2 = π * m / 2 by field_simp,
    show ((n : ℝ) - 1) * (π * m / n) / 2 + π * m / (2 * n) = π * m / 2 by field_simp; ring] at h
  have h0 : sin (π * m / 2) * cos (π * m / 2) = 0 := by
    have := sin_two_mul (π * m / 2)
    rw [show 2 * (π * m / 2) = m * π by ring, sin_int_mul_pi] at this
    linarith
  rw [Fin.sum_univ_eq_sum_range (fun j => cos (π * m * (j + 1 / 2) / n))]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) ((mul_eq_zero.1 (h.trans h0)).resolve_left hs)
  congr 1; field_simp

/-- **Orthogonality of the cosines.** -/
theorem sum_dctCos_mul_dctCos (k l : Fin n) :
    ∑ j, dctCos k j * dctCos l j = if k = l then n / dctWeight k else 0 := by
  have hk := k.isLt
  have hl := l.isLt
  have key (j : Fin n) : dctCos k j * dctCos l j =
      (cos (π * ((k - l : ℤ) : ℝ) * (j + 1 / 2) / n) +
        cos (π * ((k + l : ℤ) : ℝ) * (j + 1 / 2) / n)) / 2 := by
    have := two_mul_cos_mul_cos (π * k * (j + 1 / 2) / n) (π * l * (j + 1 / 2) / n)
    rw [dctCos, dctCos, eq_div_iff two_ne_zero, mul_comm, ← mul_assoc, this]
    push_cast; congr 2 <;> ring
  simp_rw [key, ← sum_div, sum_add_distrib]
  split_ifs with h
  · subst h
    by_cases h0 : (k : ℕ) = 0
    · simp [h0, dctWeight]
    · rw [sum_cos_eq_zero (m := k + k) (by omega) (by rw [abs_lt]; omega)]
      simp [h0, dctWeight]
  · have : (k : ℕ) ≠ l := fun e => h (Fin.ext e)
    rw [sum_cos_eq_zero (by omega) (by rw [abs_lt]; omega),
      sum_cos_eq_zero (by omega) (by rw [abs_lt]; omega)]
    simp

private theorem dctWeight_pos (k : Fin n) : 0 < dctWeight k := by
  unfold dctWeight; split <;> norm_num

/-- The transform undoes its inverse. -/
theorem dct_idct (c : Fin n → ℝ) : dct (idct c) = c := by
  ext k
  have hn : (n : ℝ) ≠ 0 := by have := k.isLt; exact_mod_cast (by omega : n ≠ 0)
  simp_rw [dct, idct, sum_mul]
  rw [sum_comm, div_eq_iff hn]
  simp_rw [mul_assoc, ← mul_sum, sum_dctCos_mul_dctCos]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  field_simp [(dctWeight_pos k).ne']

/-- **Inversion**: the inverse transform recovers the signal from its coefficients. -/
theorem idct_dct (x : Fin n → ℝ) : idct (dct x) = x := by
  let F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := idct
      map_add' := fun a b => by ext j; simp [idct, mul_add, add_mul, sum_add_distrib]
      map_smul' := fun r a => by
        ext j
        simp only [idct, mul_sum, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact sum_congr rfl fun k _ => by ring }
  have hinj : Function.Injective F := Function.LeftInverse.injective (g := dct) dct_idct
  obtain ⟨c, rfl⟩ := LinearMap.injective_iff_surjective.1 hinj x
  exact congrArg idct (dct_idct c)

/-- **Parseval's identity** for the discrete cosine transform: the energy of the signal is `n` times
the energy of the coefficients, weighted by `dctWeight`. -/
theorem sum_sq_eq_dct (x : Fin n → ℝ) : ∑ j, x j ^ 2 = n * ∑ k, dctWeight k * dct x k ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h (k : Fin n) : ∑ j, x j * dctCos k j = n * dct x k := by rw [dct]; field_simp
  calc ∑ j, x j ^ 2 = ∑ j, x j * idct (dct x) j := by rw [idct_dct]; simp [sq]
    _ = ∑ k, dctWeight k * dct x k * ∑ j, x j * dctCos k j := by
      simp_rw [idct, mul_sum]; rw [sum_comm]; congr! 2; ring
    _ = _ := by simp_rw [h, mul_sum]; congr! 1; ring

end Cslib.DiscreteTime
