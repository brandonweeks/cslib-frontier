/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding
public import Mathlib.Algebra.CharP.Two

/-!
# Two forms of Forney correction in characteristic two

For a locator `Λ`, one can evaluate the derivative by visiting just the odd coefficients,
or keep those coefficients at their original indices and evaluate `X * Λ'`. In the latter
convention the numerator is the low part of `Λ * (1 + X * S)`, where `S` is the syndrome.
At a nonzero locator root both numerator and denominator acquire the same factor.

For a coefficient array, reduction of the evaluator product modulo `X ^ t` keeps the
first `t` entries. The derivative array takes entry `i + 1` of the locator at even
indices `i` and zero at odd indices.
-/

public section

open Polynomial

namespace Cslib.ForMathlib.Polynomial

/-- Reduction modulo `X ^ n` keeps exactly the coefficients of degree below `n`. -/
theorem coeff_modByMonic_X_pow {R : Type*} [Ring R] (p : R[X]) (n i : ℕ) :
    (p %ₘ X ^ n).coeff i = if i < n then p.coeff i else 0 := by
  nontriviality R
  split
  next hi =>
    have h := X_pow_dvd_iff.mp (dvd_modByMonic_sub p (X ^ n)) i hi
    rwa [coeff_sub, sub_eq_zero] at h
  next hi =>
    have hd : (p %ₘ X ^ n).degree < ↑n := by
      simpa only [degree_X_pow] using degree_modByMonic_lt p (monic_X_pow n)
    exact (degree_lt_iff_coeff_zero _ _).mp hd i (le_of_not_gt hi)

/-- In characteristic two, differentiation shifts odd coefficients down one place
and discards even coefficients. -/
theorem coeff_derivative_of_char_two {R : Type*} [Semiring R] [CharP R 2] (p : R[X]) (i : ℕ) :
    p.derivative.coeff i = if Even i then p.coeff (i + 1) else 0 := by
  rw [coeff_derivative, ← Nat.cast_succ, CharTwo.natCast_eq_ite]
  by_cases h : Even i <;> simp [Nat.even_add_one, h]

end Cslib.ForMathlib.Polynomial

namespace Cslib.Code.BerlekampMasseyBCHForney

open Finset
open Cslib.ForMathlib.Polynomial (coeff_derivative_of_char_two)

section Odd

variable {R : Type*} [CommSemiring R] [CharP R 2] {p : R[X]} {d : ℕ}

/-- Evaluate the formal derivative from odd-indexed coefficients, lowering exponents by one. -/
theorem eval_derivative_eq_sum_odd (hd : p.natDegree ≤ d) (x : R) :
    p.derivative.eval x =
      ∑ i ∈ range (d + 1) with Odd i, p.coeff i * x ^ (i - 1) := by
  rw [sum_filter, sum_range_succ']
  simp only [show ¬Odd 0 by decide, ↓reduceIte, add_zero, Nat.add_sub_cancel]
  by_cases h : p.natDegree = 0
  · rw [derivative_of_natDegree_zero h, eval_zero]
    symm
    exact sum_eq_zero fun i _ => by simp [coeff_eq_zero_of_natDegree_lt (show
      p.natDegree < i + 1 by omega)]
  rw [eval_eq_sum_range' ((natDegree_derivative_lt h).trans_le hd)]
  refine sum_congr rfl fun i _ => ?_
  simp only [coeff_derivative_of_char_two, Nat.odd_add_one, Nat.not_odd_iff_even, ite_mul, zero_mul]

/-- Keeping the odd coefficients at their original indices multiplies the derivative by `X`. -/
theorem sum_odd_eq_X_mul_derivative (hd : p.natDegree ≤ d) :
    (∑ i ∈ range (d + 1) with Odd i, monomial i (p.coeff i)) = X * p.derivative := by
  nontriviality R
  have hdeg : (X * p.derivative).natDegree ≤ d := by
    by_cases h : p.natDegree = 0
    · simp [derivative_of_natDegree_zero h]
    have := natDegree_derivative_lt h
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  conv_rhs => rw [as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le hdeg)]
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [C_mul_X_pow_eq_monomial]
  cases i with
  | zero => simp
  | succ i =>
    simp only [coeff_X_mul, coeff_derivative_of_char_two, Nat.odd_add_one, Nat.not_odd_iff_even,
      apply_ite (monomial (i + 1)), map_zero]

end Odd

variable {F : Type*} [Field F]

/-- The auxiliary polynomial in the convention that keeps odd coefficients at their
original indices. The constant coefficient of the locator is normalized to one.
Coefficient `i + 1` uses just the first `i + 1` syndrome coefficients. -/
@[expose] noncomputable def forneyAuxiliary (t : ℕ) (Λ S : F[X]) : F[X] :=
  1 + ∑ i ∈ range t, monomial (i + 1)
    (S.coeff i + (∑ j ∈ range i, Λ.coeff (j + 1) * S.coeff (i - 1 - j)) + Λ.coeff (i + 1))

/-- The coefficient recurrence computes `Λ + X * Ω` under the key equation.
Only agreement modulo `X ^ t` is required. -/
theorem auxiliary_eq_of_key_equation {Λ Ω S : F[X]} {t : ℕ}
    (h0 : Λ.coeff 0 = 1) (hΛ : Λ.natDegree ≤ t) (hΩ : Ω = 0 ∨ Ω.natDegree < t)
    (hkey : X ^ t ∣ Λ * S - Ω) :
    forneyAuxiliary t Λ S = Λ + X * Ω := by
  have h : (X * Ω).natDegree ≤ t := by
    rcases hΩ with rfl | hΩ
    · simp
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have hd := Nat.lt_succ_of_le ((natDegree_add_le _ _).trans (max_le hΛ h))
  conv_rhs => rw [as_sum_range_C_mul_X_pow' _ hd, sum_range_succ', add_comm]
  rw [forneyAuxiliary, coeff_add, coeff_X_mul_zero, h0, add_zero, map_one, pow_zero, mul_one]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have eq := (X_pow_dvd_iff.mp hkey) i (mem_range.mp hi)
  rw [coeff_sub, sub_eq_zero, poly_coeff_mul_eq_sum_range, sum_range_succ', h0, one_mul,
    Nat.sub_zero, add_comm] at eq
  rw [C_mul_X_pow_eq_monomial, coeff_add, coeff_X_mul, ← eq, add_comm (Λ.coeff _)]
  simp [Nat.sub_sub, Nat.add_comm]

/-- At a true error position, the auxiliary polynomial divided by the odd part of the
locator recovers the symbol error. The first check has exponent one. -/
theorem forney_auxiliary_eq_error [CharP F 2] [DecidableEq F] {n t : ℕ}
    {loc : Fin n → F} (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    {c e : Fin n → F} (hc : IsAlternantBCHWord loc 1 t c) (he : cyclicWordWeight e ≤ t)
    {i : Fin n} (hi : e i ≠ 0) :
    let Λ := bchErrorLocator loc e
    let S := bchSyndromePoly loc 1 t (c + e)
    let Z := forneyAuxiliary t Λ S
    let odd := ∑ j ∈ range (t + 1) with Odd j, monomial j (Λ.coeff j)
    odd.eval (loc i)⁻¹ ≠ 0 ∧ Z.eval (loc i)⁻¹ / odd.eval (loc i)⁻¹ = e i := by
  obtain ⟨h0, hd, hΩ, _, hk, hr, hf⟩ :=
    bch_key_equation_and_forney_formula loc hne hinj 1 t hc he
  obtain ⟨hder, hval⟩ := hf i hi
  have aux := auxiliary_eq_of_key_equation h0 (hd.trans_le he)
    (hΩ.imp_right (fun h => h.trans_le he)) ((pow_dvd_pow X (by omega : t ≤ 2 * t)).trans hk)
  dsimp only
  rw [sum_odd_eq_X_mul_derivative (hd.trans_le he), aux, eval_add, (hr i).mpr hi,
    zero_add, eval_mul, eval_mul, eval_X]
  refine ⟨mul_ne_zero (inv_ne_zero (hne i)) hder, ?_⟩
  rw [mul_div_mul_left _ _ (inv_ne_zero (hne i)), div_eq_mul_inv]
  rw [CharTwo.neg_eq, pow_one, mul_inv_cancel₀ (hne i), one_mul] at hval
  exact hval.symm

end Cslib.Code.BerlekampMasseyBCHForney
