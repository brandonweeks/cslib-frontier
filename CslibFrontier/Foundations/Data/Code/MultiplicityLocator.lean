/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.PowerSeries.PowerSums
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Error locators with multiplicities

An error word with integer values `m` and locators `α` has two locator polynomials: the product of
`(1 - α_j X) ^ m_j` over the positive entries, and the product of `(1 - α_j X) ^ (-m_j)` over the
negative ones. The first is `posLocator α m` and the second is `posLocator α (-m)`. They play the
part of the error-locator polynomial when errors are counted in the Lee metric [Roth2006],
§§10.3–10.4.

## Main definitions

* `Cslib.Code.posLocator`: the locator polynomial of the positive part of an integer word.
* `Cslib.Code.locatorRatio`: the power series of the ratio of the two locator polynomials.

## Main results

* `Cslib.Code.rootMultiplicity_posLocator`: the multiplicity of `α_i⁻¹` is the positive part of
  the entry at `i`.
* `Cslib.Code.isCoprime_posLocator_neg`: the two locator polynomials are coprime.
* `Cslib.Code.isNewtonPair_locatorRatio`: Newton's identities for the ratio of the two and the
  syndrome of the word.
* `Cslib.Code.eq_zero_of_sum_mul_pow_eq_zero`: an integer word whose positive and negative parts
  are both less than `N` is zero if its power sums at `1, …, N - 1` vanish.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §§10.3–10.4, pp. 302–311][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial Cslib.ForMathlib.PowerSeries

variable {ι E : Type*} [Fintype ι] [Field E] {α : ι → E} {m : ι → ℤ}

/-- The product of `(1 - α_j X) ^ m_j` over the positive entries of an integer word `m`. The
product over the negative entries is `posLocator α (-m)`. -/
noncomputable def posLocator (α : ι → E) (m : ι → ℤ) : E[X] :=
  ∏ j, (1 - C (α j) * X) ^ (m j).toNat

private theorem one_sub_eq {a : E} (ha : a ≠ 0) :
    (1 - C a * X : E[X]) = C (-a) * (X - C a⁻¹) := by
  rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ ha]
  simp only [C_neg, C_1]
  ring

private theorem one_sub_ne_zero (a : E) : (1 - C a * X : E[X]) ≠ 0 := fun h => by
  simpa using congrArg (eval 0) h

private theorem isCoprime_one_sub {a b : E} (hab : a ≠ b) :
    IsCoprime (1 - C a * X : E[X]) (1 - C b * X) := by
  have hne : a - b ≠ 0 := sub_ne_zero.2 hab
  refine ⟨C (-(a - b)⁻¹ * b), C ((a - b)⁻¹ * a), ?_⟩
  have h1 : C ((a - b)⁻¹) * (C a - C b) = (1 : E[X]) := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ hne, C_1]
  simp only [C_mul, C_neg]
  linear_combination h1

theorem posLocator_ne_zero (α : ι → E) (m : ι → ℤ) : posLocator α m ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (one_sub_ne_zero _)

@[simp]
theorem coeff_zero_posLocator (α : ι → E) (m : ι → ℤ) : (posLocator α m).coeff 0 = 1 := by
  simp [posLocator, coeff_zero_eq_eval_zero, eval_prod]

theorem posLocator_of_nonpos (α : ι → E) (h : ∀ j, m j ≤ 0) : posLocator α m = 1 :=
  prod_eq_one fun j _ => by rw [Int.toNat_of_nonpos (h j), pow_zero]

theorem natDegree_posLocator (h0 : ∀ j, α j ≠ 0) (m : ι → ℤ) :
    (posLocator α m).natDegree = ∑ j, (m j).toNat := by
  rw [posLocator, natDegree_prod _ _ fun _ _ => pow_ne_zero _ (one_sub_ne_zero _)]
  refine sum_congr rfl fun j _ => ?_
  rw [natDegree_pow, one_sub_eq (h0 j), natDegree_C_mul (neg_ne_zero.2 (h0 j)),
    natDegree_X_sub_C, mul_one]

/-- The multiplicity of `α_i⁻¹` as a root of the locator is the positive part of the entry at
`i`. -/
theorem rootMultiplicity_posLocator (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0) (m : ι → ℤ)
    (i : ι) : (posLocator α m).rootMultiplicity (α i)⁻¹ = (m i).toNat := by
  classical
  rw [← count_roots, posLocator,
    roots_prod _ _ (prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (one_sub_ne_zero _)),
    Multiset.count_bind, ← Finset.sum_eq_multiset_sum, sum_eq_single i]
  · rw [roots_pow, one_sub_eq (h0 i), roots_C_mul _ (neg_ne_zero.2 (h0 i)), roots_X_sub_C,
      Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
  · intro j _ hj
    rw [roots_pow, one_sub_eq (h0 j), roots_C_mul _ (neg_ne_zero.2 (h0 j)), roots_X_sub_C,
      Multiset.count_nsmul, Multiset.count_singleton,
      ite_eq_right fun h => hj (hα (inv_injective h)).symm, mul_zero]
  · simp

/-- The locators of the positive and the negative entries are coprime. -/
theorem isCoprime_posLocator_neg (hα : Function.Injective α) (m : ι → ℤ) :
    IsCoprime (posLocator α m) (posLocator α (-m)) := by
  refine IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rcases le_total (m i) 0 with h | h
    · rw [Int.toNat_of_nonpos h, pow_zero]
      exact isCoprime_one_left
    · rw [Pi.neg_apply, Int.toNat_of_nonpos (by omega : -m i ≤ 0), pow_zero]
      exact isCoprime_one_right
  · exact (isCoprime_one_sub fun h => hij (hα h)).pow

/-- A polynomial whose multiplicity at every `α_j⁻¹` is at least the positive part of the entry at
`j` is a multiple of the locator. -/
theorem posLocator_dvd (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0) {P : E[X]} (hP : P ≠ 0)
    (h : ∀ j, (m j).toNat ≤ P.rootMultiplicity (α j)⁻¹) : posLocator α m ∣ P := by
  refine Finset.prod_dvd_of_coprime
    (fun i _ j _ hij => (isCoprime_one_sub fun h => hij (hα h)).pow) fun j _ => ?_
  rw [one_sub_eq (h0 j), mul_pow, ← C_pow,
    (isUnit_C.2 (pow_ne_zero _ (neg_ne_zero.2 (h0 j))).isUnit).mul_left_dvd]
  exact (le_rootMultiplicity_iff hP).1 (h j)

private theorem coe_posLocator (α : ι → E) (m : ι → ℤ) :
    (posLocator α m : PowerSeries E) =
      ∏ j, (1 - PowerSeries.C (α j) * PowerSeries.X) ^ (m j).toNat := by
  rw [posLocator, ← coeToPowerSeries.ringHom_apply, map_prod]
  simp

/-- The coefficient sequence of the ratio of the locators of the positive and the negative
entries. -/
noncomputable def locatorRatio (α : ι → E) (m : ι → ℤ) : PowerSeries E :=
  posLocator α m * (posLocator α (-m) : PowerSeries E)⁻¹

theorem locatorRatio_mul (α : ι → E) (m : ι → ℤ) :
    locatorRatio α m * (posLocator α (-m) : PowerSeries E) = posLocator α m := by
  rw [locatorRatio, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, coeff_zero_posLocator]
  exact one_ne_zero

@[simp]
theorem coeff_zero_locatorRatio (α : ι → E) (m : ι → ℤ) :
    PowerSeries.coeff 0 (locatorRatio α m) = 1 := by
  have h := congrArg (PowerSeries.coeff 0) (locatorRatio_mul α m)
  rwa [PowerSeries.coeff_mul, Nat.antidiagonal_zero, sum_singleton, coeff_coe, coeff_coe,
    coeff_zero_posLocator, coeff_zero_posLocator, mul_one] at h

/-- **Newton's identities for an integer word**: the ratio of the two locator polynomials and the
power sums `∑ m_j α_j ^ ℓ`, `ℓ ≥ 1`. -/
theorem isNewtonPair_locatorRatio (α : ι → E) (m : ι → ℤ) (N : ℕ) :
    IsNewtonPair (fun i => PowerSeries.coeff i (locatorRatio α m))
      (fun ℓ => if ℓ = 0 then 0 else ∑ j, (m j : E) * α j ^ ℓ) N := by
  have h := ratio_mul_powerSumSeries univ univ (fun j => (m j).toNat) (fun j => ((-m) j).toNat)
    α α (ψ := locatorRatio α m) (by rw [← coe_posLocator, ← coe_posLocator, locatorRatio_mul])
  convert isNewtonPair_of_mul_eq (by rw [map_sub, coeff_powerSumSeries,
    coeff_powerSumSeries, ite_eq_left rfl, ite_eq_left rfl, sub_zero]) h N using 2 with ℓ
  rw [map_sub, coeff_powerSumSeries, coeff_powerSumSeries]
  split_ifs
  · simp
  · rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sub_mul, Pi.neg_apply]
    congr 1
    exact_mod_cast congrArg (Int.cast (R := E)) (Int.toNat_sub_toNat_neg (m j)).symm

/-- An integer word is zero if its power sums at `1, …, N - 1` vanish and the sums of its positive
and of its negative entries are less than `N`. The positive integers below `N` must be nonzero in
the field. This is the common step of [Roth2006], Theorems 10.4 and 10.9. -/
theorem eq_zero_of_sum_mul_pow_eq_zero (hα : Function.Injective α) (h0 : ∀ j, α j ≠ 0) {N : ℕ}
    (hN : ∀ i : ℕ, 0 < i → i < N → (i : E) ≠ 0) (hp : ∑ j, (m j).toNat < N)
    (hn : ∑ j, (-m j).toNat < N)
    (hS : ∀ ℓ, 0 < ℓ → ℓ < N → ∑ j, (m j : E) * α j ^ ℓ = 0) : m = 0 := by
  have hone : IsNewtonPair (fun i => if i = 0 then (1 : E) else 0) (fun _ => 0) N := by
    intro i hi _
    simp [hi.ne']
  have hu : ∀ i < N, PowerSeries.coeff i (locatorRatio α m) = if i = 0 then 1 else 0 :=
    (isNewtonPair_locatorRatio α m N).eq_of_eq hone (by simp)
      (fun ℓ hℓ0 hℓ => by rw [ite_eq_right hℓ0.ne', hS ℓ hℓ0 hℓ])
      fun i hi0 hi => mul_right_injective₀ (hN i hi0 hi)
  have hEq : posLocator α m = posLocator α (-m) := by
    ext i
    rcases lt_or_ge i N with hi | hi
    · rw [← coeff_coe, ← locatorRatio_mul, PowerSeries.coeff_mul,
        sum_eq_single (0, i), hu 0 (by omega), ite_eq_left rfl, one_mul, coeff_coe]
      · rintro ⟨a, b⟩ hab hne
        rw [mem_antidiagonal] at hab
        have ha : a ≠ 0 := by rintro rfl; exact hne (by simpa using hab)
        rw [hu a (by omega), ite_eq_right ha, zero_mul]
      · simp
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · rw [natDegree_posLocator h0]; exact hn.trans_le hi
      · rw [natDegree_posLocator h0]; exact hp.trans_le hi
  funext i
  have h := rootMultiplicity_posLocator hα h0 m i
  rw [hEq, rootMultiplicity_posLocator hα h0] at h
  rw [Pi.neg_apply] at h
  simp only [Pi.zero_apply]
  omega

end Cslib.Code
