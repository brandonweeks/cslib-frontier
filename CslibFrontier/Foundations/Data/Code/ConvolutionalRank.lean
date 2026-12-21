/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Radical.Basic

/-!
# Rank of polynomial response matrices away from zero

A matrix over `F[X]` has full row rank at every nonzero point over every finite extension
of `F` exactly when the common divisors of its full-size minors divide a single power of `X`.
A column choice is any function from row indices to column indices. Repeated columns give
zero determinant and changing their order affects only the sign. If the matrix has too few
columns, all minors vanish and zero itself is a common divisor.

## Main results

* `Cslib.Code.exists_vecMul_eq_zero_of_minors` gives a nonzero left null vector when all
  full-size minors vanish.
* `Cslib.Code.exists_pow_of_dvd_minors` reduces the common-divisor condition to excluding
  irreducible factors other than associates of `X`.
* `Cslib.Code.fullRank_eval_iff_exists_pow_of_dvd_minors` connects this condition to rank.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, §14.8, pp. 498–500 and
  Problem 14.34, p. 518][Roth2006]
-/

public section

namespace Cslib.Code

open Matrix Polynomial

universe u

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Finite ι] {F : Type u} [Field F]

private theorem fullRank_iff_exists_minor (G : Matrix κ ι F) :
    G.rank = Fintype.card κ ↔ ∃ f : κ → ι, (G.submatrix id f).det ≠ 0 := by
  let := Fintype.ofFinite ι
  constructor
  · intro hG
    obtain ⟨r, c, hr, _, hdet⟩ := G.exists_submatrix_det_ne_zero
    let e := Equiv.ofBijective r ⟨hr, hr.surjective_of_finite
      (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hG]))⟩
    refine ⟨c ∘ e.symm, ?_⟩
    rw [← det_submatrix_equiv_self e.symm, submatrix_submatrix] at hdet
    rwa [show r ∘ e.symm = id from e.self_comp_symm] at hdet
  · rintro ⟨f, hf⟩
    exact le_antisymm G.rank_le_card_height
      ((rank_of_det_ne_zero hf).symm.trans_le (G.rank_submatrix_le id f))

/-- If every square minor using all the rows is singular, there is a nontrivial linear
relation among the rows. -/
theorem exists_vecMul_eq_zero_of_minors (G : Matrix κ ι F)
    (h : ∀ f : κ → ι, (G.submatrix id f).det = 0) :
    ∃ u : κ → F, u ≠ 0 ∧ u ᵥ* G = 0 := by
  by_contra! hn
  have hinj : Function.Injective G.vecMulLinear := by
    apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr fun u hu => by_contra fun hne => hn u hne hu
  obtain ⟨f, hf⟩ := (fullRank_iff_exists_minor G).mp (vecMul_injective_iff.mp hinj).rank_matrix
  exact hf (h f)

open UniqueFactorizationMonoid in
/-- If every common irreducible factor divides `X`, all common divisors divide a single
power of `X`. This expresses the gcd condition independently of normalization. -/
theorem exists_pow_of_dvd_minors (G : Matrix κ ι F[X])
    (h : ∀ a : F[X], Irreducible a → ¬ a ∣ X → ¬ ∀ f : κ → ι, a ∣ (G.submatrix id f).det) :
    ∃ t : ℕ, ∀ p : F[X], (∀ f : κ → ι, p ∣ (G.submatrix id f).det) → p ∣ X ^ t := by
  let := Fintype.ofFinite ι
  let := Classical.arbitrary (NormalizedGCDMonoid F[X])
  let minor := fun f : κ → ι => (G.submatrix id f).det
  let d := Finset.univ.gcd minor
  have hd (f : κ → ι) : d ∣ minor f := Finset.gcd_dvd (f := minor) (Finset.mem_univ f)
  have hd0 : d ≠ 0 := by
    intro hz
    apply h _ (irreducible_X_sub_C 1) (by rw [dvd_iff_isRoot]; simp [IsRoot])
    intro f
    exact (show X - C (1 : F) ∣ d by simp [hz]).trans (hd f)
  have pow : ∃ t : ℕ, d ∣ X ^ t := by
    rw [exists_dvd_pow_iff_radical_dvd hd0, radical_dvd_iff_primeFactors_subset X_ne_zero]
    intro a ha
    obtain ⟨hi, hn, had⟩ := (mem_normalizedFactors_iff' hd0).mp (mem_primeFactors.mp ha)
    rw [mem_primeFactors, mem_normalizedFactors_iff' X_ne_zero]
    exact ⟨hi, hn, by_contra fun hax => h a hi hax fun f => had.trans (hd f)⟩
  obtain ⟨t, ht⟩ := pow
  exact ⟨t, fun _ hp => (Finset.dvd_gcd fun f _ => hp f).trans ht⟩

/-- The polynomial-matrix step of [Roth2006], Theorem 14.7(iii), p. 500, following the hint
to Problem 14.34. This identifies the rank condition with the divisibility condition of
Proposition 14.5 over any field. It does not by itself assert any property of a machine.
The extension has finite degree over `F` and can be represented in the universe of `F`. -/
theorem fullRank_eval_iff_exists_pow_of_dvd_minors (G : Matrix κ ι F[X]) :
    (∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K] (x : K), x ≠ 0 →
      (G.map (aeval x)).rank = Fintype.card κ) ↔
      ∃ t : ℕ, ∀ p : F[X], (∀ f : κ → ι, p ∣ (G.submatrix id f).det) → p ∣ X ^ t := by
  constructor
  · intro h
    apply exists_pow_of_dvd_minors G
    intro a ha hax hd
    let : Fact (Irreducible a) := ⟨ha⟩
    let : FiniteDimensional F (AdjoinRoot a) := (AdjoinRoot.powerBasis ha.ne_zero).finite
    have hx : AdjoinRoot.root a ≠ 0 := by
      rwa [← AdjoinRoot.mk_X, Ne, AdjoinRoot.mk_eq_zero]
    obtain ⟨f, hf⟩ := (fullRank_iff_exists_minor _).mp (h _ _ hx)
    apply hf
    change ((aeval (AdjoinRoot.root a)).mapMatrix (G.submatrix id f)).det = 0
    rw [← AlgHom.map_det, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hd f
  · rintro ⟨t, ht⟩ K _ _ _ x hx
    rw [fullRank_iff_exists_minor]
    by_contra! h
    have hd : minpoly F x ∣ X ^ t := by
      apply ht
      intro f
      apply minpoly.dvd
      rw [AlgHom.map_det]
      exact h f
    have he := map_dvd (aeval x) hd
    rw [minpoly.aeval, map_pow, aeval_X, zero_dvd_iff] at he
    exact pow_ne_zero t hx he

end Cslib.Code
