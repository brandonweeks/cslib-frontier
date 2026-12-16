/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic

/-!
# Correcting errors by syndrome

A syndrome labels the cosets of a code. Only the criterion for equality of two labels matters,
so the labels may be packed bit vectors. An additive homomorphism satisfies this criterion for
its kernel.

A minimum distance greater than twice the radius ensures uniqueness of a correctable error
with a given syndrome. Perfectness is equivalent to existence and uniqueness for every
attained syndrome, even when the label type has unused values.
-/

public section

namespace Cslib.Code

open TietavainenGolay

variable {ι A S : Type*} [AddCommGroup A] [DecidableEq A] {t n : ℕ}

private theorem norm_sub [Fintype ι] (x y : ι → A) :
    hammingNorm (x - y) = hammingDist x y := by
  rw [hammingDist_comm, hammingDist_eq_hammingNorm, sub_eq_add_neg, add_comm]

/-- Coset labels distinguish all errors within a unique decoding radius. -/
theorem injOn_syndrome_of_two_mul_lt_minDist [Fintype ι] {C : Set (ι → A)} {σ : (ι → A) → S}
    (hσ : ∀ x y, σ x = σ y ↔ x - y ∈ C) (hd : ((2 * t : ℕ) : ℕ∞) < minDist C) :
    Set.InjOn σ {e | hammingNorm e ≤ t} := by
  intro e he f hf h
  have hz : (0 : ι → A) ∈ C := by simpa only [sub_self] using (hσ e e).mp rfl
  by_contra hne
  have bound := natCast_lt_minDist_iff.mp hd _ ((hσ e f).mp h) _ hz (sub_ne_zero.mpr hne)
  rw [hammingDist_zero_right, norm_sub] at bound
  have tri := hammingDist_triangle e 0 f
  rw [hammingDist_zero_right, hammingDist_comm 0, hammingDist_zero_right] at tri
  exact bound.not_ge (tri.trans ((Nat.add_le_add he hf).trans (two_mul t).symm.le))

/-- For an additive syndrome map, the distance of its kernel controls error collisions. -/
theorem injOn_of_two_mul_lt_minDist_ker [Fintype ι] [AddCommGroup S]
    (σ : (ι → A) →+ S) (hd : ((2 * t : ℕ) : ℕ∞) < minDist (σ.ker : Set (ι → A))) :
    Set.InjOn σ {e | hammingNorm e ≤ t} :=
  injOn_syndrome_of_two_mul_lt_minDist
    (fun x y => by rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]) hd

/-- A received word determines exactly one nearby codeword iff its syndrome determines
exactly one error of weight at most `t`. Subtracting the error gives the codeword. -/
theorem existsUnique_codeword_iff_existsUnique_error [Fintype ι] {C : Set (ι → A)}
    {σ : (ι → A) → S} (hσ : ∀ x y, σ x = σ y ↔ x - y ∈ C) (w : ι → A) :
    (∃! c, c ∈ C ∧ hammingDist w c ≤ t) ↔
      ∃! e, σ e = σ w ∧ hammingNorm e ≤ t := by
  apply (Equiv.subLeft w).existsUnique_congr
  intro c
  change _ ↔ σ (w - c) = σ w ∧ hammingNorm (w - c) ≤ t
  rw [eq_comm (a := σ _), hσ, sub_sub_cancel, norm_sub]

/-- A perfect code has exactly one correctable error per attainable syndrome, and conversely. -/
theorem isPerfectCode_iff_existsUnique_error {C : Finset (Fin n → A)}
    {σ : (Fin n → A) → S} (hσ : ∀ x y, σ x = σ y ↔ x - y ∈ C) :
    IsPerfectCode t C ↔ ∀ s ∈ Set.range σ, ∃! e, σ e = s ∧ hammingNorm e ≤ t := by
  have h (w : Fin n → A) := existsUnique_codeword_iff_existsUnique_error
    (C := (C : Set (Fin n → A))) (t := t) hσ w
  constructor
  · rintro hp _ ⟨w, rfl⟩
    exact (h w).mp (hp w)
  · exact fun he w => (h w).mpr (he _ (Set.mem_range_self w))

end Cslib.Code
