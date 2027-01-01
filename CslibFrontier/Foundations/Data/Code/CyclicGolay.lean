/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.CyclicDefiningSet
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
import CslibFrontier.Foundations.Data.Code.CoveringRadiusBounds
import CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal
import Mathlib.Algebra.CharP.CharAndCard

/-!
# The Golay codes as cyclic codes

The BCH bound gives 5 and 4 for the minimum distances of the cyclic Golay codes of lengths 23 and
11. The true values are 7 and 5. The roots `α ^ s` of these codes contain one of `α ^ s` and `α ^
(-s)` for each nonzero `s`. So a codeword has the same correlation with each of its cyclic shifts,
and this fixes its weight modulo 4 or 3. That excludes the weights 5 and 6, and the weight 4.

## Main results

* `Cslib.Code.finrank_and_minDist_binaryGolay_cyclic`: the binary code has parameters `[23, 12, 7]`
  and is perfect.
* `Cslib.Code.finrank_and_minDist_ternaryGolay_cyclic`: the ternary code has parameters `[11, 6, 5]`
  and is perfect.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Examples 8.12 and 8.13, pp. 255–256.
-/

public section

namespace Cslib.Code

open BerlekampMasseyBCHForney Polynomial Finset Module

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ} {α : E}

/-- **Correlation of a word with its shifts.** If for each nonzero exponent `s` the word vanishes at
`α ^ s` or at `α ^ (-s)`, then its correlation with each of its cyclic shifts is the same: `n` times
it is the square of the sum of the entries. -/
private theorem natCast_mul_sum_mul_shift [NeZero n] (hα : orderOf α = n) (c : Fin n → F)
    (hc : ∀ s, 0 < s → s < n → ∑ i, algebraMap F E (c i) * (α ^ s) ^ i.val = 0 ∨
      ∑ i, algebraMap F E (c i) * (α ^ (n - s)) ^ i.val = 0) (d : Fin n) :
    (n : F) * ∑ i, c i * c (i + d) = (∑ i, c i) ^ 2 := by
  have hp := IsPrimitiveRoot.iff_orderOf.mpr hα
  have hα0 : α ≠ 0 := hp.ne_zero (NeZero.ne n)
  have horth (i j : Fin n) : ∑ s ∈ range n, (α ^ ((i.val + d.val : ℕ) - j.val : ℤ)) ^ s =
      if j = i + d then (n : E) else 0 := by
    have h : (n : ℤ) ∣ (i.val + d.val : ℕ) - j.val ↔ j = i + d := by
      rw [← Nat.modEq_iff_dvd, Nat.ModEq, Nat.mod_eq_of_lt j.isLt, Fin.ext_iff, Fin.val_add]
    rw [Cslib.ForMathlib.IsPrimitiveRoot.geom_sum_zpow hp, if_congr h rfl rfl]
  have hterm (s : ℕ) (hs : s ∈ range n) (i j : Fin n) :
      (α ^ s) ^ d.val * ((algebraMap F E (c i) * (α ^ s) ^ i.val) *
        (algebraMap F E (c j) * (α ^ (n - s)) ^ j.val)) =
      algebraMap F E (c i) * algebraMap F E (c j) *
        (α ^ ((i.val + d.val : ℕ) - j.val : ℤ)) ^ s := by
    have h : α ^ (n - s) = (α ^ s)⁻¹ := by
      rw [pow_sub₀ _ hα0 (mem_range.mp hs).le, hp.pow_eq_one, one_mul]
    rw [h, zpow_sub₀ hα0, zpow_natCast, zpow_natCast, div_pow,
      pow_right_comm α _ s, pow_right_comm α _ s, pow_add, inv_pow]
    ring
  -- Only the exponent zero contributes to the sum over all `s`.
  have key : ∑ s ∈ range n, (α ^ s) ^ d.val * ((∑ i, algebraMap F E (c i) * (α ^ s) ^ i.val) *
      ∑ j, algebraMap F E (c j) * (α ^ (n - s)) ^ j.val) = (∑ i, algebraMap F E (c i)) ^ 2 := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (NeZero.pos n))]
    · simp [hp.pow_eq_one, sq]
    · intro s hs h0
      rcases hc s (Nat.pos_of_ne_zero h0) (mem_range.mp hs) with h | h <;> simp [h]
  apply (algebraMap F E).injective
  simp only [map_mul, map_natCast, map_sum, map_pow]
  rw [← key]
  simp_rw [sum_mul_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [sum_congr rfl fun s hs => hterm s hs i _, ← mul_sum, horth, mul_ite, mul_zero]
  rw [sum_ite_eq' univ, ite_eq_left (mem_univ _)]
  ring

/-- The number of pairs of elements of `A` at distance `d`, summed over all distances. -/
private theorem sum_card_filter_add [NeZero n] (p : Fin n → Prop) [DecidablePred p] :
    ∑ d, #{i | p i ∧ p (i + d)} = #{i | p i} ^ 2 := by
  simp only [card_filter]
  rw [sum_comm, sq, sum_mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft i) fun j => (if p i then 1 else 0) * if p j then 1 else 0]
  refine sum_congr rfl fun d _ => ?_
  by_cases hi : p i
  · simp only [hi, true_and, ite_true, one_mul]
    rfl
  · simp [hi]

/-- Let `f` be an even function on the residues modulo an odd number. If all values have the parity
of `f 0`, then the sum is `n * f 0` modulo 4. -/
private theorem sum_modEq_four [NeZero n] (hn : Odd n) {f : Fin n → ℕ} (hneg : ∀ d, f (-d) = f d)
    (hf : ∀ d, f d ≡ f 0 [MOD 2]) : ∑ d, f d ≡ n * f 0 [MOD 4] := by
  have h0 : ∑ d, ((f d : ZMod 4) - f 0) = 0 := by
    refine sum_involution (fun d _ => -d) (fun d _ => ?_) (fun d _ h hd => h ?_)
      (fun d _ => mem_univ _) fun d _ => neg_neg d
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd.mp (hf d).symm)
      have h := congrArg (Int.cast : ℤ → ZMod 4) hk
      push_cast at h
      rw [hneg, h, ← two_mul, ← mul_assoc, show (2 * 2 : ZMod 4) = 0 from by decide, zero_mul]
    · have h2 := congrArg Fin.val hd
      have := d.isLt
      rw [Fin.val_neg'] at h2
      obtain ⟨k, hk⟩ := hn
      have : d = 0 := by
        rcases Nat.eq_zero_or_pos d.val with h3 | h3
        · exact Fin.ext (by simpa using h3)
        · rw [Nat.mod_eq_of_lt (by omega)] at h2
          omega
      rw [this, sub_self]
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  simpa [sub_eq_zero] using h0

/-- For a binary word of odd length `n` that vanishes at `α ^ s` or at `α ^ (-s)` for each nonzero
exponent `s`, the weight `w` satisfies `w ^ 2 ≡ n * w` modulo 4. The number of pairs of ones at
distance `d` has the parity of `w`, and the distances `d` and `-d` have the same number. -/
private theorem hammingNorm_sq_modEq [Fintype F] [DecidableEq F] (hF : Fintype.card F = 2)
    (hn : Odd n) (hα : orderOf α = n) (c : Fin n → F)
    (hc : ∀ s, 0 < s → s < n → ∑ i, algebraMap F E (c i) * (α ^ s) ^ i.val = 0 ∨
      ∑ i, algebraMap F E (c i) * (α ^ (n - s)) ^ i.val = 0) :
    hammingNorm c ^ 2 ≡ n * hammingNorm c [MOD 4] := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have : CharP F 2 := charP_of_card_eq_prime hF
  have h1 (x : F) : x = if x ≠ 0 then 1 else 0 := by
    split_ifs with h
    · simpa [hF] using FiniteField.pow_card_sub_one_eq_one x h
    · exact not_not.mp h
  have hcorr (d : Fin n) : ((#{i | c i ≠ 0 ∧ c (i + d) ≠ 0} : ℕ) : F) = (∑ i, c i) ^ 2 := by
    rw [← natCast_mul_sum_mul_shift hα c hc d, (CharP.cast_eq_iff_mod_eq F 2 (b := 1)).mpr
      (Nat.odd_iff.mp hn), Nat.cast_one, one_mul, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [h1 (c i), h1 (c (i + d))]
    by_cases hi : c i = 0 <;> by_cases hj : c (i + d) = 0 <;> simp [hi, hj]
  have h := sum_modEq_four hn (f := fun d => #{i | c i ≠ 0 ∧ c (i + d) ≠ 0}) (fun d => ?_)
    fun d => (CharP.cast_eq_iff_mod_eq F 2).mp ((hcorr d).trans (hcorr 0).symm)
  · rw [sum_card_filter_add fun i => c i ≠ 0] at h
    simpa [hammingNorm] using h
  · refine card_bij (fun i _ => i + -d) (fun i hi => ?_) (fun i _ j _ h => add_right_cancel h)
      fun i hi => ⟨i + d, ?_, by simp⟩
    · simpa [and_comm] using hi
    · simpa [and_comm] using hi

open TietavainenGolay in
/-- A linear code whose nonzero words have weight at least `2 * t + 1`, and whose size attains the
Hamming bound, is perfect and has minimum distance `2 * t + 1`. -/
private theorem minDist_eq_and_isPerfectCode [Fintype F] [DecidableEq F] {k t : ℕ}
    (C : Submodule F (Fin n → F)) (hk : finrank F C = k) (hk0 : 0 < k)
    (hw : ∀ c ∈ C, c ≠ 0 → 2 * t + 1 ≤ hammingNorm c)
    (hv : Fintype.card F ^ k * ∑ j ∈ range (t + 1), n.choose j * (Fintype.card F - 1) ^ j =
      Fintype.card F ^ n) :
    minDist (C : Set (Fin n → F)) = (2 * t + 1 : ℕ) ∧
      ∀ D : Finset (Fin n → F), (∀ x, x ∈ D ↔ x ∈ C) → IsPerfectCode t D := by
  classical
  have hp (D : Finset (Fin n → F)) (hD : ∀ x, x ∈ D ↔ x ∈ C) : IsPerfectCode t D ∧
      1 < #D := by
    have hc : #D = Fintype.card F ^ k := by
      rw [← hk, ← Module.card_eq_pow_finrank (K := F) (V := C)]
      exact (Fintype.card_of_subtype D hD).symm
    refine ⟨isPerfectCode_of_minDist_of_card (fun x hx y hy hxy => ?_) (by rw [hc, hv]), ?_⟩
    · have := hw (-x + y) (C.add_mem (C.neg_mem ((hD x).mp hx)) ((hD y).mp hy))
        fun h => hxy (neg_add_eq_zero.mp h)
      rw [← hammingDist_eq_hammingNorm] at this
      exact this
    · rw [hc]; exact Nat.one_lt_pow hk0.ne' Fintype.one_lt_card
  refine ⟨?_, fun D hD => (hp D hD).1⟩
  obtain ⟨h1, h2⟩ := hp {x | x ∈ C} (by simp)
  have hcov : hammingCoveringRadius (({x | x ∈ C} : Finset (Fin n → F)) : Set (Fin n → F)) ≤ t :=
    hammingCoveringRadius_le_iff.mpr fun y => by
      obtain ⟨x, ⟨hx, hyx⟩, -⟩ := h1 y
      exact ⟨x, hx, hyx⟩
  simpa using (minDist_eq_two_mul_add_one_iff_isPerfectCode h2 hcov).mpr h1

/-- For a ternary word of length `n` that vanishes at `α ^ s` or at `α ^ (-s)` for each nonzero
exponent `s`, the product of `n` and the weight is a square modulo 3. -/
private theorem hammingNorm_modEq_three [Fintype F] [DecidableEq F] (hF : Fintype.card F = 3)
    [NeZero n] (hα : orderOf α = n) (c : Fin n → F)
    (hc : ∀ s, 0 < s → s < n → ∑ i, algebraMap F E (c i) * (α ^ s) ^ i.val = 0 ∨
      ∑ i, algebraMap F E (c i) * (α ^ (n - s)) ^ i.val = 0) :
    n * hammingNorm c ≡ 0 [MOD 3] ∨ n * hammingNorm c ≡ 1 [MOD 3] := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : CharP F 3 := charP_of_card_eq_prime hF
  have h1 (x : F) (h : x ≠ 0) : x ^ 2 = 1 := by
    simpa [hF] using FiniteField.pow_card_sub_one_eq_one x h
  have h := natCast_mul_sum_mul_shift hα c hc 0
  have e : ∑ i, c i * c (i + 0) = ((hammingNorm c : ℕ) : F) := by
    rw [hammingNorm, card_filter]; push_cast
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : c i = 0
    · simp [hi]
    · simp [hi, ← sq, h1 _ hi]
  rw [e, ← Nat.cast_mul] at h
  by_cases h0 : ∑ i, c i = 0
  · left
    rw [h0, zero_pow two_ne_zero] at h
    exact (CharP.cast_eq_iff_mod_eq F 3).mp (by simpa using h)
  · right
    rw [h1 _ h0] at h
    exact (CharP.cast_eq_iff_mod_eq F 3).mp (by simpa using h)

section Golay
variable [Fintype F] [DecidableEq F] [DecidableEq E]

omit [DecidableEq F] in
/-- The words of a cyclic code vanish at each power of `α` with exponent in the closure. -/
private theorem sum_eq_zero_of_mem_closure [NeZero n] (hα : orderOf α = n) {S : Finset ℕ}
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n (rootGenerator F (S.image (α ^ ·)))) {s : ℕ}
    (hs : s ∈ cosetClosure (Fintype.card F) n S) :
    ∑ i, algebraMap F E (c i) * (α ^ s) ^ i.val = 0 := by
  have hsn : s < n := by
    obtain ⟨-, -, -, -, rfl⟩ := mem_cosetClosure.mp hs
    exact Nat.mod_lt _ (NeZero.pos n)
  have h := (aeval_rootGenerator_image_pow_eq_zero_iff F hα S hsn).mpr hs
  have := aeval_eq_zero_of_dvd_aeval_eq_zero ((mem_cyclicCodeOfGen_iff _ _).mp hc) h
  simpa [wordToPolyF, aeval_def, eval₂_finsetSum, eval₂_monomial] using this

private theorem seven_le_hammingNorm (hF : Fintype.card F = 2) (hα : orderOf α = 23)
    {c : Fin 23 → F}
    (hc : c ∈ cyclicCodeOfGen 23 (rootGenerator F (({1} : Finset ℕ).image (α ^ ·)))) (h0 : c ≠ 0) :
    7 ≤ hammingNorm c := by
  have h5 : 5 ≤ hammingNorm c := by
    have := (le_minDist_cyclicCodeOfGen_rootGenerator F hα {1} 1 (a := 1) (δ := 5) (by decide)
      (by rw [hF]; decide +kernel)).trans (minDist_le_hammingDist hc (Submodule.zero_mem _) h0)
    rw [hammingDist_zero_right] at this
    exact_mod_cast this
  have hm := hammingNorm_sq_modEq hF (by decide) hα c fun s h1 h2 =>
    (show s ∈ cosetClosure (Fintype.card F) 23 {1} ∨
        23 - s ∈ cosetClosure (Fintype.card F) 23 {1} from
      hF ▸ (by decide +kernel : ∀ s < 23, 0 < s →
        s ∈ cosetClosure 2 23 {1} ∨ 23 - s ∈ cosetClosure 2 23 {1}) s h2 h1).imp
      (sum_eq_zero_of_mem_closure hα hc) (sum_eq_zero_of_mem_closure hα hc)
  by_contra h
  have : hammingNorm c = 5 ∨ hammingNorm c = 6 := by omega
  rcases this with h | h <;> rw [h] at hm <;> exact absurd hm (by decide)

private theorem five_le_hammingNorm (hF : Fintype.card F = 3) (hα : orderOf α = 11) {c : Fin 11 → F}
    (hc : c ∈ cyclicCodeOfGen 11 (rootGenerator F (({1} : Finset ℕ).image (α ^ ·)))) (h0 : c ≠ 0) :
    5 ≤ hammingNorm c := by
  have h4 : 4 ≤ hammingNorm c := by
    have := (le_minDist_cyclicCodeOfGen_rootGenerator F hα {1} 3 (a := 1) (δ := 4) (by decide)
      (by rw [hF]; decide +kernel)).trans (minDist_le_hammingDist hc (Submodule.zero_mem _) h0)
    rw [hammingDist_zero_right] at this
    exact_mod_cast this
  have hm := hammingNorm_modEq_three hF hα c fun s h1 h2 =>
    (show s ∈ cosetClosure (Fintype.card F) 11 {1} ∨
        11 - s ∈ cosetClosure (Fintype.card F) 11 {1} from
      hF ▸ (by decide +kernel : ∀ s < 11, 0 < s →
        s ∈ cosetClosure 3 11 {1} ∨ 11 - s ∈ cosetClosure 3 11 {1}) s h2 h1).imp
      (sum_eq_zero_of_mem_closure hα hc) (sum_eq_zero_of_mem_closure hα hc)
  by_contra h
  have : hammingNorm c = 4 := by omega
  rw [this] at hm
  exact absurd hm (by decide)

/-- **The binary Golay code is cyclic** ([Roth2006], Example 8.12, pp. 255–256): for `α` of order
23, the binary cyclic code of length 23 with the root `α` has dimension 12 and minimum distance 7,
and it is perfect. -/
theorem finrank_and_minDist_binaryGolay_cyclic (hF : Fintype.card F = 2) (hα : orderOf α = 23) :
    let C := cyclicCodeOfGen 23 (rootGenerator F (({1} : Finset ℕ).image (α ^ ·)))
    finrank F C = 12 ∧ minDist (C : Set (Fin 23 → F)) = 7 ∧
      ∀ D : Finset (Fin 23 → F), (∀ x, x ∈ D ↔ x ∈ C) → TietavainenGolay.IsPerfectCode 3 D := by
  intro C
  have hk : finrank F C = 12 := by
    rw [finrank_cyclicCodeOfGen_rootGenerator F hα, hF]
    decide +kernel
  exact ⟨hk, minDist_eq_and_isPerfectCode (t := 3) C hk (by decide)
    (fun _ => seven_le_hammingNorm hF hα) (by rw [hF]; decide +kernel)⟩

/-- **The ternary Golay code is cyclic** ([Roth2006], Example 8.13, p. 256): for `α` of order 11,
the ternary cyclic code of length 11 with the root `α` has dimension 6 and minimum distance 5, and
it is perfect. -/
theorem finrank_and_minDist_ternaryGolay_cyclic (hF : Fintype.card F = 3) (hα : orderOf α = 11) :
    let C := cyclicCodeOfGen 11 (rootGenerator F (({1} : Finset ℕ).image (α ^ ·)))
    finrank F C = 6 ∧ minDist (C : Set (Fin 11 → F)) = 5 ∧
      ∀ D : Finset (Fin 11 → F), (∀ x, x ∈ D ↔ x ∈ C) → TietavainenGolay.IsPerfectCode 2 D := by
  intro C
  have hk : finrank F C = 6 := by
    rw [finrank_cyclicCodeOfGen_rootGenerator F hα, hF]
    decide +kernel
  exact ⟨hk, minDist_eq_and_isPerfectCode (t := 2) C hk (by decide)
    (fun _ => five_le_hammingNorm hF hα) (by rw [hF]; decide +kernel)⟩

end Golay

end Cslib.Code
