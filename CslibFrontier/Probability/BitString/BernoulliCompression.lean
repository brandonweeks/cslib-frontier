/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BitString.BinarySymmetricChannel
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Algorithms.Lean.Huffman.Entropy
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.Entropy.Pi

/-!
# Lossless compression of Bernoulli blocks

Exercise 6.10 of [GuruswamiRudraSudan2025]. Huffman coding gives a finite bound within one
bit of block entropy. At bias zero a separate code preserves even the zero-probability words.
-/

public section

namespace Cslib.BitString

open Algorithms.Lean.Huffman Filter
open scoped unitInterval

/-- Every block round-trips and the expected length is less than block entropy plus one. -/
theorem exists_lossless_bernoulli_lt (p : I) (hp : (p : ℝ) < 1) (n : ℕ) :
    ∃ (E : BitString n → List Bool) (D : List Bool → BitString n),
      Function.LeftInverse D E ∧
      bernoulliAverage p (fun x => ((E x).length : ℝ)) <
        n * (Real.binEntropy p / Real.log 2) + 1 := by
  classical
  rcases p.property.1.eq_or_lt with hz | hpos
  · let E := fun x : BitString n => if x = (fun _ => false) then [] else true :: List.ofFn x
    have hi : Function.Injective E := by
      intro x y h
      unfold E at h
      split_ifs at h <;> simp_all
    refine ⟨E, Function.invFun E, Function.leftInverse_invFun hi, ?_⟩
    rw [← hz, bernoulliAverage_zero]
    simp [E]
  have hs : ∀ x, x ∈ (bscNoise (ι := Fin n) p).support := by
    intro x
    apply (PMF.mem_support_iff _ _).mpr
    intro hx
    have h := bernoulliWeight_pos hpos hp x
    rw [← bscNoise_apply_toReal, hx, ENNReal.toReal_zero] at h
    exact lt_irrefl _ h
  obtain ⟨T, E, _, he, _, hw, _, hlt⟩ := huffman_expected_length_bounds _ hs
  have hi : Function.Injective E := by
    intro x y h
    have hx := CodeTree.decodeOne_append_of_mem_codewords
      (CodeTree.mem_codewords_of_encodeSym (he x)) []
    rw [h, CodeTree.decodeOne_append_of_mem_codewords
      (CodeTree.mem_codewords_of_encodeSym (he y))] at hx
    exact (Prod.mk.inj (Option.some.inj hx)).1.symm
  refine ⟨E, Function.invFun E, Function.leftInverse_invFun hi, ?_⟩
  rw [hw, bscNoise_eq_pi, Probability.PMF.entropy_pi] at hlt
  simpa only [← bscNoise_eq_pi, bscNoise_apply_toReal, Probability.PMF.entropy_coin,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, bernoulliAverage] using hlt

/-- Exercise 6.10 with any strictly positive rate slack. -/
theorem eventually_exists_lossless_bernoulli (p : I) (hp : (p : ℝ) < 1) {R : ℝ}
    (hR : Real.binEntropy p / Real.log 2 < R) :
    ∀ᶠ n : ℕ in atTop, ∃ (E : BitString n → List Bool) (D : List Bool → BitString n),
      Function.LeftInverse D E ∧
      bernoulliAverage p (fun x => ((E x).length : ℝ)) ≤ R * n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1 / (R - Real.binEntropy p / Real.log 2)))] with n hn
  obtain ⟨E, D, h, hlen⟩ := exists_lossless_bernoulli_lt p hp n
  exact ⟨E, D, h, hlen.le.trans (by linarith [(div_le_iff₀ (sub_pos.mpr hR)).mp hn])⟩

end Cslib.BitString
