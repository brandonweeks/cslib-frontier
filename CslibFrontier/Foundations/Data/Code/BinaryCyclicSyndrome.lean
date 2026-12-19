/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.BitString.WordOps
public import CslibFrontier.Foundations.Data.Code.BinaryCyclic
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Foundations.Data.Code.SyndromeDecoding

/-!
# Syndrome decoding for systematic binary polynomial codes

For the systematic binary code of a nonzero generator (`Cslib.Code.BinaryCyclic.encode`, whose
words are multiples of the generator; cyclic when the generator divides `X ^ n - 1`),
the remainder `Cslib.Code.BinaryCyclic.syndrome` is a syndrome in the sense of
`Cslib.Code.isPerfectCode_iff_existsUnique_error`, and every remainder value is attained. So the
code is `t`-perfect exactly when each remainder labels a unique error of weight at most `t`
(`Cslib.Code.BinaryCyclic.isPerfectCode_iff_unique_syndrome`). Finding an error from its
syndrome is not part of this file.

## Main definitions

* `Cslib.Code.BinaryCyclic.codewords`: the systematic code as a finite set of words, with
  `Cslib.Code.BinaryCyclic.mem_codewords_iff` describing its members and
  `Cslib.Code.BinaryCyclic.syndrome_eq_iff_sub_mem_codewords` the coset criterion for the
  remainder.

## Main results

* `Cslib.Code.BinaryCyclic.isPerfectCode_iff_unique_syndrome`: perfectness as a complete,
  unambiguous table of errors indexed by the remainder.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977], Ch. 1, §§4–5 (syndrome decoding, perfect codes) and Ch. 7, §8
  (systematic encoding).
-/

public section

namespace Cslib.Code.BinaryCyclic

open BitString TietavainenGolay Finset

variable {p k t : ℕ} (hp : p ≠ 0)

/-- The systematic words with `k` information bits and `p.log2` check bits. -/
def codewords (hp : p ≠ 0) (k : ℕ) : Finset (BitString (k + p.log2)) :=
  univ.image fun i : Fin (2 ^ k) => equivBitVec.symm (encode hp (BitVec.ofFin i))

/-- The systematic code has one word per message. -/
theorem card_codewords (k : ℕ) : (codewords hp k).card = 2 ^ k := by
  rw [codewords, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j he
  exact congrArg BitVec.toFin (encode_injective hp (equivBitVec.symm.injective he))

/-- When the coefficient vector is mapped into a nontrivial semiring, testing its
systematic coordinates for nonzero recovers the original message. -/
theorem systematic_map {R : Type*} [Semiring R] [Nontrivial R] [DecidableEq R]
    (ι : ZMod 2 →+* R) (m : BitVec k) :
    let c := toZModSpace _ (equivBitVec.symm (encode hp m))
    equivBitVec (sliceBits (fun i => decide (ι (c i) ≠ 0)) p.log2 k) = m := by
  have bit (b : Bool) : decide (ι (bitEquiv.symm b) ≠ 0) = b := by
    cases b <;> simp
  let w := equivBitVec.symm (encode hp m)
  have h : (fun i => decide (ι (toZModSpace _ w i) ≠ 0)) = w := funext fun _ => bit _
  dsimp only
  rw [h, equivBitVec_sliceBits, Equiv.apply_symm_apply, systematic]

/-- A lower bound on nonzero weights controls all pairwise distances. -/
theorem le_hammingDist_of_weight {δ : ℕ}
    (hw : ∀ m : BitVec k, m ≠ 0#k → δ ≤ weight (equivBitVec.symm (encode hp m)))
    {a b : BitVec k} (h : a ≠ b) :
    δ ≤ hammingDist (equivBitVec.symm (encode hp a)) (equivBitVec.symm (encode hp b)) := by
  rw [hammingDist_equivBitVec_symm, ← encode_xor]
  exact hw _ (mt BitVec.xor_eq_zero_iff.mp h)

/-- The nonzero weights and the volume of one Hamming ball certify perfectness
without constructing the set of balls. -/
theorem isPerfectCode_of_weight
    (hw : ∀ m : BitVec k, m ≠ 0#k → 2 * t + 1 ≤ weight (equivBitVec.symm (encode hp m)))
    (hvol : ∑ j ∈ range (t + 1), (k + p.log2).choose j = 2 ^ p.log2) :
    IsPerfectCode t (codewords hp k) := by
  apply isPerfectCode_of_minDist_of_card
  · intro x hx y hy hne
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    exact le_hammingDist_of_weight hp hw (a := BitVec.ofFin a) (b := BitVec.ofFin b)
      (fun he => hne (by rw [he]))
  · simp only [card_codewords, Fintype.card_bool, Nat.reduceSub, one_pow, mul_one, hvol, pow_add]

/-- The members of `codewords` are exactly the systematic encodings. -/
theorem mem_codewords_iff {x : BitString (k + p.log2)} :
    x ∈ codewords hp k ↔ equivBitVec x ∈ Set.range (encode (k := k) hp) := by
  simp only [codewords, mem_image, mem_univ, true_and, Equiv.symm_apply_eq, Set.mem_range]
  exact ⟨fun ⟨i, h⟩ => ⟨BitVec.ofFin i, h⟩, fun ⟨m, h⟩ => ⟨m.toFin, h⟩⟩

/-- The remainder is a syndrome for `codewords` in the sense of
`Cslib.Code.isPerfectCode_iff_existsUnique_error`:
two words have the same remainder exactly when their difference is a codeword. -/
theorem syndrome_eq_iff_sub_mem_codewords (x y : BitString (k + p.log2)) :
    syndrome hp (equivBitVec x) = syndrome hp (equivBitVec y) ↔
      x - y ∈ codewords hp k := by
  rw [syndrome_eq_iff_xor_mem_range hp, mem_codewords_iff, BitString.sub_eq_add,
    ← equivBitVec_add]

/-- All remainder values are attainable. Thus perfectness is equivalent to a complete,
unambiguous table of errors indexed by the `p.log2`-bit remainder. -/
theorem isPerfectCode_iff_unique_syndrome :
    IsPerfectCode t (codewords hp k) ↔
      ∀ s, ∃! e : BitVec (k + p.log2), syndrome hp e = s ∧ weight (equivBitVec.symm e) ≤ t := by
  let σ := fun x : BitString (k + p.log2) => syndrome hp (equivBitVec x)
  have surj : Function.Surjective σ := fun s =>
    ⟨equivBitVec.symm (0#k ++ s), by simp only [σ, Equiv.apply_symm_apply, syndrome_low]⟩
  rw [isPerfectCode_iff_existsUnique_error (σ := σ) (syndrome_eq_iff_sub_mem_codewords hp),
    surj.range_eq]
  simp only [Set.mem_univ, forall_const]
  refine forall_congr' fun s => equivBitVec.existsUnique_congr ?_
  intro x
  simp only [σ, Equiv.symm_apply_apply, weight_eq_hammingNorm]

/-- Given an error with the received syndrome, removing it and reading the high bits
gives a message whose re-encoding differs from the received word by exactly that error. -/
theorem xor_encode_extract_of_syndrome_eq {w e : BitVec (k + p.log2)}
    (he : syndrome hp e = syndrome hp w) :
    w ^^^ encode hp ((w ^^^ e).extractLsb' p.log2 k) = e := by
  obtain ⟨m, hm⟩ := (syndrome_eq_iff_xor_mem_range hp w e).mp he.symm
  rw [← hm, systematic, hm, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Below half the guaranteed distance, the message and the number of changed bits
are uniquely determined. Perfectness is unnecessary for this implication. -/
theorem decoded_iff_of_weight
    (hw : ∀ m : BitVec k, m ≠ 0#k → 2 * t + 1 ≤ weight (equivBitVec.symm (encode hp m)))
    (m : BitVec k) {e : BitVec (k + p.log2)} (he : weight (equivBitVec.symm e) ≤ t)
    {a : BitVec k} {n : ℕ} :
    (weight (equivBitVec.symm (encode hp m ^^^ e ^^^ encode hp a)) = n ∧ n ≤ t) ↔
      a = m ∧ n = weight (equivBitVec.symm e) := by
  have self : encode hp m ^^^ e ^^^ encode hp m = e := by
    rw [BitVec.xor_comm _ e, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  constructor
  · rintro ⟨eq, hn⟩
    have ha : a = m := by
      by_contra hne
      have h := (le_hammingDist_of_weight hp hw (Ne.symm hne)).trans
        (hammingDist_triangle _ (equivBitVec.symm (encode hp m ^^^ e)) _)
      rw [hammingDist_equivBitVec_symm, hammingDist_equivBitVec_symm,
        ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, eq] at h
      omega
    exact ⟨ha, by rw [ha, self] at eq; exact eq.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by rw [self], he⟩

end Cslib.Code.BinaryCyclic
