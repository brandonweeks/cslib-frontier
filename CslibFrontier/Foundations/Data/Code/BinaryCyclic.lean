/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
public import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
import Mathlib.Algebra.Field.ZMod

/-!
# Systematic binary cyclic codes on bit vectors

Bit zero is the constant coefficient. A nonzero binary polynomial encoded by `p` has degree
`p.log2`. The low bits of a systematic codeword hold the remainder of the shifted message
modulo this polynomial. This convention does not reverse the bits.

The remainder map is additive for XOR. Its kernel is precisely the words divisible by the
generator, and every word decomposes into a codeword and its zero-extended remainder.
The fixed-width shift-and-XOR algorithm `shiftXorRem` computes this remainder even when
the register is wider than the input word.
-/

@[expose] public section

namespace Cslib.Code.BinaryCyclic

open Polynomial BitString BerlekampMasseyBCHForney

variable {n k p : ℕ}

/-- Reading low bits first gives the same polynomial as the natural number representation. -/
theorem wordToPolyF_bits (v : BitVec n) :
    wordToPolyF (toZModSpace _ (equivBitVec.symm v)) = polyOfCode v.toNat := by
  ext i
  rw [wordToPolyF_coeff, coeff_polyOfCode]
  split
  · rfl
  · next h =>
    change 0 = bitEquiv.symm (v.getLsbD i)
    rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h), bitEquiv_symm_false]

/-- Appending low zero bits shifts the message polynomial by the parity width. -/
theorem polyOfCode_append_zero (m : BitVec k) (r : ℕ) :
    polyOfCode (m ++ 0#r).toNat = X ^ r * polyOfCode m.toNat := by
  rw [BitVec.toNat_append, BitVec.toNat_zero, Nat.or_zero, polyOfCode_shiftLeft]

variable (hp : p ≠ 0)

/-- Binary polynomial remainder in exactly as many bits as the degree of the modulus. -/
def syndrome (hp : p ≠ 0) (v : BitVec n) : BitVec p.log2 :=
  BitVec.ofFin ⟨modCode v.toNat p, modCode_lt hp _⟩

/-- Append the remainder to the high message bits. -/
def encode (hp : p ≠ 0) (m : BitVec k) : BitVec (k + p.log2) :=
  m ++ syndrome hp (m ++ 0#p.log2)

/-- Reading the high bits recovers the message. -/
theorem systematic (m : BitVec k) : (encode hp m).extractLsb' p.log2 k = m :=
  BitVec.extractLsb'_append_eq_left

/-- The systematic bits distinguish messages for every nonzero generator. -/
theorem encode_injective : Function.Injective (encode (k := k) hp) :=
  Function.LeftInverse.injective (g := BitVec.extractLsb' p.log2 k) (systematic hp)

/-- The syndrome is additive for bitwise XOR. -/
theorem syndrome_xor (a b : BitVec n) :
    syndrome hp (a ^^^ b) = syndrome hp a ^^^ syndrome hp b := by
  apply BitVec.eq_of_toNat_eq
  apply polyOfCode_injective
  simp only [syndrome, BitVec.toNat_xor, BitVec.toNat_ofFin, polyOfCode_xor,
    polyOfCode_modCode hp, add_modByMonic]

/-- The systematic encoding is additive for bitwise XOR. -/
theorem encode_xor (a b : BitVec k) : encode hp (a ^^^ b) = encode hp a ^^^ encode hp b := by
  have shifted : (a ^^^ b) ++ 0#p.log2 = (a ++ 0#p.log2) ^^^ (b ++ 0#p.log2) := by
    rw [BitVec.xor_append, BitVec.xor_self]
  unfold encode
  rw [shifted, syndrome_xor, BitVec.xor_append]

/-- A word supported below the generator degree is its own remainder. -/
theorem syndrome_low (k : ℕ) (r : BitVec p.log2) : syndrome hp (0#k ++ r) = r := by
  apply BitVec.eq_of_toNat_eq
  apply polyOfCode_injective
  change polyOfCode (modCode (0#k ++ r).toNat p) = _
  rw [BitVec.toNat_append, BitVec.toNat_zero, Nat.zero_shiftLeft,
    Nat.zero_or, polyOfCode_modCode hp, modByMonic_eq_self_iff
      (monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree hp).1)]
  rw [degree_eq_natDegree (polyOfCode_ne_zero_and_natDegree hp).1, natDegree_polyOfCode hp,
    ← Nat.log2_eq_log_two]
  exact degree_polyOfCode_lt r.isLt

/-- A received word's syndrome is the discrepancy between its expected and actual parity. -/
theorem syndrome_append (m : BitVec k) (r : BitVec p.log2) :
    syndrome hp (m ++ r) = syndrome hp (m ++ 0#p.log2) ^^^ r := by
  have split : m ++ r = (m ++ 0#p.log2) ^^^ (0#k ++ r) := by
    rw [BitVec.xor_append, BitVec.xor_zero, BitVec.zero_xor]
  rw [split, syndrome_xor, syndrome_low]

/-- Encoded words have zero syndrome. -/
theorem syndrome_encode (m : BitVec k) : syndrome hp (encode hp m) = 0#p.log2 := by
  rw [encode, syndrome_append, BitVec.xor_self]

/-- A word has zero syndrome exactly when its coefficient vector belongs to the code. -/
theorem syndrome_eq_zero_iff (v : BitVec n) :
    syndrome hp v = 0 ↔ toZModSpace _ (equivBitVec.symm v) ∈ cyclicCodeOfGen n (polyOfCode p) := by
  rw [mem_cyclicCodeOfGen_iff, wordToPolyF_bits, ← modByMonic_eq_zero_iff_dvd
    (monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree hp).1), ← polyOfCode_modCode hp,
    ← polyOfCode_zero, polyOfCode_injective.eq_iff]
  exact ⟨fun h => congrArg BitVec.toNat h, fun h => BitVec.eq_of_toNat_eq h⟩

/-- The coefficient vector of every systematic encoding is divisible by the generator. -/
theorem encode_mem (m : BitVec k) :
    toZModSpace _ (equivBitVec.symm (encode hp m)) ∈
      cyclicCodeOfGen (k + p.log2) (polyOfCode p) :=
  (syndrome_eq_zero_iff hp _).mp (syndrome_encode hp m)

/-- Re-encoding the high bits and adding the padded syndrome reconstructs any word. -/
theorem syndrome_decomposition (v : BitVec (k + p.log2)) :
    (0#k ++ syndrome hp v) ^^^ encode hp (v.extractLsb' p.log2 k) = v := by
  suffices ∀ (m : BitVec k) (r : BitVec p.log2),
      (0#k ++ syndrome hp (m ++ r)) ^^^ encode hp m = m ++ r by
    simpa only [BitVec.extractLsb'_append_extractLsb'] using
      this (v.extractLsb' p.log2 k) (v.extractLsb' 0 p.log2)
  intro m r
  rw [syndrome_append, encode, BitVec.xor_append, BitVec.zero_xor,
    BitVec.xor_comm _ r, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Two words have equal syndromes exactly when their XOR is a systematic codeword. -/
theorem syndrome_eq_iff_xor_mem_range (x y : BitVec (k + p.log2)) :
    syndrome hp x = syndrome hp y ↔ x ^^^ y ∈ Set.range (encode (k := k) hp) := by
  rw [← BitVec.xor_eq_zero_iff, ← syndrome_xor]
  constructor
  · intro h
    have he := syndrome_decomposition (k := k) hp (x ^^^ y)
    rw [h, BitVec.zero_append_zero, BitVec.zero_xor] at he
    exact ⟨_, he⟩
  · rintro ⟨m, hm⟩
    rw [← hm, syndrome_encode]

/-! ## Fixed-width polynomial long division -/

/-- Process `k` potential quotient bits, highest first. At position `i` the leading
coefficient of `p` is aligned with bit `p.log2 + i` of the current dividend.
The scan uses a fixed number of positions, including zero bits. -/
def shiftXorRem (p : ℕ) : ℕ → BitVec n → BitVec n
  | 0, v => v
  | i + 1, v =>
    shiftXorRem p i (if v &&& BitVec.twoPow n (p.log2 + i) != 0 then
      v ^^^ (BitVec.ofNat n p <<< i) else v)

private theorem shiftXorRem_aux (v : BitVec n) (hw : p.log2 + k ≤ n)
    (hv : v.toNat < 2 ^ (p.log2 + k)) :
    shiftXorRem p k v = (syndrome hp v).setWidth n := by
  induction k generalizing v with
  | zero =>
    apply BitVec.eq_of_toNat_eq
    rw [shiftXorRem, BitVec.toNat_setWidth_of_le hw]
    change v.toNat = modCode v.toNat p
    rw [modCode, modCodeAux, ite_eq_left (show v.toNat < 2 ^ p.log2 from hv)]
  | succ i ih =>
    have hw' : p.log2 + i < n := hw
    have small : p <<< i < 2 ^ (p.log2 + (i + 1)) := by
      rw [Nat.shiftLeft_eq, show p.log2 + (i + 1) = p.log2 + 1 + i by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
    have mask : (BitVec.ofNat n p <<< i).toNat = p <<< i := by
      have h : p < 2 ^ n := Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right two_pos (by omega))
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
        Nat.mod_eq_of_lt (small.trans_le (Nat.pow_le_pow_right two_pos hw))]
    have nz : BitVec.twoPow n (p.log2 + i) ≠ 0#n := by
      intro h
      exact (Nat.two_pow_pos _).ne' ((BitVec.toNat_twoPow_of_lt hw').symm.trans
        (congrArg BitVec.toNat h))
    have lower (a : ℕ) (ha : a < 2 ^ (p.log2 + (i + 1)))
        (ht : a.testBit (p.log2 + i) = false) : a < 2 ^ (p.log2 + i) := by
      apply Nat.lt_pow_two_of_testBit
      intro j hj
      rcases hj.eq_or_lt with rfl | hlt
      · exact ht
      exact Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right two_pos hlt))
    rw [shiftXorRem, BitVec.and_twoPow]
    by_cases hit : v.toNat.testBit (p.log2 + i) = false
    · simpa [← BitVec.testBit_toNat, hit] using ih v hw'.le (lower _ hv hit)
    · replace hit := Bool.eq_true_of_not_eq_false hit
      simp only [← BitVec.testBit_toNat, hit, ↓reduceIte, bne_iff_ne, ne_eq,
        BitVec.ofNat_eq_ofNat, nz, not_false_eq_true]
      have zero : syndrome hp (BitVec.ofNat n p <<< i) = 0#p.log2 := by
        apply (syndrome_eq_zero_iff hp _).mpr
        rw [mem_cyclicCodeOfGen_iff, wordToPolyF_bits, mask,
          polyOfCode_shiftLeft]
        exact dvd_mul_left _ _
      rw [ih _ hw'.le, syndrome_xor, zero, BitVec.xor_zero]
      rw [BitVec.toNat_xor, mask]
      apply lower _ (Nat.xor_lt_two_pow hv small)
      rw [Nat.testBit_xor, hit, Nat.testBit_shiftLeft, Nat.add_sub_cancel,
        Nat.testBit_log2 hp]
      simp

/-- Long division in a register wide enough for the dividend computes the syndrome,
zero-extended back to the register width. -/
theorem shiftXorRem_eq_syndrome (v : BitVec (k + p.log2)) (hw : k + p.log2 ≤ n) :
    shiftXorRem p k (v.setWidth n) = (syndrome hp v).setWidth n := by
  have h := BitVec.toNat_setWidth_of_le (b := v) hw
  rw [shiftXorRem_aux hp _ (by omega) (by rw [h, Nat.add_comm p.log2 k]; exact v.isLt)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  exact congrArg (fun a => modCode a p) h

-- Dividing X⁴ + X² + X + 1 by X³ + X + 1 cancels the leading term and skips bit 3.
private example : shiftXorRem 0b1011 2 0b10111#5 = 1#5 := by decide

end Cslib.Code.BinaryCyclic
