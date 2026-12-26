/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Tables
public import Mathlib.Analysis.Real.Pi.Bounds
public import Batteries.Data.Nat.Lemmas

import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Pitch and voicing codes of the IMBE vocoder

A frame of the Project 25 IMBE vocoder has an eight bit code for the fundamental frequency and one
bit for the voicing decision of each frequency band. The number of harmonics determines how the
decoder reads the other bits of the frame. This file proves that the decoder finds the number that
the encoder computes from the frequency before it is quantized, as long as the six most significant
bits of the pitch code are right. The standard says this without a proof. The frequencies are exact
real numbers.

## Main definitions

* `Cslib.IMBE.encodePitch`, `Cslib.IMBE.decodePitch`: the pitch code, equations (45) and (46).
* `Cslib.IMBE.harmonicCount`: the number of harmonics, equations (31) and (47).
* `Cslib.IMBE.encodeVoicing`, `Cslib.IMBE.decodeVoicing`: the code of the voicing decisions,
  equations (49) to (51).

## Main results

* `Cslib.IMBE.harmonicCount_decodePitch_of_div_eq`: the decoder finds the number of harmonics.
* `Cslib.IMBE.abs_period_sub_le`: the decoded period is within a quarter of a sample.
* `Cslib.IMBE.encodePitch_decodePitch`: encoding a decoded frequency gives the same code.
* `Cslib.IMBE.encodePitch_le`: the frequencies of the standard have the codes 0 to 207.
* `Cslib.IMBE.decodeVoicing_encodeVoicing`: each harmonic gets the decision of its band.

## References

* [TIA, *Project 25 Vocoder Description*, ANSI/TIA-102.BABA][TIA102BABA], Section 5.2 (p. 18)
  and Sections 6.1 and 6.2 (pp. 23-26).
-/

@[expose] public section

namespace Cslib.IMBE

open Real

/-- The code of a fundamental frequency, equation (45). -/
noncomputable def encodePitch (ω : ℝ) : ℕ := ⌊4 * π / ω - 39⌋₊

/-- The fundamental frequency of a code, equation (46). -/
noncomputable def decodePitch (b : ℕ) : ℝ := 4 * π / (b + 39.5)

/-- The number of harmonics at a fundamental frequency: equation (31) in the encoder and equation
(47) in the decoder. -/
noncomputable def harmonicCount (ω : ℝ) : ℕ := ⌊(0.9254 : ℝ) * ⌊π / ω + 0.25⌋₊⌋₊

/-- The outer floor of equation (47) in integers. -/
private theorem floor_mul_natCast (n : ℕ) : ⌊(0.9254 : ℝ) * n⌋₊ = 9254 * n / 10000 := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  congr 1
  push_cast
  ring

/-- The number of harmonics of a code depends only on the code without its last two bits. -/
theorem harmonicCount_decodePitch (b : ℕ) :
    harmonicCount (decodePitch b) = 9254 * (b / 4 + 10) / 10000 := by
  have h : π / decodePitch b + 0.25 = ((b + 40 : ℕ) + 0.5 : ℝ) / (4 : ℕ) := by
    have : (b + 39.5 : ℝ) ≠ 0 := by positivity
    rw [decodePitch]
    field_simp
    push_cast
    ring
  have h' : ⌊((b + 40 : ℕ) + 0.5 : ℝ)⌋₊ = b + 40 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> norm_num
  rw [harmonicCount, h, Nat.floor_div_natCast, h', floor_mul_natCast]
  congr 2
  omega

/-- **The decoder finds the number of harmonics of the encoder**, which is computed from the
frequency before it is quantized, from any code with the right six most significant bits. The
frequency must have a period of at least 19.5 samples. -/
theorem harmonicCount_decodePitch_of_div_eq {ω : ℝ} (hω : 0 < ω) (h : ω ≤ 4 * π / 39) {b : ℕ}
    (hb : b / 4 = encodePitch ω / 4) :
    harmonicCount (decodePitch b) = harmonicCount ω := by
  have hx : 39 ≤ 4 * π / ω := by
    rw [le_div_iff₀ hω]
    rw [le_div_iff₀ (by norm_num)] at h
    linarith
  have h1 : π / ω + 0.25 = (4 * π / ω - 39 + (40 : ℕ)) / (4 : ℕ) := by
    push_cast
    ring
  rw [harmonicCount_decodePitch, hb, harmonicCount, h1, Nat.floor_div_natCast,
    Nat.floor_add_natCast (by linarith), floor_mul_natCast, encodePitch]
  congr 2
  omega

/-- The period of the decoded frequency is within a quarter of a sample. -/
theorem abs_period_sub_le {ω : ℝ} (hω : 0 < ω) (h : ω ≤ 4 * π / 39) :
    |2 * π / decodePitch (encodePitch ω) - 2 * π / ω| ≤ 1 / 4 := by
  have hx : 0 ≤ 4 * π / ω - 39 := by
    rw [sub_nonneg, le_div_iff₀ hω]
    rw [le_div_iff₀ (by norm_num)] at h
    linarith
  have h1 : 2 * π / decodePitch (encodePitch ω) = (encodePitch ω + 39.5) / 2 := by
    have : (encodePitch ω + 39.5 : ℝ) ≠ 0 := by positivity
    rw [decodePitch]
    field_simp
    ring
  have h2 : 2 * π / ω = 4 * π / ω / 2 := by ring
  have h3 := Nat.floor_le hx
  have h4 := Nat.lt_floor_add_one (4 * π / ω - 39)
  rw [h1, h2, encodePitch, abs_le]
  constructor <;> linarith

/-- Encoding a decoded frequency gives the same code. -/
theorem encodePitch_decodePitch (b : ℕ) : encodePitch (decodePitch b) = b := by
  have h : 4 * π / decodePitch b - 39 = b + 0.5 := by
    have : (b + 39.5 : ℝ) ≠ 0 := by positivity
    rw [decodePitch]
    field_simp
    ring
  rw [encodePitch, h, Nat.floor_eq_iff (by positivity)]
  constructor <;> norm_num

/-- Periods of at most 123.125 samples, the longest in the standard, have codes up to 207. -/
theorem encodePitch_le {ω : ℝ} (hω : 2 * π / 123.125 ≤ ω) : encodePitch ω ≤ 207 := by
  have h0 : 0 < ω := lt_of_lt_of_le (by positivity) hω
  rw [encodePitch, ← Nat.lt_succ_iff, Nat.floor_lt' (by norm_num)]
  rw [div_le_iff₀ (by norm_num)] at hω
  rw [sub_lt_iff_lt_add, div_lt_iff₀ h0]
  push_cast
  linarith

/-- The code of the voicing decisions `v 1, …, v K`, equation (49): the first decision is the most
significant bit. -/
def encodeVoicing (K : ℕ) (v : ℕ → Bool) : ℕ := Nat.ofBits fun i : Fin K => v (K - i)

/-- The decoded voicing decision of harmonic `l`, equations (50) and (51). The band of harmonic
`l` in equation (50) is `bandCount l`, and equation (51) is a formula for one bit of the code. -/
def decodeVoicing (K b l : ℕ) : Bool := b.testBit (K - bandCount l)

/-- Each harmonic gets the voicing decision of its band. -/
theorem decodeVoicing_encodeVoicing (v : ℕ → Bool) {L l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) :
    decodeVoicing (bandCount L) (encodeVoicing (bandCount L) v) l = v (bandCount l) := by
  have h1 : 1 ≤ bandCount l := by unfold bandCount; split <;> omega
  have h2 : bandCount l ≤ bandCount L := by unfold bandCount; split <;> split <;> omega
  rw [decodeVoicing, encodeVoicing, Nat.testBit_ofBits_lt _ _ (by omega)]
  congr 1
  simp only
  omega

end Cslib.IMBE
