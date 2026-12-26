/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Tables
public import CslibFrontier.Foundations.Analysis.Fourier.DiscreteCosine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The coder of the IMBE spectral amplitudes

The IMBE coder divides the prediction residuals of the log spectral amplitudes of a frame into six
blocks and takes the discrete cosine transform of each block. The six first coefficients are
transformed again. The first result, the overall gain, goes through a quantizer with 64 levels, and
all the other coefficients through uniform quantizers. This module defines the coder and bounds the
error of the decoded residuals.

The prediction of the amplitudes from the previous frame, equations (52) to (57) and (75) to (79),
is not included.

## Main definitions

* `Cslib.IMBE.quantize`, `Cslib.IMBE.dequantize`: the uniform quantizer.
* `Cslib.IMBE.quantizeGain`: the quantizer of the first gain.
* `Cslib.IMBE.blockCoeff`, `Cslib.IMBE.gain`, `Cslib.IMBE.reconstruct`: the transforms and their
  inverse.
* `Cslib.IMBE.encode`, `Cslib.IMBE.decode`: the coder.

## Main results

* `Cslib.IMBE.abs_dequantize_quantize_sub_le`: the error of the uniform quantizer is at most half a
  step.
* `Cslib.IMBE.quantize_dequantize`: quantizing the value of a code gives the code.
* `Cslib.IMBE.reconstruct_gain_blockCoeff`: the inverse transforms recover the residuals.
* `Cslib.IMBE.sum_sq_reconstruct_sub`: the energy of the error of the residuals, from the errors of
  the coefficients.
* `Cslib.IMBE.sum_sq_decode_encode_sub_le`: the energy of the error of the coder, from the step
  sizes and the coefficients without bits.

## References

* [TIA, *Project 25 Vocoder Description*, ANSI/TIA-102.BABA][TIA102BABA], Sections 6.3 and 6.4
  (pp. 26-34) and Annex E (p. 70). Equation (72) has the same error as (64), explained at
  `higherIndex`.
-/

public section

open Finset Cslib.DiscreteTime

namespace Cslib.IMBE

/-! ### The uniform quantizer -/

/-- The uniform quantizer with `B` bits and step `Δ`, equations (62) and (63). -/
@[expose] noncomputable def quantize (B : ℕ) (Δ x : ℝ) : ℕ :=
  (min (2 ^ B - 1) (⌊x / Δ⌋ + 2 ^ (B - 1))).toNat

/-- The value of a code of the uniform quantizer, equations (68) and (71). -/
@[expose] noncomputable def dequantize (B : ℕ) (Δ : ℝ) (b : ℕ) : ℝ :=
  if B = 0 then 0 else Δ * (b - 2 ^ (B - 1) + 1 / 2)

/-- A code has `B` bits. -/
theorem quantize_lt (B : ℕ) (Δ x : ℝ) : quantize B Δ x < 2 ^ B := by
  have h : (0 : ℤ) < 2 ^ B := by positivity
  zify
  rw [quantize, Int.toNat_eq_max]
  omega

/-- Within the range of the quantizer, the error is at most half a step. At the upper end of the
range, the code is the last one. -/
theorem abs_dequantize_quantize_sub_le {B : ℕ} {Δ x : ℝ} (hB : B ≠ 0) (hΔ : 0 < Δ)
    (hlo : -2 ^ (B - 1) * Δ ≤ x) (hhi : x ≤ 2 ^ (B - 1) * Δ) :
    |dequantize B Δ (quantize B Δ x) - x| ≤ Δ / 2 := by
  have hpow : (2 : ℤ) ^ B = 2 * 2 ^ (B - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hB)]
  have h1 : -2 ^ (B - 1) ≤ ⌊x / Δ⌋ := by
    rw [Int.le_floor, le_div_iff₀ hΔ]; push_cast; exact hlo
  rcases hhi.eq_or_lt with rfl | hhi
  · have hf : ⌊2 ^ (B - 1) * Δ / Δ⌋ = (2 : ℤ) ^ (B - 1) := by
      rw [mul_div_cancel_right₀ _ hΔ.ne']; exact_mod_cast Int.floor_intCast (R := ℝ) (2 ^ (B - 1))
    have hq : ((quantize B Δ (2 ^ (B - 1) * Δ) : ℕ) : ℤ) = 2 * 2 ^ (B - 1) - 1 := by
      have : (0 : ℤ) < 2 ^ (B - 1) := by positivity
      rw [quantize, hf, Int.toNat_eq_max]; omega
    have hq' : ((quantize B Δ (2 ^ (B - 1) * Δ) : ℕ) : ℝ) = 2 * 2 ^ (B - 1) - 1 := by
      exact_mod_cast hq
    rw [dequantize, ite_eq_right hB, hq', abs_le]
    constructor <;> nlinarith
  have h2 : ⌊x / Δ⌋ < 2 ^ (B - 1) := by
    rw [Int.floor_lt, div_lt_iff₀ hΔ]; push_cast; exact hhi
  have hq : ((quantize B Δ x : ℕ) : ℤ) = ⌊x / Δ⌋ + 2 ^ (B - 1) := by
    rw [quantize, Int.toNat_eq_max]; omega
  have hq' : ((quantize B Δ x : ℕ) : ℝ) = ⌊x / Δ⌋ + 2 ^ (B - 1) := by exact_mod_cast hq
  have h3 := (le_div_iff₀ hΔ).1 (Int.floor_le (x / Δ))
  have h4 := (div_lt_iff₀ hΔ).1 (Int.lt_floor_add_one (x / Δ))
  rw [dequantize, ite_eq_right hB, hq', abs_le]
  constructor <;> nlinarith

/-- Quantizing the value of a code gives the code. -/
theorem quantize_dequantize {B b : ℕ} {Δ : ℝ} (hΔ : Δ ≠ 0) (hb : b < 2 ^ B) :
    quantize B Δ (dequantize B Δ b) = b := by
  rcases eq_or_ne B 0 with rfl | hB
  · obtain rfl : b = 0 := by simpa using hb
    simp [quantize]
  have hf : ⌊dequantize B Δ b / Δ⌋ = (b : ℤ) - 2 ^ (B - 1) := by
    rw [dequantize, ite_eq_right hB, mul_div_cancel_left₀ _ hΔ, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hb' : (b : ℤ) < 2 ^ B := by exact_mod_cast hb
  zify
  rw [quantize, hf, Int.toNat_eq_max]
  omega

/-! ### The transform of the residuals -/

/-- The amplitudes of a frame, by block and by place in the block. -/
@[expose] def blockEquiv (L : ℕ) : (Σ i, Fin (blockLength L i)) ≃ Fin L :=
  finSigmaFinEquiv.trans (finCongr (sum_blockLength L))

/-- The coefficients of the six blocks, equation (60). -/
@[expose] noncomputable def blockCoeff {L : ℕ} (T : Fin L → ℝ) (i : Fin 6) :
    Fin (blockLength L i) → ℝ :=
  dct fun j => T (blockEquiv L ⟨i, j⟩)

/-- The transformed gain vector, equation (61): the transform of the first coefficients. -/
@[expose] noncomputable def gain {L : ℕ} (hL : 6 ≤ L) (T : Fin L → ℝ) : Fin 6 → ℝ :=
  dct fun i => blockCoeff T i ⟨0, by unfold blockLength; omega⟩

/-- The decoder, equations (67), (69) and (73): the residuals from a transformed gain vector and the
higher order coefficients. The first coefficients in `C` are not used. -/
@[expose] noncomputable def reconstruct {L : ℕ} (g : Fin 6 → ℝ)
    (C : (i : Fin 6) → Fin (blockLength L i) → ℝ) (l : Fin L) : ℝ :=
  let p := (blockEquiv L).symm l
  idct (fun k => if (k : ℕ) = 0 then idct g p.1 else C p.1 k) p.2

/-- One block of the decoder, equation (73). -/
theorem reconstruct_blockEquiv {L : ℕ} (g : Fin 6 → ℝ)
    (C : (i : Fin 6) → Fin (blockLength L i) → ℝ) (i : Fin 6) (j : Fin (blockLength L i)) :
    reconstruct g C (blockEquiv L ⟨i, j⟩) =
      idct (fun k => if (k : ℕ) = 0 then idct g i else C i k) j := by
  have h (l : Fin L) (p : Σ i, Fin (blockLength L i)) (hp : (blockEquiv L).symm l = p) :
      reconstruct g C l = idct (fun k => if (k : ℕ) = 0 then idct g p.1 else C p.1 k) p.2 := by
    subst hp
    rfl
  exact h _ _ (Equiv.symm_apply_apply _ _)

/-- **The error of the decoder.** The energy of the error is a weighted sum of the squared errors of
the coefficients. -/
theorem sum_sq_reconstruct_sub {L : ℕ} (hL : 6 ≤ L) (T : Fin L → ℝ) (g : Fin 6 → ℝ)
    (C : (i : Fin 6) → Fin (blockLength L i) → ℝ) :
    ∑ l, (reconstruct g C l - T l) ^ 2 =
      ∑ i, blockLength L i * ((idct (fun m => g m - gain hL T m) i) ^ 2 +
        2 * ∑ k ∈ higherIndices L i, (C i k - blockCoeff T i k) ^ 2) := by
  have hsub {n : ℕ} (a b : Fin n → ℝ) (j : Fin n) :
      idct a j - idct b j = idct (fun k => a k - b k) j := by
    simp only [idct, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [← (blockEquiv L).sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  have hpos : 0 < blockLength L i := by unfold blockLength; omega
  have hT (j) : T (blockEquiv L ⟨i, j⟩) = idct (blockCoeff T i) j := by rw [blockCoeff, idct_dct]
  simp only [reconstruct_blockEquiv, hT, hsub]
  rw [sum_sq_eq_dct, dct_idct]
  congr 1
  rw [← sum_filter_add_sum_filter_not univ (fun k : Fin (blockLength L i) => (k : ℕ) = 0)]
  congr 1
  · rw [show (univ.filter fun k : Fin (blockLength L i) => (k : ℕ) = 0) = {⟨0, hpos⟩} by
      ext k; simp [Fin.ext_iff], sum_singleton]
    have hg : blockCoeff T i ⟨0, hpos⟩ = idct (gain hL T) i := by rw [gain, idct_dct]
    simp [dctWeight, hg, hsub]
  · rw [higherIndices, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk0 : (k : ℕ) ≠ 0 := (mem_filter.1 hk).2
    simp [dctWeight, hk0]

/-- Without quantization, the decoder recovers the residuals. -/
theorem reconstruct_gain_blockCoeff {L : ℕ} (hL : 6 ≤ L) (T : Fin L → ℝ) :
    reconstruct (gain hL T) (blockCoeff T) = T := by
  funext l
  obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv L).surjective l
  have hC : (fun k : Fin (blockLength L i) =>
      if (k : ℕ) = 0 then idct (gain hL T) i else blockCoeff T i k) = blockCoeff T i := by
    funext k
    split_ifs with h
    · rw [gain, idct_dct]
      exact congrArg _ (Fin.ext h.symm)
    · rfl
  rw [reconstruct_blockEquiv, hC, blockCoeff, idct_dct]

/-- **The error bound of the decoder**, from bounds on the errors of the coefficients. -/
private theorem sum_sq_reconstruct_sub_le {L : ℕ} (hL : 6 ≤ L) {T : Fin L → ℝ} {g : Fin 6 → ℝ}
    {C : (i : Fin 6) → Fin (blockLength L i) → ℝ} {δ : Fin 6 → ℝ}
    {ε : (i : Fin 6) → Fin (blockLength L i) → ℝ} (hg : ∀ m, |g m - gain hL T m| ≤ δ m)
    (hC : ∀ i, ∀ k ∈ higherIndices L i, |C i k - blockCoeff T i k| ≤ ε i k) :
    ∑ l, (reconstruct g C l - T l) ^ 2 ≤
      ((L + 5) / 6 : ℕ) * (6 * ∑ m, dctWeight m * δ m ^ 2) +
        ∑ i, blockLength L i *
          (2 * ∑ k ∈ higherIndices L i, ε i k ^ 2) := by
  rw [sum_sq_reconstruct_sub hL]
  simp_rw [mul_add]
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ i : Fin 6, (((L + 5) / 6 : ℕ) : ℝ) * idct (fun m => g m - gain hL T m) i ^ 2 := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast (by unfold blockLength; omega : blockLength L i ≤ (L + 5) / 6)
      _ = (((L + 5) / 6 : ℕ) : ℝ) * (6 * ∑ m, dctWeight m * (g m - gain hL T m) ^ 2) := by
          rw [← mul_sum, sum_sq_eq_dct, dct_idct]; norm_num
      _ ≤ _ := by
          have hm (m : Fin 6) : dctWeight m * (g m - gain hL T m) ^ 2 ≤ dctWeight m * δ m ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hg m)).1 (abs_le.1 (hg m)).2)
              (dctWeight_pos m).le
          have := sum_le_sum fun m (_ : m ∈ univ) => hm m
          gcongr
  · refine sum_le_sum fun i _ => ?_
    have : ∑ k ∈ higherIndices L i, (C i k - blockCoeff T i k) ^ 2 ≤
        ∑ k ∈ higherIndices L i, ε i k ^ 2 :=
      sum_le_sum fun k hk => sq_le_sq' (abs_le.1 (hC i k hk)).1 (abs_le.1 (hC i k hk)).2
    gcongr

/-! ### The first gain -/

/-- A level of the quantizer of the first gain, Annex E. -/
@[expose] def gainLevel (b : Fin 64) : ℝ := (gainLevels.getD b 0 : ℚ)

/-- The code of the first gain: the number of a nearest level. The standard does not say which one
to take between two levels at the same distance. -/
noncomputable def quantizeGain (x : ℝ) : Fin 64 :=
  (exists_min_image univ (fun b => |gainLevel b - x|) univ_nonempty).choose

/-- No level is nearer than the chosen one. -/
theorem abs_gainLevel_quantizeGain_sub_le (x : ℝ) (b : Fin 64) :
    |gainLevel (quantizeGain x) - x| ≤ |gainLevel b - x| :=
  (exists_min_image univ (fun b => |gainLevel b - x|) univ_nonempty).choose_spec.2 b (mem_univ b)

/-- The levels increase, by at most `0.570964`. -/
private theorem gainLevel_succ (b : ℕ) (hb : b + 1 < 64) :
    gainLevel ⟨b, by omega⟩ < gainLevel ⟨b + 1, hb⟩ ∧
      gainLevel ⟨b + 1, hb⟩ - gainLevel ⟨b, by omega⟩ ≤ 0.570964 := by
  have h : ∀ b ∈ List.range 63, gainLevels.getD b 0 < gainLevels.getD (b + 1) 0 ∧
      gainLevels.getD (b + 1) 0 - gainLevels.getD b 0 ≤ (570964 / 1000000 : ℚ) := by
    decide +kernel
  obtain ⟨h1, h2⟩ := h b (by simp; omega)
  refine ⟨by unfold gainLevel; exact_mod_cast h1, ?_⟩
  have : ((gainLevels.getD (b + 1) 0 - gainLevels.getD b 0 : ℚ) : ℝ) ≤ (570964 / 1000000 : ℚ) := by
    exact_mod_cast h2
  unfold gainLevel
  push_cast at this
  norm_num at this ⊢
  linarith

/-- Between the first and the last level, the error of the first gain is at most half the largest
distance between two levels. -/
theorem abs_gainLevel_quantizeGain_sub_le_of_mem {x : ℝ} (hlo : gainLevel 0 ≤ x)
    (hhi : x ≤ gainLevel 63) : |gainLevel (quantizeGain x) - x| ≤ 0.285482 := by
  have key : ∀ n (hn : n < 64), x ≤ gainLevel ⟨n, hn⟩ →
      ∃ b : Fin 64, |gainLevel b - x| ≤ 0.285482 := by
    intro n
    induction n with
    | zero =>
      intro hn h
      refine ⟨0, ?_⟩
      rw [show gainLevel 0 = x from le_antisymm hlo h]
      norm_num
    | succ n ih =>
      intro hn h
      by_cases h' : x ≤ gainLevel ⟨n, by omega⟩
      · exact ih _ h'
      push Not at h'
      have h2 := (gainLevel_succ n hn).2
      by_cases hm : x - gainLevel ⟨n, by omega⟩ ≤ 0.285482
      · exact ⟨⟨n, by omega⟩, by rw [abs_le]; constructor <;> linarith⟩
      · exact ⟨⟨n + 1, hn⟩, by rw [abs_le]; constructor <;> linarith⟩
  obtain ⟨b, hb⟩ := key 63 (by norm_num) hhi
  exact (abs_gainLevel_quantizeGain_sub_le x b).trans hb

/-! ### The coder -/

/-- The codes of the spectral amplitudes of a frame. The entry `gain 0` and the entries of `higher`
for the first coefficients of the blocks are not used, and have no meaning. -/
structure Code (L : ℕ) where
  /-- The code of the first element of the transformed gain vector. -/
  first : Fin 64
  /-- The codes of the other elements of the transformed gain vector. -/
  gain : Fin 6 → ℕ
  /-- The codes of the higher order coefficients. -/
  higher : (i : Fin 6) → Fin (blockLength L i) → ℕ

/-- The encoder of the prediction residuals, Section 6.3. -/
@[expose] noncomputable def encode {L : ℕ} (hL : 6 ≤ L) (T : Fin L → ℝ) : Code L where
  first := quantizeGain (gain hL T 0)
  gain m := quantize (gainBit L m) (gainStep L m) (gain hL T m)
  higher i k := quantize (higherBit L i k) (higherStep L i k) (blockCoeff T i k)

/-- The transformed gain vector of a code, Section 6.4.1. -/
@[expose] noncomputable def Code.gainValue {L : ℕ} (c : Code L) (m : Fin 6) : ℝ :=
  if m = 0 then gainLevel c.first else dequantize (gainBit L m) (gainStep L m) (c.gain m)

/-- The higher order coefficients of a code, Section 6.4.2. -/
@[expose] noncomputable def Code.higherValue {L : ℕ} (c : Code L) (i : Fin 6)
    (k : Fin (blockLength L i)) : ℝ :=
  dequantize (higherBit L i k) (higherStep L i k) (c.higher i k)

/-- The decoder of the prediction residuals, Section 6.4. -/
@[expose] noncomputable def decode {L : ℕ} (c : Code L) : Fin L → ℝ :=
  reconstruct c.gainValue c.higherValue

/-- A coefficient is within the range of its uniform quantizer. A coefficient without bits has no
range. -/
@[expose] def InRange (B : ℕ) (Δ x : ℝ) : Prop :=
  B ≠ 0 → -2 ^ (B - 1) * Δ ≤ x ∧ x ≤ 2 ^ (B - 1) * Δ

/-- The bound on the error of a coefficient: half a step, or the coefficient itself if it has no
bits. -/
@[expose] noncomputable def coeffError (B : ℕ) (Δ x : ℝ) : ℝ := if B = 0 then |x| else Δ / 2

private theorem abs_dequantize_quantize_sub_le_coeffError {B : ℕ} {Δ x : ℝ} (hΔ : B ≠ 0 → 0 < Δ)
    (h : InRange B Δ x) : |dequantize B Δ (quantize B Δ x) - x| ≤ coeffError B Δ x := by
  by_cases hB : B = 0
  · simp [dequantize, coeffError, hB]
  · rw [coeffError, ite_eq_right hB]
    exact abs_dequantize_quantize_sub_le hB (hΔ hB) (h hB).1 (h hB).2

private theorem stepFactor_pos {B : ℕ} (h0 : B ≠ 0) (h : B ≤ 10) : 0 < stepFactor B := by
  have : ∀ B ∈ List.range 11, B ≠ 0 → 0 < stepFactor B := by decide +kernel
  exact this B (by simp; omega) h0

private theorem getD_le_ten {l : List (List ℕ)} (h : ∀ r ∈ l, ∀ b ∈ r, b ≤ 10) (a n : ℕ) :
    (l.getD a []).getD n 0 ≤ 10 := by
  simp only [List.getD_eq_getElem?_getD]
  rcases ha : l[a]? with _ | r
  · simp
  rcases hn : r[n]? with _ | b
  · simp [hn]
  · simpa [hn] using h r (List.mem_of_getElem? ha) b (List.mem_of_getElem? hn)

private theorem gainBit_le_ten (L : ℕ) (m : Fin 6) : gainBit L m ≤ 10 := by
  unfold gainBit gainBits
  split
  · exact getD_le_ten (by decide +kernel) _ _
  · simp

private theorem higherBit_le_ten (L : ℕ) (i : Fin 6) (k : ℕ) : higherBit L i k ≤ 10 := by
  unfold higherBit higherBits
  split
  · exact getD_le_ten (by decide +kernel) _ _
  · simp

private theorem gainStep_pos (L : ℕ) {m : Fin 6} (hm : m ≠ 0) (hB : gainBit L m ≠ 0) :
    0 < gainStep L m := by
  refine mul_pos (stepFactor_pos hB (gainBit_le_ten L m)) ?_
  have : ∀ m : Fin 6, m ≠ 0 → 0 < gainSpread.getD (m - 1) 0 := by decide +kernel
  exact this m hm

private theorem higherStep_pos {L : ℕ} {i : Fin 6} (k : Fin (blockLength L i))
    (hB : higherBit L i k ≠ 0) : 0 < higherStep L i k := by
  have h56 : L ≤ 56 := by
    by_contra h
    refine hB ?_
    have hl : higherBitsTable.length ≤ L - 9 := by
      have : higherBitsTable.length = 48 := by decide +kernel
      omega
    simp [higherBit, higherBits, List.getElem?_eq_none hl]
  refine mul_pos (stepFactor_pos hB (higherBit_le_ten L i k)) ?_
  have : ∀ k ∈ List.range 10, 0 < higherSpread.getD (k - 1) 0 := by decide +kernel
  have hk := k.isLt
  exact this k (by simp only [blockLength] at hk; simp; omega)

/-- **The error of the coder.** If the first gain is between the first and the last level and the
other coefficients are within the ranges of their quantizers, then the energy of the error of the
decoded residuals is bounded by the step sizes and by the coefficients without bits. The
standard has `L` between 9 and 56. For other `L`, only the first gain has bits. The
example below shows that the conditions can be met. -/
theorem sum_sq_decode_encode_sub_le {L : ℕ} (hL : 6 ≤ L) (T : Fin L → ℝ)
    (h0 : gainLevel 0 ≤ gain hL T 0 ∧ gain hL T 0 ≤ gainLevel 63)
    (hg : ∀ m ≠ 0, InRange (gainBit L m) (gainStep L m) (gain hL T m))
    (hC : ∀ i, ∀ k ∈ higherIndices L i,
      InRange (higherBit L i k) (higherStep L i k) (blockCoeff T i k)) :
    ∑ l, (decode (encode hL T) l - T l) ^ 2 ≤
      ((L + 5) / 6 : ℕ) * (6 * (0.285482 ^ 2 +
        2 * ∑ m with m ≠ 0, coeffError (gainBit L m) (gainStep L m) (gain hL T m) ^ 2)) +
      ∑ i, blockLength L i * (2 * ∑ k ∈ higherIndices L i,
        coeffError (higherBit L i k) (higherStep L i k) (blockCoeff T i k) ^ 2) := by
  refine (sum_sq_reconstruct_sub_le hL (δ := fun m => if m = 0 then 0.285482 else
    coeffError (gainBit L m) (gainStep L m) (gain hL T m))
    (ε := fun i k => coeffError (higherBit L i k) (higherStep L i k) (blockCoeff T i k))
    (fun m => ?_) fun i k hk => ?_).trans_eq ?_
  · by_cases hm : m = 0
    · subst hm
      simpa [Code.gainValue, encode] using abs_gainLevel_quantizeGain_sub_le_of_mem h0.1 h0.2
    · simpa [Code.gainValue, encode, hm] using abs_dequantize_quantize_sub_le_coeffError
        (fun hB => by exact_mod_cast gainStep_pos L hm hB) (hg m hm)
  · exact abs_dequantize_quantize_sub_le_coeffError
      (fun hB => by exact_mod_cast higherStep_pos k hB) (hC i k hk)
  · congr 3
    rw [sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ (n := 5)]
    simp [dctWeight, mul_sum, Fin.succ_ne_zero]

private theorem dct_one {n : ℕ} (k : Fin n) :
    dct (fun _ => (1 : ℝ)) k = if (k : ℕ) = 0 then 1 else 0 := by
  have h : (fun _ : Fin n => (1 : ℝ)) = idct (fun k => if (k : ℕ) = 0 then 1 else 0) := by
    funext j
    rw [idct, sum_eq_single ⟨0, j.pos⟩]
    · simp [dctWeight, dctCos]
    · intro k _ hk
      have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
      simp [this]
    · simp
  rw [h, dct_idct]

private theorem inRange_zero {B : ℕ} {Δ : ℝ} (h : B ≠ 0 → 0 < Δ) : InRange B Δ 0 := by
  intro hB
  have : 0 < 2 ^ (B - 1) * Δ := mul_pos (by positivity) (h hB)
  constructor <;> linarith

/-- A frame in which all the residuals are equal to `1` meets the conditions of
`sum_sq_decode_encode_sub_le`. -/
private example {L : ℕ} (hL : 6 ≤ L) :
    (gainLevel 0 ≤ gain hL (fun _ => 1) 0 ∧ gain hL (fun _ => 1) 0 ≤ gainLevel 63) ∧
    (∀ m ≠ 0, InRange (gainBit L m) (gainStep L m) (gain hL (fun _ => 1) m)) ∧
    ∀ i, ∀ k ∈ higherIndices L i,
      InRange (higherBit L i k) (higherStep L i k) (blockCoeff (fun _ => 1) i k) := by
  have hb (i : Fin 6) (k : Fin (blockLength L i)) :
      blockCoeff (fun _ : Fin L => (1 : ℝ)) i k = if (k : ℕ) = 0 then 1 else 0 := dct_one k
  have hg (m : Fin 6) : gain hL (fun _ => 1) m = if (m : ℕ) = 0 then 1 else 0 := by
    simp only [gain, hb]
    exact dct_one m
  refine ⟨?_, fun m hm => ?_, fun i k hk => ?_⟩
  · rw [hg]
    norm_num [gainLevel, gainLevels]
  · rw [hg, ite_eq_right fun h : (m : ℕ) = 0 => hm (Fin.ext h)]
    exact inRange_zero fun hB => by exact_mod_cast gainStep_pos L hm hB
  · rw [hb, ite_eq_right (mem_filter.1 hk).2]
    exact inRange_zero fun hB => by exact_mod_cast higherStep_pos k hB

end Cslib.IMBE
