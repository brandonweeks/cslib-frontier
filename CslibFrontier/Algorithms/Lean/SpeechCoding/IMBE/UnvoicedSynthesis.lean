/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.HarmonicFit
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.VoicedSynthesis
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Unvoiced speech synthesis in the IMBE vocoder

IMBE is the full-rate speech coder of Project 25 digital radio. Its decoder makes the unvoiced part
of the speech from noise. It takes the transform of a windowed piece of a noise sequence, scales it
in the band of every unvoiced harmonic to the amplitude of the harmonic, and sets it to zero
elsewhere. The inverse transform is one frame. Two consecutive frames overlap and are added with
weights from the window.

This file proves that the noise has the longest possible period, that a frame is real and has
exactly the energy that the amplitudes ask for, whatever the noise is, and that overlap and add
undoes the window and is a least squares estimate.

The noise `u` of a frame is any real sequence, so that the results do not depend on the generator.
The standard moves its noise sequence by 160 samples in every frame. The coefficient `γ` is also
arbitrary. The standard computes it in equation (121) from the synthesis window and the window of
the pitch refinement. The samples are real numbers.

## Main definitions

* `Cslib.IMBE.noise`: the noise sequence, equation (117) of the standard.
* `Cslib.IMBE.unvoicedSpectrum`: the scaled spectrum of a frame, equations (119), (120) and (124).
* `Cslib.IMBE.unvoicedFrame`: its inverse transform, equation (125).
* `Cslib.IMBE.overlapAdd`: the unvoiced speech from two consecutive frames, equation (126).

## Main results

* `Cslib.IMBE.noise_eq_iff`: the noise repeats after 53125 samples and not before.
* `Cslib.IMBE.conj_unvoicedFrame`: the samples of a frame are real.
* `Cslib.IMBE.sum_norm_unvoicedFrame_sq`: the energy of a frame.
* `Cslib.IMBE.overlapAdd_window`: overlap and add undoes the window.
* `Cslib.IMBE.overlapAdd_error_eq`: overlap and add is the least squares estimate.

## References

* [TIA, *Project 25 Vocoder Description*][TIA102BABA], §11.2, pp. 58–59
* [D. W. Griffin and J. S. Lim, *Signal Estimation from Modified Short-Time Fourier
  Transform*][GriffinLim1984], for the least squares estimate
* [T. E. Hull and A. R. Dobell, *Random Number Generators*][HullDobell1962], for the period
-/

public section

namespace Cslib.IMBE

open Finset ComplexConjugate Cslib.DiscreteTime
open scoped FourierTransform

/-! ### The noise -/

/-- One step of the noise generator, equation (117). -/
@[expose] def noiseStep (u : ℕ) : ℕ := (171 * u + 11213) % 53125

/-- The noise, equation (117). Index zero is the sample `-105` of the standard. -/
@[expose] def noise (n : ℕ) : ℕ := noiseStep^[n] 3147

private theorem noise_modEq (n : ℕ) :
    170 * noise n + 11213 ≡ 171 ^ n * (170 * 3147 + 11213) [MOD 170 * 53125] := by
  induction n with
  | zero => simp [noise, Nat.ModEq]
  | succ n ih =>
    have h : 170 * noise (n + 1) ≡ 170 * (171 * noise n + 11213) [MOD 170 * 53125] := by
      rw [noise, Function.iterate_succ_apply']
      exact (Nat.mod_modEq _ _).mul_left' 170
    calc 170 * noise (n + 1) + 11213
        ≡ 170 * (171 * noise n + 11213) + 11213 [MOD 170 * 53125] := h.add_right _
      _ = 171 * (170 * noise n + 11213) := by ring
      _ ≡ 171 * (171 ^ n * (170 * 3147 + 11213)) [MOD 170 * 53125] := ih.mul_left _
      _ = 171 ^ (n + 1) * (170 * 3147 + 11213) := by ring

private theorem noise_lt (n : ℕ) : noise n < 53125 := by
  cases n with
  | zero => simp [noise]
  | succ n => rw [noise, Function.iterate_succ_apply']; exact Nat.mod_lt _ (by norm_num)

private theorem noise_eq_start_iff (n : ℕ) :
    noise n = 3147 ↔ 171 ^ n * (170 * 3147 + 11213) ≡ 170 * 3147 + 11213 [MOD 170 * 53125] := by
  constructor
  · intro h
    simpa [h] using (noise_modEq n).symm
  · intro h
    have h := ((noise_modEq n).trans h).add_right_cancel'
    have := Nat.ModEq.mul_left_cancel' (by norm_num) h
    exact this.eq_of_lt_of_lt (noise_lt n) (by norm_num)

private theorem minimalPeriod_noiseStep : Function.minimalPeriod noiseStep 3147 = 53125 := by
  have hd : Function.minimalPeriod noiseStep 3147 ∣ 53125 :=
    Function.IsPeriodicPt.minimalPeriod_dvd ((noise_eq_start_iff 53125).2 (by decide +kernel))
  have hn (k : ℕ) (hk : noise k ≠ 3147) : ¬ Function.minimalPeriod noiseStep 3147 ∣ k :=
    fun h => hk ((Function.isPeriodicPt_iff_minimalPeriod_dvd).2 h)
  have h5 := hn 10625 (mt (noise_eq_start_iff _).1 (by decide +kernel))
  have h17 := hn 3125 (mt (noise_eq_start_iff _).1 (by decide +kernel))
  have hm : Function.minimalPeriod noiseStep 3147 ∈ Nat.divisors 53125 :=
    Nat.mem_divisors.2 ⟨hd, by norm_num⟩
  generalize Function.minimalPeriod noiseStep 3147 = p at *
  have : ∀ p ∈ Nat.divisors 53125, ¬ p ∣ 10625 → ¬ p ∣ 3125 → p = 53125 := by decide +kernel
  exact this p hm h5 h17

/-- **The noise has the full period**: it takes 53125 different values and then repeats them. This
is an instance of the criterion of Hull and Dobell for linear congruential generators. -/
theorem noise_eq_iff (m n : ℕ) : noise m = noise n ↔ m ≡ n [MOD 53125] := by
  have hmod (k : ℕ) : noise k = noiseStep^[k % 53125] 3147 := by
    rw [← minimalPeriod_noiseStep, Function.iterate_mod_minimalPeriod_eq, noise]
  have hlt (k : ℕ) : k % 53125 < Function.minimalPeriod noiseStep 3147 := by
    rw [minimalPeriod_noiseStep]; exact Nat.mod_lt _ (by norm_num)
  rw [hmod m, hmod n, Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (hlt m) (hlt n),
    Nat.ModEq]

/-! ### The level of a band -/

/-- The transform `U` of the noise in the band of harmonic `l`, scaled to the amplitude `M` with the
coefficient `γ` of the windows, equation (120). -/
@[expose] noncomputable def scaledNoise (U : ℤ → ℂ) (ω γ M : ℝ) (l : ℕ) (m : ℤ) : ℂ :=
  ↑(γ * M / √((∑ k ∈ bins ω l (l + 1), ‖U k‖ ^ 2) / #(bins ω l (l + 1)))) * U m

/-- **The level of a band is exact.** The mean square of the scaled noise over the bins of a band is
the square of `γ` times the amplitude, whatever the noise is, as long as it is not zero there. -/
theorem sum_norm_scaledNoise_sq {U : ℤ → ℂ} {ω : ℝ} {l : ℕ}
    (hU : ∑ k ∈ bins ω l (l + 1), ‖U k‖ ^ 2 ≠ 0) (γ M : ℝ) :
    ∑ m ∈ bins ω l (l + 1), ‖scaledNoise U ω γ M l m‖ ^ 2 =
      #(bins ω l (l + 1)) * (γ * M) ^ 2 := by
  have hc : (#(bins ω l (l + 1)) : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, card_ne_zero]
    exact nonempty_of_sum_ne_zero hU
  have h0 : 0 ≤ (∑ k ∈ bins ω l (l + 1), ‖U k‖ ^ 2) / (#(bins ω l (l + 1)) : ℝ) :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  simp only [scaledNoise, norm_mul, Complex.norm_real, mul_pow, ← mul_sum, Real.norm_eq_abs, sq_abs,
    div_pow, Real.sq_sqrt h0]
  field_simp

/-! ### One frame -/

/-- The 256 point transform of the windowed noise `u`, equation (118). The window is zero outside
the 209 samples of the sum there. -/
@[expose] noncomputable def noiseTransform (u : ℤ → ℝ) (m : ℤ) : ℂ :=
  dtft (fun n => (u n * synthesisWindow n : ℝ)) (m / 256)

/-- The spectrum of the unvoiced speech, equations (119), (120) and (124): the scaled noise in the
bands of the unvoiced harmonics up to `L`, and zero elsewhere. -/
@[expose] noncomputable def unvoicedSpectrum (u : ℤ → ℝ) (ω γ : ℝ) (L : ℕ)
    (h : ℕ → HarmonicParams) (m : ℤ) : ℂ :=
  if |m| ∈ bins ω 1 (L + 1) ∧ (h (harmonic ω |m|)).voiced = false then
    scaledNoise (noiseTransform u) ω γ (h (harmonic ω |m|)).amplitude (harmonic ω |m|) m
  else 0

/-- One frame of unvoiced speech before overlap and add, equation (125), for `-128 ≤ n < 128`. -/
@[expose] noncomputable def unvoicedFrame (u : ℤ → ℝ) (ω γ : ℝ) (L : ℕ)
    (h : ℕ → HarmonicParams) (n : ℤ) : ℂ :=
  (∑ m ∈ Ico (-128) 128, unvoicedSpectrum u ω γ L h m * 𝐞 (m * n / 256)) / 256

variable {u : ℤ → ℝ} {ω γ : ℝ} {L : ℕ} {h : ℕ → HarmonicParams}

private theorem conj_noiseTransform (m : ℤ) :
    conj (noiseTransform u m) = noiseTransform u (-m) := by
  simp only [noiseTransform, conj_dtft, Int.cast_neg, neg_div]

private theorem conj_unvoicedSpectrum (m : ℤ) :
    conj (unvoicedSpectrum u ω γ L h m) = unvoicedSpectrum u ω γ L h (-m) := by
  simp only [unvoicedSpectrum, abs_neg, scaledNoise]
  split_ifs
  · rw [map_mul, Complex.conj_ofReal, conj_noiseTransform]
  · exact map_zero _

private theorem pos_of_mem_bins (hω : 0 < ω) {m : ℤ} {q : ℕ} (hm : m ∈ bins ω 1 q) : 0 < m := by
  refine lt_of_lt_of_le ?_ (mem_Ico.1 hm).1
  rw [Int.ceil_pos, bandEdge]
  norm_num
  positivity

private theorem unvoicedSpectrum_neg_nyquist :
    unvoicedSpectrum u ω γ L h (-128) = unvoicedSpectrum u ω γ L h 128 := by
  have : noiseTransform u 128 = noiseTransform u (-128) := by
    rw [noiseTransform, noiseTransform, ← dtft_add_intCast _ (((-128 : ℤ) : ℝ) / 256) 1]
    norm_num
  simp only [unvoicedSpectrum, abs_neg, scaledNoise, this]

/-- **The samples of a frame are real.** -/
theorem conj_unvoicedFrame (n : ℤ) :
    conj (unvoicedFrame u ω γ L h n) = unvoicedFrame u ω γ L h n := by
  have hc (m : ℤ) : conj (unvoicedSpectrum u ω γ L h m * 𝐞 (m * n / 256)) =
      unvoicedSpectrum u ω γ L h (-m) * 𝐞 ((-m : ℤ) * n / 256) := by
    rw [map_mul, conj_unvoicedSpectrum, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
    congr 4
    push_cast
    ring
  have hs : Ico (-128 : ℤ) 128 = insert (-128) (Ioo (-128) 128) :=
    (insert_left_Ioo (by norm_num)).symm
  have hq : (𝐞 ((-(-128) : ℤ) * n / 256) : ℂ) = 𝐞 ((-128 : ℤ) * n / 256) := by
    rw [show ((-(-128) : ℤ) : ℝ) * n / 256 = (-128 : ℤ) * n / 256 + n by push_cast; ring,
      coe_fourierChar_add, coe_fourierChar_intCast, mul_one]
  rw [unvoicedFrame, map_div₀, map_sum, sum_congr rfl fun m _ => hc m, hs,
    sum_insert (by simp), sum_insert (by simp), hq, neg_neg, ← unvoicedSpectrum_neg_nyquist]
  congr 2
  · refine sum_nbij' (- ·) (- ·) ?_ ?_ (fun m _ => neg_neg m) (fun m _ => neg_neg m)
      fun m _ => rfl
    all_goals intro m hm; rw [mem_Ioo] at hm ⊢; omega
  · exact Complex.conj_ofNat 256

/-- The sum of an even function that is zero outside a set of positive bins and its mirror image. -/
private theorem sum_Ico_eq_two_mul {B : Finset ℤ} {f : ℤ → ℝ} (hB : ∀ m ∈ B, 0 < m ∧ m < 128)
    (hf : ∀ m, f (-m) = f m) (h0 : ∀ m, |m| ∉ B → f m = 0) :
    ∑ m ∈ Ico (-128) 128, f m = 2 * ∑ m ∈ B, f m := by
  rw [two_mul, ← sum_subset (s₁ := B ∪ B.image (- ·)), sum_union,
    sum_image neg_injective.injOn]
  · simp only [hf]
  · rw [disjoint_left]
    intro m h1 h2
    obtain ⟨k, hk, rfl⟩ := mem_image.1 h2
    have := hB _ h1
    have := hB _ hk
    omega
  · intro m h
    rw [mem_union, mem_image] at h
    rw [mem_Ico]
    rcases h with h | ⟨k, hk, rfl⟩
    · have := hB _ h
      omega
    · have := hB _ hk
      omega
  · intro m _ h
    refine h0 m fun h' => h ?_
    rw [mem_union, mem_image]
    rcases abs_choice m with e | e
    · exact .inl (e ▸ h')
    · exact .inr ⟨-m, e ▸ h', neg_neg m⟩

/-- The energy of the spectrum in the band of one harmonic. -/
private theorem sum_norm_unvoicedSpectrum_sq (hω : 0 < ω) {l : ℕ} (hl : l ∈ Icc 1 L)
    (hu : (h l).voiced = false → ∑ k ∈ bins ω l (l + 1), ‖noiseTransform u k‖ ^ 2 ≠ 0) :
    ∑ m ∈ bins ω l (l + 1), ‖unvoicedSpectrum u ω γ L h m‖ ^ 2 =
      if (h l).voiced = false then #(bins ω l (l + 1)) * (γ * (h l).amplitude) ^ 2 else 0 := by
  have hS (m : ℤ) (hm : m ∈ bins ω l (l + 1)) : unvoicedSpectrum u ω γ L h m =
      if (h l).voiced = false then
        scaledNoise (noiseTransform u) ω γ (h l).amplitude l m else 0 := by
    have h1 : m ∈ bins ω 1 (L + 1) := bins_subset ω hl hm
    have h2 : |m| = m := abs_of_pos (pos_of_mem_bins hω h1)
    simp only [unvoicedSpectrum, h2, harmonic_eq_of_mem_bins hm, h1, true_and]
  rw [sum_congr rfl fun m hm => by rw [hS m hm]]
  split_ifs with hv
  · exact sum_norm_scaledNoise_sq (hu hv) _ _
  · simp

/-- **The energy of a frame is exact.** It is that of the unvoiced harmonics, each with its squared
amplitude times the number of its bins, whatever the noise is, as long as it is not zero in a whole
band. The last band must end below bin 128. -/
theorem sum_norm_unvoicedFrame_sq (hL : ⌈bandEdge ω (L + 1)⌉ ≤ 128)
    (hu : ∀ l ∈ Icc 1 L, (h l).voiced = false →
      ∑ k ∈ bins ω l (l + 1), ‖noiseTransform u k‖ ^ 2 ≠ 0) :
    ∑ n ∈ Ico (-128) 128, ‖unvoicedFrame u ω γ L h n‖ ^ 2 =
      (∑ l ∈ Icc 1 L with (h l).voiced = false,
        #(bins ω l (l + 1)) * (γ * (h l).amplitude) ^ 2) / 128 := by
  rcases le_or_gt ω 0 with hω | hω
  · have hS (m : ℤ) : unvoicedSpectrum u ω γ L h m = 0 := by
      simp [unvoicedSpectrum, bins_eq_empty_of_nonpos hω (Nat.le_add_left 1 L)]
    simp [unvoicedFrame, hS, bins_eq_empty_of_nonpos hω (Nat.le_succ _)]
  have hhalf := sum_Ico_eq_two_mul (B := bins ω 1 (L + 1))
    (f := fun m => ‖unvoicedSpectrum u ω γ L h m‖ ^ 2)
    (fun m hm => ⟨pos_of_mem_bins hω hm, by rw [bins, mem_Ico] at hm; omega⟩)
    (fun m => by rw [← conj_unvoicedSpectrum, RCLike.norm_conj])
    (fun m hm => by rw [unvoicedSpectrum, ite_eq_right fun h => hm h.1]; simp)
  have e : (-128 : ℤ) + 256 = 128 := by norm_num
  have hP := sum_norm_sum_mul_fourierChar_sq (N := 256) (unvoicedSpectrum u ω γ L h) (-128) (-128)
  simp only [Nat.cast_ofNat, e] at hP
  simp only [unvoicedFrame, norm_div, div_pow, ← Finset.sum_div]
  rw [hP, hhalf, sum_bins hω.le, sum_filter,
    ← sum_congr rfl fun l hl => sum_norm_unvoicedSpectrum_sq hω hl (hu l hl),
    show Ico 1 (L + 1) = Icc 1 L from rfl, Complex.norm_ofNat]
  ring

/-- The condition on the noise can hold: the transform of a single impulse is one in every bin. -/
example (m : ℤ) : noiseTransform (Pi.single 0 1) m = 1 := by
  rw [noiseTransform, dtft_eq_sum (s := {0}) fun n hn => by
    simp [Pi.single_eq_of_ne (notMem_singleton.1 hn)]]
  norm_num [synthesisWindow]

/-! ### Overlap and add -/

/-- The unvoiced speech from the previous frame `p` and the current frame `c`, equation (126). The
frames are real by `conj_unvoicedFrame`. -/
@[expose] noncomputable def overlapAdd (p c : ℤ → ℝ) (n : ℤ) : ℝ :=
  (synthesisWindow n * p n + synthesisWindow (n - frameLength) * c (n - frameLength)) /
    (synthesisWindow n ^ 2 + synthesisWindow (n - frameLength) ^ 2)

private theorem synthesisWindow_sq_add_pos {n : ℤ} (h₀ : 0 ≤ n) (h : n ≤ frameLength) :
    0 < synthesisWindow n ^ 2 + synthesisWindow (n - frameLength) ^ 2 := by
  nlinarith [synthesisWindow_add h₀ h,
    sq_nonneg (synthesisWindow n - synthesisWindow (n - frameLength))]

/-- **Overlap and add undoes the window.** If both frames are windowed pieces of one signal `s`, the
result is `s`. -/
theorem overlapAdd_window (s : ℤ → ℝ) {n : ℤ} (h₀ : 0 ≤ n) (h : n ≤ frameLength) :
    overlapAdd (fun k => synthesisWindow k * s k)
      (fun k => synthesisWindow k * s (k + frameLength)) n = s n := by
  rw [overlapAdd, div_eq_iff (synthesisWindow_sq_add_pos h₀ h).ne', sub_add_cancel]
  ring

/-- **Overlap and add is the least squares estimate.** The squared distance of the two frames from
the windowed values of a sample `x` exceeds that of `overlapAdd p c n` by a multiple of the squared
difference. So where a window is not zero, no other value of the sample fits the two frames as well.
The estimate is due to Griffin and Lim, to whom the standard refers. -/
theorem overlapAdd_error_eq (p c : ℤ → ℝ) (x : ℝ) (n : ℤ) :
    (synthesisWindow n * x - p n) ^ 2 +
        (synthesisWindow (n - frameLength) * x - c (n - frameLength)) ^ 2 =
      (synthesisWindow n * overlapAdd p c n - p n) ^ 2 +
        (synthesisWindow (n - frameLength) * overlapAdd p c n - c (n - frameLength)) ^ 2 +
      (synthesisWindow n ^ 2 + synthesisWindow (n - frameLength) ^ 2) *
        (x - overlapAdd p c n) ^ 2 := by
  by_cases h : synthesisWindow n ^ 2 + synthesisWindow (n - frameLength) ^ 2 = 0
  · obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (sq_nonneg _)).1 h
    simp [pow_eq_zero_iff two_ne_zero |>.1 h₁, pow_eq_zero_iff two_ne_zero |>.1 h₂]
  · have e : overlapAdd p c n * (synthesisWindow n ^ 2 + synthesisWindow (n - frameLength) ^ 2) =
        synthesisWindow n * p n + synthesisWindow (n - frameLength) * c (n - frameLength) :=
      div_mul_cancel₀ _ h
    linear_combination 2 * (x - overlapAdd p c n) * e

end Cslib.IMBE
