/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Voiced speech synthesis in the IMBE vocoder

IMBE is the full-rate speech coder of Project 25 digital radio. Its decoder makes the voiced part of
the speech as a sum of cosines, one for every harmonic of the fundamental frequency. A frame has 160
samples, and the parameters of a harmonic change from frame to frame. There are two ways to pass
from the parameters of the previous frame to those of the current one. The first adds two cosines
with constant parameters, one fading out and one fading in. The second is a single cosine whose
amplitude and frequency move along straight lines. It is used for the first seven harmonics if the
fundamental changes by less than a tenth. A small correction of the frequency makes its phase end at
the phase of the current frame.

This file proves that the correction does this, that no smaller one does, and that the voiced signal
of one frame continues into that of the next, in whichever way each harmonic is made.

The parameters and samples are real numbers. The phases of the current frame are given, as the
standard makes them in part from a noise sequence. The unvoiced part of the speech is not included.

## Main definitions

* `Cslib.IMBE.freqShift`: the correction of the frequency, equation (138) of the standard.
* `Cslib.IMBE.synthesisWindow`: the synthesis window of Annex I, as a formula.
* `Cslib.IMBE.voicedHarmonic`: the signal of one harmonic, equations (130) to (138).
* `Cslib.IMBE.voicedSpeech`: the voiced signal of a frame, equation (127).

## Main results

* `Cslib.IMBE.phaseTrack_freqShift`: the phase ends at that of the current frame, up to whole turns.
* `Cslib.IMBE.abs_freqShift_le_of_phaseTrack_eq`: no smaller correction does this.
* `Cslib.IMBE.synthesisWindow_add`: the windows of consecutive frames add up to one.
* `Cslib.IMBE.voicedSpeech_frameLength`: the voiced signal of one frame, continued to its end, is
  the first sample of the next.

## References

* [TIA, *Project 25 Vocoder Description*][TIA102BABA], §11.3, pp. 60–62, and Annex I, pp. 95–96
-/

public section

namespace Cslib.IMBE

open Finset Real

/-! ### The interpolated phase -/

/-- The number of samples in a frame, `N` in the standard. -/
@[expose] def frameLength : ℕ := 160

/-- The parameters of one harmonic in one frame. -/
structure HarmonicParams where
  /-- The spectral amplitude. -/
  amplitude : ℝ
  /-- The phase at the end of the frame, in radians. -/
  phase : ℝ
  /-- The frequency in radians per sample: the fundamental times the number of the harmonic. -/
  freq : ℝ
  /-- Whether the harmonic is voiced. -/
  voiced : Bool

/-- The difference between the phase of the current frame `c` and the phase that the previous frame
`p` reaches at the mean of the two frequencies, equation (137). -/
@[expose] noncomputable def phaseGap (p c : HarmonicParams) : ℝ :=
  c.phase - p.phase - (p.freq + c.freq) * frameLength / 2

/-- The correction of the frequency, equation (138). -/
@[expose] noncomputable def freqShift (p c : HarmonicParams) : ℝ :=
  1 / frameLength * (phaseGap p c - 2 * π * ⌊(phaseGap p c + π) / (2 * π)⌋)

/-- The phase at time `t` when the frequency goes from that of `p` to that of `c` along a straight
line and is corrected by `δ`, equation (136). -/
@[expose] noncomputable def phaseTrack (p c : HarmonicParams) (δ t : ℝ) : ℝ :=
  p.phase + (p.freq + δ) * t + (c.freq - p.freq) * t ^ 2 / (2 * frameLength)

/-- The phase starts at that of the previous frame. -/
theorem phaseTrack_zero (p c : HarmonicParams) (δ : ℝ) : phaseTrack p c δ 0 = p.phase := by
  simp [phaseTrack]

/-- The end of the phase, for any correction. -/
theorem phaseTrack_frameLength (p c : HarmonicParams) (δ : ℝ) :
    phaseTrack p c δ frameLength = c.phase - (phaseGap p c - δ * frameLength) := by
  simp only [phaseTrack, phaseGap, frameLength]
  push_cast
  ring

/-- The frequency at time `t`. -/
theorem hasDerivAt_phaseTrack (p c : HarmonicParams) (δ t : ℝ) :
    HasDerivAt (phaseTrack p c δ)
      (p.freq + (c.freq - p.freq) * (t / frameLength) + δ) t := by
  have h₁ : HasDerivAt (fun t => p.phase + (p.freq + δ) * t) ((p.freq + δ) * 1) t :=
    ((hasDerivAt_id' t).const_mul _).const_add _
  have h₂ : HasDerivAt (fun t : ℝ => (c.freq - p.freq) * t ^ 2 / (2 * frameLength))
      ((c.freq - p.freq) * (2 * t) / (2 * frameLength)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (c.freq - p.freq)).div_const (2 * (frameLength : ℝ))
  refine (h₁.fun_add h₂).congr_deriv ?_
  simp only [frameLength]
  push_cast
  ring

/-- With the correction (138) the phase ends at that of the current frame, up to whole turns. -/
theorem phaseTrack_freqShift (p c : HarmonicParams) :
    phaseTrack p c (freqShift p c) frameLength =
      c.phase - ⌊(phaseGap p c + π) / (2 * π)⌋ * (2 * π) := by
  rw [phaseTrack_frameLength, freqShift]
  simp only [frameLength]
  push_cast
  ring

/-- The correction moves the phase by at most half a turn over the frame. -/
theorem abs_freqShift_le (p c : HarmonicParams) : |freqShift p c| * frameLength ≤ π := by
  have h2 : (0 : ℝ) < 2 * π := two_pi_pos
  have h₁ := (le_div_iff₀ h2).mp (Int.floor_le ((phaseGap p c + π) / (2 * π)))
  have h₂ := (div_lt_iff₀ h2).mp (Int.lt_floor_add_one ((phaseGap p c + π) / (2 * π)))
  have hN : (0 : ℝ) < frameLength := by norm_num [frameLength]
  have e : freqShift p c * frameLength =
      phaseGap p c - 2 * π * ⌊(phaseGap p c + π) / (2 * π)⌋ := by
    rw [freqShift, one_div, mul_right_comm, inv_mul_cancel₀ hN.ne', one_mul]
  rw [← abs_of_pos hN, ← abs_mul, e, abs_le]
  constructor <;> linarith

/-- No smaller correction makes the phase end at that of the current frame, up to whole turns. -/
theorem abs_freqShift_le_of_phaseTrack_eq {p c : HarmonicParams} {δ : ℝ} {k : ℤ}
    (h : phaseTrack p c δ frameLength = c.phase + k * (2 * π)) : |freqShift p c| ≤ |δ| := by
  have hN : (0 : ℝ) < frameLength := by norm_num [frameLength]
  have hd : δ * frameLength = freqShift p c * frameLength +
      (k + ⌊(phaseGap p c + π) / (2 * π)⌋ : ℤ) * (2 * π) := by
    have e := phaseTrack_freqShift p c
    rw [phaseTrack_frameLength] at h e
    push_cast
    linarith
  have hb := abs_freqShift_le p c
  refine le_of_mul_le_mul_right ?_ hN
  rcases eq_or_ne (k + ⌊(phaseGap p c + π) / (2 * π)⌋) 0 with h0 | h0
  · rw [h0, Int.cast_zero, zero_mul, add_zero] at hd
    rw [mul_right_cancel₀ hN.ne' hd]
  · have h1 : (1 : ℝ) ≤ |((k + ⌊(phaseGap p c + π) / (2 * π)⌋ : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs h0
    have h2 : 2 * π ≤ |((k + ⌊(phaseGap p c + π) / (2 * π)⌋ : ℤ) : ℝ) * (2 * π)| := by
      rw [abs_mul, abs_of_pos two_pi_pos]
      exact le_mul_of_one_le_left two_pi_pos.le h1
    have h3 := abs_sub_abs_le_abs_sub (((k + ⌊(phaseGap p c + π) / (2 * π)⌋ : ℤ) : ℝ) * (2 * π))
      (-(freqShift p c * frameLength))
    rw [abs_neg, sub_neg_eq_add, add_comm _ (freqShift p c * _), ← hd,
      abs_mul (freqShift p c), abs_mul δ, abs_of_pos hN] at h3
    linarith

/-- The phases of the standard are a part `ψ`, which advances at the mean frequency by (139), plus
an offset (140), which is zero in the first quarter of the harmonics and random in the others. The
correction makes up the change of the offset. In particular it is zero if the offsets are. -/
theorem freqShift_mul_frameLength {p c : HarmonicParams} {ψ a b : ℝ} (hp : p.phase = ψ + a)
    (hc : c.phase = ψ + (p.freq + c.freq) * frameLength / 2 + b) (h : b - a ∈ Set.Ico (-π) π) :
    freqShift p c * frameLength = b - a := by
  have e : phaseGap p c = b - a := by rw [phaseGap, hp, hc]; ring
  have hf : ⌊(b - a + π) / (2 * π)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff, Set.mem_Ico, le_div_iff₀ two_pi_pos, div_lt_one two_pi_pos]
    constructor <;> linarith [h.1, h.2]
  rw [freqShift, e, hf]
  simp only [frameLength, Int.cast_zero]
  push_cast
  ring

/-! ### One harmonic -/

/-- The synthesis window of Annex I: one up to 55 samples from the center, then a straight line to
zero at 105 samples. -/
@[expose] noncomputable def synthesisWindow (n : ℤ) : ℝ :=
  max 0 (min 1 ((105 - |(n : ℝ)|) / 50))

/-- The windows of consecutive frames add up to one. -/
theorem synthesisWindow_add {n : ℤ} (h₀ : 0 ≤ n) (h : n ≤ frameLength) :
    synthesisWindow n + synthesisWindow (n - frameLength) = 1 := by
  have h₀' : (0 : ℝ) ≤ n := by exact_mod_cast h₀
  have h' : (n : ℝ) ≤ 160 := by exact_mod_cast h
  simp only [synthesisWindow, frameLength]
  push_cast
  rw [abs_of_nonneg h₀', abs_of_nonpos (by linarith)]
  rcases le_total (n : ℝ) 55 with h₁ | h₁
  · rw [min_eq_left (by linarith), max_eq_right zero_le_one, max_eq_left, add_zero]
    exact (min_le_right _ _).trans (by linarith)
  · rcases le_total (n : ℝ) 105 with h₂ | h₂
    · rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
    · rw [max_eq_left ((min_le_right _ _).trans (by linarith)), min_eq_left (by linarith),
        max_eq_right zero_le_one, zero_add]

private theorem window_values : synthesisWindow 0 = 1 ∧ synthesisWindow (-frameLength) = 0 ∧
    synthesisWindow frameLength = 0 := by
  norm_num [synthesisWindow, frameLength]

/-- The windowed cosine of one frame, with time `n` counted from the end of the frame. It is zero if
the harmonic is unvoiced. -/
@[expose] noncomputable def windowedCosine (h : HarmonicParams) (n : ℤ) : ℝ :=
  if h.voiced then synthesisWindow n * h.amplitude * cos (h.freq * n + h.phase) else 0

/-- One harmonic of the voiced signal, from the previous frame `p` and the current frame `c`. If it
is voiced in both and `smooth` holds, it is one cosine, (134) to (138). Otherwise it is the sum of
the windowed cosines of the two frames, (130) to (133). -/
@[expose] noncomputable def voicedHarmonic (smooth : Prop) [Decidable smooth]
    (p c : HarmonicParams) (n : ℤ) : ℝ :=
  if p.voiced ∧ c.voiced ∧ smooth then
    (p.amplitude + n / frameLength * (c.amplitude - p.amplitude)) *
      cos (phaseTrack p c (freqShift p c) n)
  else windowedCosine p n + windowedCosine c (n - frameLength)

/-- At the start of the frame only the previous frame counts. -/
theorem voicedHarmonic_zero (smooth : Prop) [Decidable smooth] (p c : HarmonicParams) :
    voicedHarmonic smooth p c 0 = if p.voiced then p.amplitude * cos p.phase else 0 := by
  unfold voicedHarmonic
  split_ifs with h h' h'
  · simp [phaseTrack_zero]
  · exact absurd h.1 h'
  all_goals simp [windowedCosine, window_values, h']

/-- At the end of the frame only the current frame counts. -/
theorem voicedHarmonic_frameLength (smooth : Prop) [Decidable smooth] (p c : HarmonicParams) :
    voicedHarmonic smooth p c frameLength =
      if c.voiced then c.amplitude * cos c.phase else 0 := by
  unfold voicedHarmonic
  split_ifs with h h' h'
  · rw [Int.cast_natCast, phaseTrack_freqShift, cos_sub_int_mul_two_pi,
      div_self (by norm_num [frameLength])]
    ring
  · exact absurd h.2.1 h'
  all_goals simp [windowedCosine, window_values, h']

/-! ### All harmonics -/

/-- The parameters of a frame that the voiced synthesis uses. -/
structure SynthesisFrame where
  /-- The fundamental frequency in radians per sample. -/
  fundamental : ℝ
  /-- The number of harmonics. -/
  count : ℕ
  /-- The spectral amplitudes. -/
  amplitude : ℕ → ℝ
  /-- The phases at the end of the frame. -/
  phase : ℕ → ℝ
  /-- The voicing decisions. -/
  voiced : ℕ → Bool

/-- The parameters of harmonic `l`. Harmonics that the frame does not have are unvoiced, as the
standard says at (128) and (129). -/
@[expose] noncomputable def SynthesisFrame.harmonic (f : SynthesisFrame) (l : ℕ) :
    HarmonicParams where
  amplitude := f.amplitude l
  phase := f.phase l
  freq := f.fundamental * l
  voiced := f.voiced l && decide (l ≤ f.count)

/-- The voiced signal of the current frame `c` after the previous frame `p`, equation (127). -/
@[expose] noncomputable def voicedSpeech (p c : SynthesisFrame) (n : ℤ) : ℝ :=
  open scoped Classical in
  ∑ l ∈ Icc 1 (max p.count c.count),
    2 * voicedHarmonic (l < 8 ∧ |c.fundamental - p.fundamental| < 0.1 * c.fundamental)
      (p.harmonic l) (c.harmonic l) n

private theorem sum_boundary (f : SynthesisFrame) {L : ℕ} (hL : f.count ≤ L) :
    ∑ l ∈ Icc 1 L, 2 * (if (f.harmonic l).voiced then
      (f.harmonic l).amplitude * cos (f.harmonic l).phase else 0) =
    ∑ l ∈ Icc 1 f.count, 2 * (if (f.harmonic l).voiced then
      (f.harmonic l).amplitude * cos (f.harmonic l).phase else 0) := by
  refine (sum_subset (Icc_subset_Icc_right hL) fun l hl hl' => ?_).symm
  have : ¬ l ≤ f.count := fun h => hl' (mem_Icc.mpr ⟨(mem_Icc.mp hl).1, h⟩)
  simp [SynthesisFrame.harmonic, this]

/-- **The voiced signal joins between frames.** The formula of one frame, continued to its end, is
the first sample of the next frame. The frames may differ in all parameters, also in the number of
harmonics. -/
theorem voicedSpeech_frameLength (p c d : SynthesisFrame) :
    voicedSpeech p c frameLength = voicedSpeech c d 0 := by
  simp only [voicedSpeech, voicedHarmonic_frameLength, voicedHarmonic_zero]
  rw [sum_boundary c (le_max_right _ _), sum_boundary c (le_max_left _ _)]

end Cslib.IMBE
