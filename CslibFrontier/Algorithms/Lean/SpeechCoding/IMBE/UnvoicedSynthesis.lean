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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# Synthesis of the unvoiced speech in the IMBE vocoder

DRAFT.
-/

public section

namespace Cslib.IMBE

open Finset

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

/-- **The noise has the full period**: it takes each of its 53125 values once before it repeats. -/
theorem minimalPeriod_noiseStep : Function.minimalPeriod noiseStep 3147 = 53125 := by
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

/-! ### The level of a band -/

/-- The transform `U` of the noise in the band of harmonic `l`, scaled to the amplitude `M` with the
coefficient `γ` of the windows, equation (120). -/
@[expose] noncomputable def scaledNoise (U : ℤ → ℂ) (ω γ M : ℝ) (l : ℕ) (m : ℤ) : ℂ :=
  ↑(γ * M / √((∑ k ∈ bins ω l (l + 1), ‖U k‖ ^ 2) / #(bins ω l (l + 1)))) * U m

/-- **The level of a band is exact.** The mean square of the scaled noise over the bins of a band is
the square of `γ` times the amplitude, whatever the noise is, as long as it is not zero there. -/
theorem sum_norm_scaledNoise_sq {U : ℤ → ℂ} {ω : ℝ} {l : ℕ}
    (hU : ∑ k ∈ bins ω l (l + 1), ‖U k‖ ^ 2 ≠ 0) (γ M : ℝ) :
    (∑ m ∈ bins ω l (l + 1), ‖scaledNoise U ω γ M l m‖ ^ 2) / #(bins ω l (l + 1)) =
      (γ * M) ^ 2 := by
  have hc : (#(bins ω l (l + 1)) : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, card_ne_zero]
    exact nonempty_of_sum_ne_zero hU
  have h0 : 0 ≤ (∑ k ∈ bins ω l (l + 1), ‖U k‖ ^ 2) / (#(bins ω l (l + 1)) : ℝ) :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  simp only [scaledNoise, norm_mul, Complex.norm_real, mul_pow, ← mul_sum, Real.norm_eq_abs, sq_abs,
    div_pow, Real.sq_sqrt h0]
  field_simp

/-! ### Overlap and add -/

/-- The unvoiced speech from the previous frame `p` and the current frame `c`, equation (126). -/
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
difference. So no other value of the sample fits the two frames as well. -/
theorem sq_add_sq_eq_overlapAdd (p c : ℤ → ℝ) (x : ℝ) {n : ℤ} (h₀ : 0 ≤ n)
    (h : n ≤ frameLength) :
    (synthesisWindow n * x - p n) ^ 2 +
        (synthesisWindow (n - frameLength) * x - c (n - frameLength)) ^ 2 =
      (synthesisWindow n * overlapAdd p c n - p n) ^ 2 +
        (synthesisWindow (n - frameLength) * overlapAdd p c n - c (n - frameLength)) ^ 2 +
      (synthesisWindow n ^ 2 + synthesisWindow (n - frameLength) ^ 2) *
        (x - overlapAdd p c n) ^ 2 := by
  have e : overlapAdd p c n * (synthesisWindow n ^ 2 + synthesisWindow (n - frameLength) ^ 2) =
      synthesisWindow n * p n + synthesisWindow (n - frameLength) * c (n - frameLength) :=
    div_mul_cancel₀ _ (synthesisWindow_sq_add_pos h₀ h).ne'
  linear_combination 2 * (x - overlapAdd p c n) * e

end Cslib.IMBE
