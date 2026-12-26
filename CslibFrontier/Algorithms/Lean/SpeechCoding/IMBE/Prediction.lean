/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prediction of the spectral amplitudes in the IMBE vocoder

IMBE is the full-rate speech coder of Project 25 digital radio. It does not code the logarithms of
the spectral amplitudes of a frame directly. The encoder predicts them from the decoded amplitudes
of the previous frame and codes the differences, the prediction residuals. The decoder makes the
same prediction and adds it to the decoded residuals. If the number of harmonics changes, the
amplitudes of the previous frame are first interpolated at the new harmonics. The prediction is
their deviation from the mean, times a coefficient of at most 0.7.

A frame that is received with errors therefore spoils the frames after it. This file proves that
the effect dies out: two decoders that start with different amplitudes and then receive the same
residuals differ by at most `0.7 ^ t` times a constant after `t` frames. It also proves that the
error of a decoded amplitude in the encoder is the error of its residual in the same frame, so
the errors of quantization do not add up over the frames. The bound of
`Cslib.IMBE.sum_sq_decode_encode_sub_le` for the residuals is then also one for the logarithms of
the amplitudes.

The logarithms are real numbers, and harmonics are numbered from one, as in the standard. All frames
are decoded from their residuals. The standard repeats the previous frame if there are too many
errors, which is not included.

## Main definitions

* `Cslib.IMBE.predict`: the prediction in equations (54) and (77) of the standard.
* `Cslib.IMBE.logAmplitudes`: the logarithms of the amplitudes of all frames in the decoder.

## Main results

* `Cslib.IMBE.abs_logAmplitudes_sub_le`: the decoder recovers from errors.
* `Cslib.IMBE.addPrediction_sub`: the errors of quantization do not add up.

## References

* [TIA, *Project 25 Vocoder Description*][TIA102BABA], §6.3, pp. 26–27, and §6.4.2, p. 35
-/

public section

namespace Cslib.IMBE

open Finset

/-! ### The prediction -/

/-- The prediction coefficient, equation (55). -/
@[expose] noncomputable def predictionCoeff (L : ℕ) : ℝ :=
  if L ≤ 15 then 0.4 else if L ≤ 24 then 0.03 * L - 0.05 else 0.7

/-- The prediction coefficient is not negative. -/
theorem predictionCoeff_nonneg (L : ℕ) : 0 ≤ predictionCoeff L := by
  unfold predictionCoeff
  split_ifs with h
  · norm_num
  · have : (15 : ℝ) < L := by exact_mod_cast not_le.1 h
    linarith
  · norm_num

/-- The prediction coefficient is at most 0.7. -/
theorem predictionCoeff_le (L : ℕ) : predictionCoeff L ≤ 0.7 := by
  unfold predictionCoeff
  split_ifs with h h'
  · norm_num
  · have : (L : ℝ) ≤ 24 := by exact_mod_cast h'
    linarith
  · norm_num

/-- The logarithms `x` of the amplitudes of a frame with `L` harmonics, continued to all indices by
(56) and (57). -/
@[expose] def extendAmplitudes (L : ℕ) (x : ℕ → ℝ) (l : ℕ) : ℝ :=
  if l = 0 then 0 else x (min l L)

/-- The logarithms for a frame with `L'` harmonics, interpolated at harmonic `l` of a frame with `L`
harmonics, as in (52) to (54). -/
@[expose] noncomputable def resample (L' L : ℕ) (x : ℕ → ℝ) (l : ℕ) : ℝ :=
  let k : ℝ := L' / L * l
  (1 - (k - ⌊k⌋₊)) * extendAmplitudes L' x ⌊k⌋₊ + (k - ⌊k⌋₊) * extendAmplitudes L' x (⌊k⌋₊ + 1)

/-- The prediction for a frame with `L` harmonics from the logarithms `x` for the previous frame
with `L'` harmonics, as in (54) and (77). -/
@[expose] noncomputable def predict (L' L : ℕ) (x : ℕ → ℝ) (l : ℕ) : ℝ :=
  predictionCoeff L * resample L' L x l -
    predictionCoeff L / L * ∑ i ∈ Icc 1 L, resample L' L x i

private theorem resample_sub (L' L : ℕ) (x y : ℕ → ℝ) (l : ℕ) :
    resample L' L x l - resample L' L y l = resample L' L (x - y) l := by
  simp only [resample, extendAmplitudes, Pi.sub_apply]
  split_ifs <;> ring

/-- The prediction is additive. -/
theorem predict_sub (L' L : ℕ) (x y : ℕ → ℝ) (l : ℕ) :
    predict L' L x l - predict L' L y l = predict L' L (x - y) l := by
  simp only [predict, ← resample_sub, sum_sub_distrib]
  ring

/-- The residuals, equation (54), of the logarithms `y` for a frame with `L` harmonics. -/
@[expose] noncomputable def residual (L' L : ℕ) (x y : ℕ → ℝ) (l : ℕ) : ℝ :=
  y l - predict L' L x l

/-- The logarithms for a frame with `L` harmonics from its residuals `T`, equation (77). -/
@[expose] noncomputable def addPrediction (L' L : ℕ) (x T : ℕ → ℝ) (l : ℕ) : ℝ :=
  T l + predict L' L x l

/-- The errors of quantization do not add up: if the residuals of `y` are decoded as `T`, then the
error of a decoded logarithm is the error of its residual, whatever the previous frame `x` is. -/
theorem addPrediction_sub (L' L : ℕ) (x y T : ℕ → ℝ) (l : ℕ) :
    addPrediction L' L x T l - y l = T l - residual L' L x y l := by
  rw [addPrediction, residual]
  ring

/-! ### Recovery from errors -/

/-- The values `d 1, …, d L` and zero lie in an interval of length `w`. -/
private def SpreadLE (L : ℕ) (d : ℕ → ℝ) (w : ℝ) : Prop :=
  ∃ a b, a ≤ 0 ∧ 0 ≤ b ∧ b - a ≤ w ∧ ∀ l ∈ Icc 1 L, a ≤ d l ∧ d l ≤ b

private theorem extendAmplitudes_mem {L : ℕ} (hL : 1 ≤ L) {d : ℕ → ℝ} {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) (h : ∀ l ∈ Icc 1 L, a ≤ d l ∧ d l ≤ b) (l : ℕ) :
    a ≤ extendAmplitudes L d l ∧ extendAmplitudes L d l ≤ b := by
  unfold extendAmplitudes
  split_ifs with hl
  · exact ⟨ha, hb⟩
  · exact h _ (mem_Icc.2 ⟨le_min (Nat.one_le_iff_ne_zero.2 hl) hL, min_le_right _ _⟩)

private theorem resample_mem {L' : ℕ} (hL : 1 ≤ L') (L : ℕ) {d : ℕ → ℝ} {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) (h : ∀ l ∈ Icc 1 L', a ≤ d l ∧ d l ≤ b) (l : ℕ) :
    a ≤ resample L' L d l ∧ resample L' L d l ≤ b := by
  have hk : (0 : ℝ) ≤ L' / L * l := by positivity
  have h₁ := Nat.floor_le hk
  have h₂ := Nat.lt_floor_add_one ((L' : ℝ) / L * l)
  have e₁ := extendAmplitudes_mem hL ha hb h ⌊(L' : ℝ) / L * l⌋₊
  have e₂ := extendAmplitudes_mem hL ha hb h (⌊(L' : ℝ) / L * l⌋₊ + 1)
  simp only [resample]
  constructor <;> nlinarith

/-- The prediction shrinks the interval by the coefficient: interpolation stays in it, and the mean,
which is subtracted, is in it too. -/
private theorem SpreadLE.predict {L' L : ℕ} (hL' : 1 ≤ L') (hL : 1 ≤ L) {d : ℕ → ℝ} {w : ℝ}
    (h : SpreadLE L' d w) : SpreadLE L (predict L' L d) (predictionCoeff L * w) := by
  obtain ⟨a, b, ha, hb, hw, h⟩ := h
  have hr := resample_mem hL' L ha hb h
  have hρ := predictionCoeff_nonneg L
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  set m := (∑ i ∈ Icc 1 L, resample L' L d i) / L with hm
  have hm₁ : a ≤ m := by
    rw [hm, le_div_iff₀ hL₀]
    simpa [mul_comm] using card_nsmul_le_sum (Icc 1 L) _ a fun i _ => (hr i).1
  have hm₂ : m ≤ b := by
    rw [hm, div_le_iff₀ hL₀]
    simpa [mul_comm] using sum_le_card_nsmul (Icc 1 L) _ b fun i _ => (hr i).2
  have e (l : ℕ) : Cslib.IMBE.predict L' L d l = predictionCoeff L * (resample L' L d l - m) := by
    rw [Cslib.IMBE.predict, hm]
    ring
  refine ⟨predictionCoeff L * (a - m), predictionCoeff L * (b - m),
    mul_nonpos_of_nonneg_of_nonpos hρ (by linarith), mul_nonneg hρ (by linarith), ?_, ?_⟩
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) hρ
  · intro l _
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith [(hr l).1]) hρ,
      mul_le_mul_of_nonneg_left (by linarith [(hr l).2]) hρ⟩

/-- The logarithms of the amplitudes of consecutive frames in the decoder. Frame `t` has `L t`
harmonics and the residuals `T t`, and `x₀` are the logarithms for frame zero. -/
@[expose] noncomputable def logAmplitudes (L : ℕ → ℕ) (x₀ : ℕ → ℝ) (T : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => x₀
  | t + 1 => addPrediction (L t) (L (t + 1)) (logAmplitudes L x₀ T t) (T (t + 1))

/-- **The decoder recovers from errors.** If the logarithms for frame zero differ by at most `e` and
the residuals after it are the same, then the logarithms for frame `t` differ by at most
`2 e` times `0.7 ^ t`. The number of harmonics may change in every frame. -/
theorem abs_logAmplitudes_sub_le {L : ℕ → ℕ} (hL : ∀ t, 1 ≤ L t) {x₀ y₀ : ℕ → ℝ} {e : ℝ}
    (h : ∀ l ∈ Icc 1 (L 0), |x₀ l - y₀ l| ≤ e) (T : ℕ → ℕ → ℝ) (t : ℕ) {l : ℕ}
    (hl : l ∈ Icc 1 (L t)) :
    |logAmplitudes L x₀ T t l - logAmplitudes L y₀ T t l| ≤ 0.7 ^ t * (2 * e) := by
  have he : 0 ≤ e := (abs_nonneg _).trans (h 1 (mem_Icc.2 ⟨le_rfl, hL 0⟩))
  have key (t : ℕ) : SpreadLE (L t) (logAmplitudes L x₀ T t - logAmplitudes L y₀ T t)
      (0.7 ^ t * (2 * e)) := by
    induction t with
    | zero =>
      exact ⟨-e, e, by linarith, he, by linarith, fun l hl => abs_le.1 (h l hl)⟩
    | succ t ih =>
      obtain ⟨a, b, ha, hb, hw, hd⟩ := SpreadLE.predict (hL t) (hL (t + 1)) ih
      refine ⟨a, b, ha, hb, hw.trans ?_, fun l hl => ?_⟩
      · rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_right (predictionCoeff_le _) (by positivity)
      · have := hd l hl
        rwa [← predict_sub, ← add_sub_add_left_eq_sub _ _ (T (t + 1) l)] at this
  obtain ⟨a, b, ha, hb, hw, hd⟩ := key t
  have := hd l hl
  rw [Pi.sub_apply] at this
  rw [abs_le]
  constructor <;> linarith

end Cslib.IMBE
