/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.FilterBank
public import CslibFrontier.Foundations.Analysis.Fourier.Polyphase
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.IntervalCases

/-!
# Quadrature mirror filter banks

The second analysis filter is the first shifted by half a cycle per sample. With the
opposite sign in synthesis the aliased terms cancel. The remaining response determines
whether the bank reconstructs its input up to a delay. The two channels also share
the same two low-rate convolutions in each direction.

See [Oppenheim and Schafer, third edition][OppenheimSchafer2026], §4.7.6, pp. 203–204,
(4.113a–c) through (4.117d) and Figures 4.45–46. We use cycles per sample. The spectral
results require absolute summability. The sharing identities only require convergence
of the indicated series, which holds for FIR filters on arbitrary bilateral inputs.
The odd-delay obstruction is a consequence derived here.
-/

public section

open scoped FourierTransform DiscreteConvolution

namespace Cslib.DiscreteTime

variable {a x : ℤ → ℂ}

/-- The two-channel quadrature mirror bank (4.113) with doubled synthesis taps. -/
@[expose] noncomputable def qmf (a x : ℤ → ℂ) :=
  filterBank 2 ![a, modulate (1 / 2) a] ![(2 : ℂ) • a, (-2 : ℂ) • modulate (1 / 2) a] x

private theorem qmf_coeff (a : ℤ → ℂ) (f : ℝ) :
    dtft ((2 : ℂ) • a) f * dtft a f +
      dtft ((-2 : ℂ) • modulate (1 / 2) a) f * dtft (modulate (1 / 2) a) f =
        2 * (dtft a f ^ 2 - dtft a (f - 1 / 2) ^ 2) ∧
    dtft ((2 : ℂ) • a) f * dtft a (f - 1 / 2) +
      dtft ((-2 : ℂ) • modulate (1 / 2) a) f * dtft (modulate (1 / 2) a) (f - 1 / 2) = 0 := by
  simp only [dtft_smul, dtft_modulate]
  rw [show f - 1 / 2 - 1 / 2 = f + ((-1 : ℤ) : ℝ) by push_cast; ring, dtft_add_intCast]
  constructor <;> ring

/-- The alias cancels, leaving the difference of squares in (4.114). -/
theorem dtft_qmf (ha : Summable a) (hx : Summable x) (f : ℝ) :
    dtft (qmf a x) f = (dtft a f ^ 2 - dtft a (f - 1 / 2) ^ 2) * dtft x f := by
  have hb := summable_modulate ha (1 / 2)
  rw [qmf, dtft_twoChannel (g := (2 : ℂ) • a) (h := (-2 : ℂ) • modulate (1 / 2) a) ha hb
    (ha.const_smul (2 : ℂ)) (hb.const_smul (-2 : ℂ)) hx,
    (qmf_coeff a f).1, (qmf_coeff a f).2]
  ring

/-- Perfect reconstruction with a prescribed delay is equivalent to (4.115). -/
theorem qmf_delay_iff (ha : Summable a) (m : ℤ) :
    (∀ x : ℤ → ℂ, Summable x → qmf a x = fun n => x (n - m)) ↔
      ∀ f : ℝ, dtft a f ^ 2 - dtft a (f - 1 / 2) ^ 2 = (𝐞 (-(m * f)) : ℂ) := by
  have hb := summable_modulate ha (1 / 2)
  have hs : ∀ i : Fin 2, Summable (![a, modulate (1 / 2) a] i) := by
    intro i; fin_cases i <;> assumption
  have ht : ∀ i : Fin 2, Summable (![(2 : ℂ) • a, (-2 : ℂ) • modulate (1 / 2) a] i) := by
    intro i; fin_cases i
    · exact ha.const_smul (2 : ℂ)
    · exact hb.const_smul (-2 : ℂ)
  unfold qmf
  rw [filterBank_delay_iff (by decide) hs ht]
  simp only [Finset.mem_range, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h f
    have e := h f 0 (by decide)
    push_cast at e
    rw [zero_div, add_zero, (qmf_coeff a f).1] at e
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) e
  · intro h f j hj
    interval_cases j
    · push_cast
      rw [zero_div, add_zero, (qmf_coeff a f).1, h]
    · push_cast
      rw [show f + 1 / 2 = f - 1 / 2 + ((1 : ℤ) : ℝ) by push_cast; ring,
        dtft_add_intCast, dtft_add_intCast,
        (qmf_coeff a f).2]

/-- A quadrature mirror bank can only reconstruct with an odd delay. -/
theorem qmf_odd (ha : Summable a) (m : ℤ)
    (he : ∀ x : ℤ → ℂ, Summable x → qmf a x = fun n => x (n - m)) : Odd m := by
  by_contra hn
  obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp hn
  have h0 := (qmf_delay_iff ha m).mp he 0
  have h1 := (qmf_delay_iff ha m).mp he (1 / 2)
  rw [hk, show -(((k + k : ℤ) : ℝ) * (1 / 2)) = ((-k : ℤ) : ℝ) by push_cast; ring,
    coe_fourierChar_intCast, sub_self] at h1
  rw [show (0 : ℝ) - 1 / 2 = 1 / 2 + ((-1 : ℤ) : ℝ) by norm_num, dtft_add_intCast,
    mul_zero, neg_zero] at h0
  simp only [AddChar.map_zero_eq_one, Circle.coe_one] at h0 h1
  have : (1 : ℂ) = 0 := by linear_combination -(h0 + h1) / 2
  exact one_ne_zero this

private theorem half_char : (𝐞 (1 / 2) : ℂ) = -1 := by
  rw [Real.fourierChar_apply, show 2 * Real.pi * (1 / 2) = Real.pi by ring,
    Complex.exp_pi_mul_I]

/-- Two taps on opposite phases reconstruct with delay the sum of their positions.
The two-point moving average (4.116a) takes both weights equal to one half. -/
theorem qmf_pair (p q : ℤ) (c d : ℂ) (hc : c * d = 1 / 4) :
    let w : ℤ → ℂ := Pi.single (2 * p) c + Pi.single (2 * q + 1) d
    ∀ x : ℤ → ℂ, Summable x → qmf w x = fun n => x (n - (2 * p + (2 * q + 1))) := by
  intro w
  have hn : 2 * p ≠ 2 * q + 1 := by omega
  have hs : ∀ n ∉ ({2 * p, 2 * q + 1} : Finset ℤ), w n = 0 := by
    intro n h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    simp [w, h.1, h.2]
  apply (qmf_delay_iff (summable_of_ne_finset_zero hs) _).mpr
  intro f
  rw [dtft_eq_sum hs, dtft_eq_sum hs]
  simp only [Finset.sum_pair hn, w, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hn,
    Pi.single_eq_of_ne hn.symm, add_zero, zero_add]
  push_cast
  rw [show -(2 * (p : ℝ) * (f - 1 / 2)) = -(2 * p * f) + p by ring,
    show -((2 * (q : ℝ) + 1) * (f - 1 / 2)) = -((2 * q + 1) * f) + q + 1 / 2 by ring,
    show -((2 * (p : ℝ) + (2 * q + 1)) * f) = -(2 * p * f) + -((2 * q + 1) * f) by ring]
  simp only [coe_fourierChar_add, coe_fourierChar_intCast, half_char, mul_one]
  linear_combination 4 * (𝐞 (-(2 * p * f)) : ℂ) * 𝐞 (-((2 * q + 1) * f)) * hc

private theorem mod_even (a : ℤ → ℂ) :
    polyphase 2 (modulate (1 / 2) a) 0 = polyphase 2 a 0 := by
  funext n
  simp only [polyphase, modulate, Fin.val_zero, Nat.cast_zero, add_zero]
  push_cast
  rw [show (n : ℝ) * 2 * (1 / 2) = n by ring, coe_fourierChar_intCast, mul_one]

private theorem mod_odd (a : ℤ → ℂ) :
    polyphase 2 (modulate (1 / 2) a) 1 = -polyphase 2 a 1 := by
  funext n
  simp only [polyphase, modulate, Pi.neg_apply, Fin.val_one, Nat.cast_one]
  push_cast
  rw [show ((n : ℝ) * 2 + 1) * (1 / 2) = n + 1 / 2 by ring,
    coe_fourierChar_add, coe_fourierChar_intCast, half_char, one_mul, mul_neg_one]

/-- Figure 4.45. Both analysis outputs use the same two convolutions. -/
theorem qmf_analysis (hs : ∀ n : ℤ, Summable fun j => a j * x (2 * n - j)) :
    let e := polyphase 2 a 0 ⋆ᵣ₊ decimate 2 x
    let o := polyphase 2 a 1 ⋆ᵣ₊ decimate 2 (fun n => x (n - 1))
    decimate 2 (a ⋆ᵣ₊ x) = e + o ∧
      decimate 2 (modulate (1 / 2) a ⋆ᵣ₊ x) = e - o := by
  have hm (n : ℤ) : Summable fun j => modulate (1 / 2) a j * x (2 * n - j) := by
    apply Summable.of_norm
    simpa only [modulate, norm_mul, Circle.norm_coe, mul_one] using (hs n).norm
  rw [decimate_convolution_polyphase 2 a x hs,
    decimate_convolution_polyphase 2 _ x hm,
    Fin.sum_univ_two, Fin.sum_univ_two, mod_even, mod_odd]
  simp only [Fin.val_zero, Nat.cast_zero, neg_zero, add_zero,
    Fin.val_one, Nat.cast_one, eq_self, true_and, sub_eq_add_neg]
  congr 1
  funext n
  simp [tsum_neg]

/-- Figure 4.46. Subtract before the even filter and add before the odd filter. -/
theorem qmf_synthesis {u v : ℤ → ℂ}
    (hu : ∀ k n, Summable fun j => 2 * polyphase 2 a k j * u (n - j))
    (hv : ∀ k n, Summable fun j => 2 * polyphase 2 a k j * v (n - j)) :
    let y := ((2 : ℂ) • a ⋆ᵣ₊ expand 2 u) +
      ((-2 : ℂ) • modulate (1 / 2) a ⋆ᵣ₊ expand 2 v)
    polyphase 2 y 0 = (2 : ℂ) • polyphase 2 a 0 ⋆ᵣ₊ (u - v) ∧
      polyphase 2 y 1 = (2 : ℂ) • polyphase 2 a 1 ⋆ᵣ₊ (u + v) := by
  have hlin (w z : ℤ → ℂ) (k : Fin 2) :
      polyphase 2 (w + z) k = polyphase 2 w k + polyphase 2 z k := by
    funext n; simp only [polyphase, Pi.add_apply]
  have hsc (r : ℂ) (w : ℤ → ℂ) (k : Fin 2) :
      polyphase 2 (r • w) k = r • polyphase 2 w k := by
    funext n; simp only [polyphase, Pi.smul_apply]
  dsimp only
  simp only [hlin, polyphase_interpolate, hsc, mod_even, mod_odd]
  constructor
  · funext n
    simp only [Pi.add_apply, convolution_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      neg_mul, tsum_neg, ← sub_eq_add_neg]
    simpa only [mul_sub, Pi.smul_apply, smul_eq_mul] using
      ((hu 0 n).tsum_sub
        (hv 0 n)).symm
  · funext n
    simp only [Pi.add_apply, convolution_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
      neg_mul_neg]
    simpa only [mul_add, Pi.smul_apply, smul_eq_mul] using
      ((hu 1 n).tsum_add
        (hv 1 n)).symm
end Cslib.DiscreteTime
