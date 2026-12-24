/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.Undersampling

/-!
# The error of sampling too slowly
-/

register_result "undersampling-error" where
  title := "Aliasing and the error of the sampling series below the Nyquist rate"
  topic := "signal processing"
  sources := [
    { paper := Lapidoth2017,
      theorem := "Exercise 8.13 (The Error Due to Sub-Nyquist Sampling), part (ii), the first \
        identity of part (iii), and part (iv)",
      locator := "Ch. 8, §8.9, pp. 164-165" }
  ]
  theorems := [
    Cslib.SamplingTheorem.hasSum_sample_mul_sinc_aliasFreq,
    Cslib.SamplingTheorem.hasSum_sample_mul_sinc_tsum,
    Cslib.SamplingTheorem.norm_sub_tsum_sample_mul_sinc_le
  ]
  corollaries := [
    Cslib.SamplingTheorem.summable_norm_sample_sq,
    Cslib.SamplingTheorem.exists_norm_sub_tsum_sample_mul_sinc_eq
  ]
  review := .recorded
  scope := "The signal x is the inverse Fourier transform of an integrable complex spectrum X, \
    and T > 0 is the sampling period. The samples x(nT) are assumed to be square summable; this \
    is proved for a square-integrable X that vanishes at almost every frequency above some W, \
    with no relation between W and T, which is the source's hypothesis. At every time t, the sum \
    over the integers n of x(nT) sinc(pi (t/T - n)), with sinc u = sin u / u, is the integral \
    over |f| <= 1/(2T) of exp(2 pi i f t) times the sum over the integers m of X(f + m/T). It \
    differs from x(t) by at most twice the integral of |X| over |f| > 1/(2T). The \
    series is also the integral over all f of exp(2 pi i a(f) t) X(f), where a(f) = f - \
    round(f T)/T is the alias of f; the source writes this as a sum over the bands of width 1/T, \
    in the first identity of part (iii). All sums over n converge unconditionally. Not in the \
    source: the weaker hypothesis and, for every T, a signal with a nonzero bound that attains it \
    at some time. Part (i) and the second identity of part (iii) are steps of the source's proof \
    and are not stated separately. Noise and quantization are not included."
