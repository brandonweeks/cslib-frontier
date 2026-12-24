/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.PassbandSampling

/-!
# The sampling theorem for passband signals
-/

register_result "passband-sampling" where
  title := "The sampling theorem for passband signals"
  topic := "signal processing"
  sources := [
    { paper := Lapidoth2017,
      theorem := "Theorem 9.3.1 (The Sampling Theorem for Passband Signals); Theorem 7.7.12 (vi)",
      locator := "Ch. 9, §9.3, p. 172; Ch. 7, §7.7.3, p. 141" }
  ]
  theorems := [
    Cslib.SamplingTheorem.hasSum_baseband_mul_sinc,
    Cslib.SamplingTheorem.tendsto_integral_sub_sum_baseband_sq,
    Cslib.SamplingTheorem.hasSum_norm_baseband_sq,
    Cslib.SamplingTheorem.hasSum_baseband_mul_conj
  ]
  corollaries := [
    Cslib.SamplingTheorem.baseband_eq_convolution
  ]
  review := .recorded
  scope := "The real signal x is the inverse Fourier transform of a square-integrable spectrum \
    that vanishes at almost every frequency f with | |f| - f0 | > W/2, where f0 is the carrier \
    frequency. Its baseband representation is the part of x at positive frequencies, with \
    every frequency lowered by f0. The four theorems are parts (i) to (iv) of the source's \
    theorem: x at every time, x in energy, the energy of x, and the inner product of two such \
    signals, from the samples of the baseband representation at the multiples of T. The source \
    has T = 1/W and 0 < W/2 < f0; here T is any real number with W <= 1/T, and f0 is any real \
    number. All sums converge unconditionally. The corollary is the source's (9.2), Theorem \
    7.7.12 (vi): the baseband representation is the output of an ideal low-pass filter with a \
    cutoff frequency from W/2 to 2 f0 - W/2, applied to x with every frequency lowered by f0; \
    such a cutoff exists only if W/2 <= f0, and x need not be real there. The equivalence of \
    the source's definition of a passband signal with the one used here is not proved. Noise, \
    quantization and filters that are not ideal are not included."
