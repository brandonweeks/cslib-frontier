/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.FiniteFilter
import CslibFrontier.Foundations.Analysis.Fourier.PassbandSampling

/-!
# The best filter with finitely many coefficients
-/

register_result "finite-filter" where
  title := "The best filter with finitely many coefficients"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Equations (7.85) and (7.86); Problem 7.25",
      locator := "Ch. 7, §7.7, p. 554; Problems, p. 590" }
  ]
  theorems := [
    Cslib.DiscreteTime.hasSum_norm_impulseResponse_sub_sq,
    Cslib.DiscreteTime.integral_norm_sub_dtft_truncation_le
  ]
  corollaries := [
    Cslib.DiscreteTime.norm_convolution_sub_le,
    Cslib.DiscreteTime.exists_norm_convolution_sub_eq,
    Cslib.SamplingTheorem.abs_filter_sub_sum_le
  ]
  review := .recorded
  scope := "The desired frequency response H is square integrable over one period, and its \
    impulse response is given by the inverse transform. The first theorem is part (a) of the \
    problem: the mean-square error of the response of absolutely summable coefficients g is the \
    energy of the difference between the impulse response and g. The source has finitely many \
    coefficients there. The problem has no printed answer; that truncation is the best choice is \
    stated at (7.85). The second is (7.85), or part (b): among the coefficients that vanish \
    outside a finite set of integers, the truncated impulse response has the least error. The \
    source has the set from 0 to M; here it is any finite set, and no other choice has the same \
    error. The corollaries are not in the source. The first two bound the change of an output \
    sample by the root of this error times the root of the input energy, and give an input for \
    which this is an equality. The third applies the same argument to a real passband signal \
    that is filtered by its complex samples: it bounds the error at every time by the energy of \
    the samples of the filter that are left out. Its bound is not claimed to be the best \
    possible. Other design criteria, such as the greatest error over frequency, are not \
    included, nor are rounding and noise."
