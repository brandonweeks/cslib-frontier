/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.DigitalTuner

/-!
# Digital filtering and tuning of sampled signals
-/

register_result "digital-filtering-of-sampled-signals" where
  title := "Digital filtering and tuning of a sampled continuous-time signal"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Discrete-time LTI processing of continuous-time signals, and impulse invariance",
      locator := "Ch. 4, §4.4.1, (4.36)-(4.38), p. 168, and the remark on aliasing, p. 169; \
        §4.4.2, (4.49), (4.54) and (4.55), pp. 173-174" }
  ]
  theorems := [
    Cslib.DiscreteTime.convolution_sample_fourierInv,
    Cslib.DiscreteTime.dtft_sample_of_bandLimited
  ]
  corollaries := [
    Cslib.DiscreteTime.summable_sample_of_bandLimited,
    Cslib.DiscreteTime.norm_decimate_convolution_sample_sub_le,
    Cslib.DiscreteTime.decimate_convolution_sample_eq
  ]
  scope := "The signal is the inverse Fourier transform of an integrable spectrum X, T is the \
    sampling period, frequencies are in cycles per unit time, and H is the discrete-time Fourier \
    transform of a summable impulse response. Filtering the samples gives the samples of the \
    signal with spectrum H(T f) X(f). The source assumes a band-limited input, or a filter that \
    removes the aliased components, and states the result for the output rebuilt by an ideal \
    low-pass filter; here no band limit is assumed, the result is about the samples, and the \
    reconstruction is not included. For a continuous integrable impulse response g whose \
    transform vanishes above 1/(2T), the samples T g(n T) are summable and their transform at \
    T f is the transform of g at f for |f| < 1/(2T); the ideal low-pass filter of the source's \
    Example 4.5, whose impulse response is not integrable, is not covered. The two corollaries on \
    tuning are not in the cited sections: lowering all frequencies by f0, filtering digitally and \
    keeping every Mth sample differs from lowering, filtering with an integrable analogue impulse \
    response and sampling with period M T by at most the integral of |H(T f) - G(f)| |X(f + f0)|, \
    so the two agree when the responses agree at almost every frequency that the shifted signal \
    contains. Noise, quantization and filter design are not included."
