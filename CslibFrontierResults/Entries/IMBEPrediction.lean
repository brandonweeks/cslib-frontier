/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Prediction

/-!
# The prediction in the IMBE speech coder
-/

register_result "imbe-prediction-recovery" where
  title := "The Project 25 IMBE decoder recovers from errors in the spectral amplitudes"
  topic := "signal processing"
  original := true
  sources := [
    { paper := TIA102BABA,
      theorem := "Equations (52) to (57) and (75) to (79) (definitions)",
      locator := "Section 6.3, pp. 26-27; Section 6.4.2, p. 35" }
  ]
  theorems := [
    Cslib.IMBE.abs_logAmplitudes_sub_le
  ]
  corollaries := [
    Cslib.IMBE.addPrediction_sub
  ]
  review := .recorded
  scope := "The prediction of the logarithms of the spectral amplitudes of a frame from those of \
    the previous frame. The definitions are those of the standard, which does not state the \
    results. The theorem compares two decoders that start with logarithms that differ by at \
    most e and then receive the same prediction residuals. After t frames their logarithms \
    differ by at most 2 e times 0.7 to the power t. The number of harmonics may change in every \
    frame, but it is the same for both decoders, also in the first frame. The corollary says \
    that the error of a decoded logarithm is the error of its residual in the same frame, so \
    the errors of quantization do not add up. The logarithms are real numbers. The repetition \
    of frames with too many errors, the enhancement of the amplitudes and the coding of the \
    residuals are not included."
