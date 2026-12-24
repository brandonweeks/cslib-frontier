/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.MinimaxFilter

/-!
# The best filter at its worst frequency
-/

register_result "minimax-filter" where
  title := "The alternation theorem for filters with finitely many coefficients"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Alternation Theorem for type I filters",
      locator := "Ch. 7, §7.7, pp. 557-558, and §7.7.1, pp. 559-560, with (7.87)-(7.96), \
        pp. 554-556" }
  ]
  theorems := [
    Cslib.DiscreteTime.errorAlternates_iff_forall_maxFilterError_lt,
    Cslib.DiscreteTime.exists_errorAlternates
  ]
  corollaries := [
    Cslib.DiscreteTime.ErrorAlternates.apply_neg
  ]
  review := .recorded
  scope := "F is a compact set of frequencies between 0 and 1/2, in cycles per sample, with at \
    least L + 2 points. The desired real response D and the positive weight W are continuous on \
    F. A filter is a real sequence h that is 0 outside the times from -L to L. The first theorem \
    is the application of the Alternation Theorem to type I filters in the source: a filter is \
    the unique best one, for the maximum of W |D - H| on F, if and only if the weighted error \
    takes its greatest absolute value with alternating signs at L + 2 increasing frequencies. \
    The source asks for at least L + 2, which is the same. It states this for a lowpass filter \
    and compares symmetric filters only. Here the desired response is general, and all real \
    filters with coefficients at the same times are compared, symmetric or not. That part is not \
    in the source, nor is the corollary, that a filter with an alternating error is symmetric. \
    The source does not say that F must have L + 2 points. The second theorem is that a \
    symmetric filter with this property exists, which the source takes for granted. The filter \
    is centred at time 0, as in (7.87); the delay that makes it causal is not included. The \
    maximum number of alternations of a lowpass filter, filters of types II to IV, and the \
    Parks-McClellan algorithm are not included."
