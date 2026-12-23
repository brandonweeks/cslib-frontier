/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.QuasiEigenfunction

/-!
# Filtering a modulated signal: the quasi-eigenfunction approximation
-/

register_result "quasi-eigenfunction-approximation" where
  title := "Error of the quasi-eigenfunction approximation for filtered AM-FM signals"
  topic := "signal processing"
  sources := [
    { paper := Havlicek1996,
      theorem := "Lemma 3.2 and Theorem 3.3: local and global bounds on the error of the \
        one-dimensional discrete quasi-eigenfunction approximation",
      locator := "§3.8.1, p. 99; Appendices D and E, pp. 328-332" }
  ]
  theorems := [
    Cslib.DiscreteTime.norm_convolution_modulated_sub_le,
    Cslib.DiscreteTime.norm_convolution_modulated_sub_le_of_integrable
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-63 (Claude Fable 5.2, authoring \
    fleet, not human review) checked both statements at 77bd014ecae7a699a89a677e58524c12e3fe6983 \
    on 2026-12-23, and that they are unchanged at 7c83fc1ec9e5a892e7fd3e2313cad374350705ab, \
    against Havlicek, AM-FM Image Models, 1996, printed pp. 97-100 and 328-332, in the PDF on \
    the author's site. Accepted deviations: frequency in cycles per sample, a complex envelope \
    that need not be bounded, its value at the sample for its supremum, and a local bound that \
    assumes only that the error sum is summable. See \
    https://github.com/cslib-community/cslib-frontier/pull/21562#issuecomment-8011069905"
  scope := "Signals are sampled at the integers from functions on the real line, a filter is the \
    convolution with its impulse response, and frequencies are in cycles per sample. The source \
    uses the angle 2 pi f. The input is an envelope times a unit complex exponential of the \
    phase, and its instantaneous frequency is the derivative of the phase. The theorems bound the \
    distance between the output at a sample and the input times the frequency response at the \
    instantaneous frequency. The first is Lemma 3.2: it assumes that the error sum is summable, \
    which the source's conditions imply. It corrects the source, which prints the integrals from \
    k - n to k without absolute values, also for negative delays n. With signed integrals the \
    printed bound can be negative and fail: for k = 0, the single tap g(-1) = 1, envelope \
    1 + arctan t and constant phase, the error is pi/4 and the printed bound is -pi/4. Here each \
    integral is over the interval between k - n and k. The second is Theorem 3.3, with the same \
    constant; it is not affected. In \
    both the envelope may be complex and need not be bounded, and its value at the sample \
    replaces its supremum. The source credits the bounds to Bovik et al. Its multidimensional \
    approximations are not included. Page numbers are those of the PDF on the author's site, a \
    2012 recompilation of the 1996 text."

register_result "quasi-eigenfunction-lipschitz-modulation" where
  title := "Error and phase error of filtered signals with Lipschitz envelope and frequency"
  topic := "signal processing"
  original := true
  sources := []
  theorems := [
    Cslib.DiscreteTime.norm_convolution_modulated_sub_le_of_lipschitz,
    Cslib.DiscreteTime.abs_arg_convolution_modulated_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-63 (Claude Fable 5.2, authoring \
    fleet, not human review) checked both statements at 77bd014ecae7a699a89a677e58524c12e3fe6983 \
    on 2026-12-23, and that they are unchanged at 7c83fc1ec9e5a892e7fd3e2313cad374350705ab. The \
    statements are original to this library and have no source to compare; the check covered \
    their hypotheses, constants and non-vacuity."
  scope := "Signals are sampled at the integers from functions on the real line, a filter is the \
    convolution with its impulse response, and frequencies are in cycles per sample. The error is \
    the distance between the output at a sample and the input times the frequency response at the \
    instantaneous frequency. The first theorem bounds it for Lipschitz envelope and frequency and \
    an impulse response with a summable second moment. The second deduces, for a signal of unit \
    envelope, a bound on the phase error, when the error bound is below the gain at the \
    instantaneous frequency. Havlicek's bounds for the same approximation, registered as \
    quasi-eigenfunction-approximation, assume an integrable second derivative of the phase in the \
    source, which excludes chirps; these theorems need no second derivative. No historical \
    novelty is claimed."
