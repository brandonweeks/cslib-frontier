/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.MatchedFilter

/-!
# Matched filters and orthonormal pulses
-/

register_result "matched-filter-orthonormal-pulses" where
  title := "Orthonormal pulses, zero intersymbol interference and the matched filter"
  topic := "information theory"
  sources := [
    { paper := Gallager2006,
      theorem := "Theorem 6.3.2 (Orthonormal shifts): the shifts of a pulse by the multiples of T \
        are orthonormal iff the squared magnitude of its spectrum satisfies the Nyquist criterion",
      locator := "Ch. 6, §6.3.2, Theorem 6.3.2, pp. 178-179" },
    { paper := ProakisSalehi2008,
      theorem := "The matched filter maximizes the signal-to-noise ratio at its output; the \
        square root raised cosine filters",
      locator := "Ch. 4, §4.2-2, (4.2-50)-(4.2-55), pp. 179-181; Ch. 9, §9.2-1, \
        (9.2-28)-(9.2-29), pp. 608-609" }
  ]
  theorems := [
    Cslib.Nyquist.orthonormal_delay_iff_isNyquistPulse,
    Cslib.Nyquist.orthonormal_delay_iff,
    Cslib.Nyquist.outputSNR_le,
    Cslib.Nyquist.outputSNR_eq_iff,
    Cslib.Nyquist.orthonormal_delay_sqrt_raisedCosine
  ]
  scope := "For a complex square-integrable pulse and its L2 Fourier transform. The delays by the \
    multiples of T are orthonormal iff the pulse followed by its matched filter has zero \
    intersymbol interference from any sampling time t, and, for T > 0, iff the copies of the \
    squared magnitude of the spectrum shifted by the multiples of 1/T add up to T at almost every \
    frequency (Gallager states this sum as a limit in the mean on one period). The \
    signal-to-noise ratio is defined by (4.2-51)-(4.2-53): the noise power is N0/2 times the \
    energy of the filter's frequency response, and no noise process is constructed. For N0 > 0 it \
    is at most 2E/N0 for every square-integrable filter and signal, with equality, for a nonzero \
    signal, iff the filter is almost everywhere a nonzero multiple of the matched filter. The \
    square root raised cosine pulse has orthonormal delays for every roll-off factor in [0, 1]; \
    the nominal delay t0 of (9.2-29) is not included."
