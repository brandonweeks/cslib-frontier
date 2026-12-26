/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Init

import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The bit allocation of the IMBE speech coder

The Project 25 full-rate vocoder codes a frame of speech in 88 bits. The number `L` of spectral
amplitudes changes from frame to frame, between 9 and 56, and with it the number of bits for each
quantized coefficient. This module has the tables of the standard for the spectral amplitudes.

## Main definitions

* `Cslib.IMBE.bandCount`: the number of voicing decisions, equations (34) and (48).
* `Cslib.IMBE.blockLength`: the lengths of the six blocks of amplitudes, Annex J.
* `Cslib.IMBE.gainBits`, `Cslib.IMBE.higherBits`: the bits for each coefficient, Annexes F and G.
* `Cslib.IMBE.gainBit`, `Cslib.IMBE.higherBit`, `Cslib.IMBE.gainStep`, `Cslib.IMBE.higherStep`: the
  bits and the step size of one coefficient.
* `Cslib.IMBE.gainLevels`, `Cslib.IMBE.stepFactor`, `Cslib.IMBE.gainSpread`,
  `Cslib.IMBE.higherSpread`: the levels and step sizes, Annexes E and F and Tables 3 and 4.

## Main results

* `Cslib.IMBE.amplitude_bits`: the amplitudes of every frame use exactly `79 - K` bits, as in
  Table 1, where `K` is the number of voicing decisions.
* `Cslib.IMBE.eq_blockLength_iff`: the block lengths are the only solution of equations (58) and
  (59).

## References

* [TIA, *Project 25 Vocoder Description*, ANSI/TIA-102.BABA][TIA102BABA], Section 5.2 (p. 18),
  Sections 6.1 and 6.3 (pp. 23-32), Annexes E, F and G (pp. 70-93), Annex J (p. 97) and the example
  in Section 10 (pp. 51-53). Equation (64) does not agree with the order of the coefficients in
  Section 6.3.2 and Annex G, as explained at `higherIndex`.
-/

@[expose] public section

open Finset

namespace Cslib.IMBE

/-- The number `K` of voicing decisions in a frame with `L` amplitudes, equations (34)
and (48). -/
def bandCount (L : ℕ) : ℕ := if L ≤ 36 then (L + 2) / 3 else 12

/-- The lengths of the six blocks of amplitudes. The standard has a table, Annex J. This formula was
compared with all its rows outside Lean. -/
def blockLength (L : ℕ) (i : Fin 6) : ℕ := (L + i) / 6

/-- Equation (58): the blocks contain all the amplitudes. This is Hermite's identity. -/
theorem sum_blockLength (L : ℕ) : ∑ i, blockLength L i = L := by
  have h := Int.sum_range_add_ediv (L : ℤ) (n := 6) (by norm_num)
  change ∑ i : Fin 6, (L + i) / 6 = L
  rw [Fin.sum_univ_eq_sum_range (fun i => (L + i) / 6) 6]
  exact_mod_cast h

/-- The lengths are the only solution of equations (58) and (59): they do not decrease, they are
between `L / 6` rounded down and `L / 6` rounded up, and their sum is `L`. -/
theorem eq_blockLength_iff {L : ℕ} {J : Fin 6 → ℕ} :
    J = blockLength L ↔
      ∑ i, J i = L ∧ Monotone J ∧ L / 6 ≤ J 0 ∧ J 5 ≤ (L + 5) / 6 := by
  constructor
  · rintro rfl
    refine ⟨sum_blockLength L, fun i j h => ?_, le_rfl, le_rfl⟩
    exact Nat.div_le_div_right (Nat.add_le_add_left h L)
  rintro ⟨hsum, hmono, hlo, hhi⟩
  rw [Fin.sum_univ_six] at hsum
  have h0 := hmono (show (0 : Fin 6) ≤ 1 by decide)
  have h1 := hmono (show (1 : Fin 6) ≤ 2 by decide)
  have h2 := hmono (show (2 : Fin 6) ≤ 3 by decide)
  have h3 := hmono (show (3 : Fin 6) ≤ 4 by decide)
  have h4 := hmono (show (4 : Fin 6) ≤ 5 by decide)
  funext i
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ L = 6 * q + r :=
    ⟨L / 6, L % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod L 6).symm⟩
  fin_cases i <;> simp only [blockLength, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    interval_cases r <;> omega

/-- The bits for the elements 2 to 6 of the transformed gain vector, Annex F. The first row is for 9
amplitudes. -/
def gainBitsTable : List (List ℕ) :=
  [[10, 9, 9, 9, 9], [9, 9, 8, 8, 8], [8, 8, 8, 7, 7], [8, 7, 7, 7, 7], [7, 7, 7, 6, 6],
  [7, 6, 6, 6, 6], [7, 6, 6, 6, 5], [6, 6, 6, 5, 5], [6, 6, 5, 5, 5], [6, 5, 5, 5, 5],
  [6, 5, 5, 4, 4], [6, 5, 5, 4, 4], [5, 5, 5, 4, 4], [5, 5, 4, 4, 4], [5, 4, 4, 4, 4],
  [5, 4, 4, 4, 4], [5, 4, 4, 4, 3], [5, 4, 4, 3, 3], [5, 4, 4, 3, 3], [4, 4, 4, 3, 3],
  [4, 4, 4, 3, 3], [4, 4, 4, 3, 3], [4, 4, 3, 3, 3], [4, 4, 3, 3, 3], [4, 3, 3, 3, 3],
  [4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [4, 3, 3, 3, 2], [4, 3, 3, 3, 2],
  [4, 3, 3, 3, 2], [4, 3, 3, 3, 2], [4, 3, 3, 2, 2], [4, 3, 3, 2, 2], [4, 3, 3, 2, 2],
  [4, 3, 3, 2, 2], [4, 3, 3, 2, 2], [3, 3, 3, 2, 2], [3, 3, 3, 2, 2], [3, 3, 3, 2, 2],
  [3, 3, 3, 2, 2], [3, 3, 3, 2, 2], [3, 3, 3, 2, 2], [3, 3, 2, 2, 2], [3, 3, 2, 2, 2],
  [3, 3, 2, 2, 2], [3, 3, 2, 2, 2], [3, 3, 2, 2, 2]]

/-- The bits for the higher order coefficients in the order of transmission, Annex G. The first row
is for 9 amplitudes. -/
def higherBitsTable : List (List ℕ) :=
  [[9, 8, 7],
  [9, 7, 6, 5],
  [9, 7, 6, 5, 4],
  [8, 7, 6, 5, 4, 3],
  [7, 7, 6, 5, 4, 3, 3],
  [7, 7, 5, 4, 4, 3, 4, 3],
  [6, 7, 5, 4, 4, 3, 3, 3, 3],
  [6, 6, 5, 4, 4, 3, 3, 3, 3, 2],
  [5, 5, 5, 4, 4, 4, 3, 3, 2, 3, 2],
  [5, 4, 5, 5, 4, 3, 3, 3, 3, 2, 2, 2],
  [5, 4, 5, 4, 4, 3, 3, 3, 3, 2, 3, 2, 1],
  [5, 4, 5, 4, 4, 3, 3, 2, 3, 2, 1, 3, 2, 1],
  [4, 4, 5, 4, 4, 3, 3, 2, 2, 3, 2, 1, 3, 2, 1],
  [4, 4, 4, 4, 4, 3, 2, 3, 2, 2, 3, 2, 1, 2, 2, 1],
  [4, 3, 4, 4, 3, 4, 3, 2, 3, 2, 2, 2, 2, 1, 2, 2, 1],
  [4, 3, 3, 4, 3, 3, 3, 3, 2, 3, 2, 1, 2, 2, 1, 2, 2, 1],
  [4, 3, 3, 4, 3, 3, 3, 3, 2, 3, 2, 1, 2, 2, 1, 2, 1, 1, 1],
  [4, 3, 3, 4, 3, 3, 3, 2, 2, 3, 2, 1, 2, 2, 1, 1, 2, 2, 1, 1],
  [4, 3, 2, 4, 3, 2, 3, 2, 2, 3, 2, 2, 1, 2, 2, 1, 1, 2, 2, 1, 1],
  [4, 3, 2, 4, 3, 2, 3, 2, 2, 2, 3, 2, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1],
  [3, 3, 2, 4, 3, 2, 2, 3, 2, 2, 2, 3, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1],
  [3, 3, 2, 2, 3, 3, 2, 2, 3, 2, 2, 1, 3, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1],
  [3, 3, 2, 2, 3, 3, 2, 2, 3, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1],
  [3, 3, 2, 2, 3, 3, 2, 2, 3, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 0],
  [3, 3, 2, 2, 3, 3, 2, 2, 3, 2, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1],
  [3, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 0],
  [3, 2, 2, 2, 3, 2, 2, 2, 2, 3, 2, 1, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1, 0, 2, 1, 1, 1, 0],
  [3, 2, 2, 2, 1, 3, 2, 2, 2, 1, 3, 2, 1, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1, 0, 2, 1, 1, 1, 0],
  [3, 2, 2, 2, 1, 3, 2, 2, 2, 2, 3, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0],
  [3, 2, 2, 2, 1, 3, 2, 2, 2, 1, 3, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0],
  [3, 2, 2, 2, 1, 3, 2, 2, 2, 1, 3, 2, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0, 2, 1, 1, 1,
    0, 0],
  [3, 2, 2, 2, 1, 3, 2, 2, 1, 1, 3, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0, 2, 1, 1,
    1, 0, 0],
  [3, 2, 2, 1, 1, 3, 2, 2, 2, 1, 1, 3, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0, 2, 1,
    1, 1, 0, 0],
  [3, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 1, 1, 1, 0, 0, 2,
    1, 1, 1, 0, 0],
  [3, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 2, 1, 1, 1, 0, 0, 2,
    1, 1, 1, 1, 0, 0],
  [3, 2, 2, 1, 1, 1, 3, 2, 2, 2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0, 0,
    2, 1, 1, 1, 1, 0, 0],
  [3, 2, 2, 1, 1, 1, 3, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 2, 1, 1, 1, 1, 0,
    0, 2, 1, 1, 1, 1, 0, 0],
  [3, 2, 2, 1, 1, 1, 3, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 2, 1, 1, 1, 1,
    0, 0, 2, 1, 1, 1, 1, 0, 0],
  [3, 2, 2, 1, 1, 1, 3, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 2, 1, 1, 1,
    1, 0, 0, 2, 1, 1, 1, 0, 0, 0],
  [3, 2, 2, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 2, 1, 1,
    1, 0, 0, 0, 2, 1, 1, 1, 0, 0, 0],
  [3, 2, 2, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0, 2, 1, 1,
    1, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0, 0],
  [3, 2, 2, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0, 2, 1, 1,
    1, 1, 0, 0, 0, 2, 1, 1, 1, 0, 0, 0, 0],
  [3, 2, 2, 1, 1, 1, 1, 3, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0, 0, 2, 1,
    1, 1, 1, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0, 0],
  [3, 2, 1, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0, 0, 2,
    1, 1, 1, 1, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0, 0],
  [3, 2, 1, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0, 0,
    2, 1, 1, 1, 1, 0, 0, 0, 2, 1, 1, 1, 0, 0, 0, 0],
  [3, 2, 2, 1, 1, 1, 1, 0, 3, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0,
    0, 2, 1, 1, 1, 1, 0, 0, 0, 2, 1, 1, 1, 0, 0, 0, 0],
  [3, 2, 2, 1, 1, 1, 1, 0, 3, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0,
    0, 2, 1, 1, 1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0, 0, 0],
  [3, 2, 2, 1, 1, 1, 1, 0, 3, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0,
    0, 2, 1, 1, 1, 1, 0, 0, 0, 0, 2, 1, 1, 1, 0, 0, 0, 0, 0]]

/-- The bits for the elements 2 to 6 of the transformed gain vector of a frame. There are none
unless `L` is between 9 and 56, the range of the standard. -/
def gainBits (L : ℕ) : List ℕ := if 9 ≤ L then gainBitsTable.getD (L - 9) [] else []

/-- The bits for the higher order coefficients of a frame, in the order of transmission. There are
none unless `L` is between 9 and 56, the range of the standard. -/
def higherBits (L : ℕ) : List ℕ := if 9 ≤ L then higherBitsTable.getD (L - 9) [] else []

/-- The 64 levels of the quantizer of the first element of the transformed gain vector, Annex E. -/
def gainLevels : List ℚ :=
  [-2.842205, -2.694235, -2.558260, -2.382850, -2.221042, -2.095574, -1.980845, -1.836058,
  -1.645556, -1.417658, -1.261301, -1.125631, -0.958207, -0.781591, -0.555837, -0.346976,
  -0.147249, 0.027755, 0.211495, 0.388380, 0.552873, 0.737223, 0.932197, 1.139032, 1.320955,
  1.483433, 1.648297, 1.801447, 1.942731, 2.118613, 2.321486, 2.504443, 2.653909, 2.780654,
  2.925355, 3.076390, 3.220825, 3.402869, 3.585096, 3.784606, 3.955521, 4.155636, 4.314009,
  4.444150, 4.577542, 4.735552, 4.909493, 5.085264, 5.254767, 5.411894, 5.568094, 5.738523,
  5.919215, 6.087701, 6.280685, 6.464201, 6.647736, 6.834672, 7.022583, 7.211777, 7.471016,
  7.738948, 8.124863, 8.695827]

/-- The step size of a quantizer with 1 to 10 bits, as a multiple of the standard deviation of the
coefficient, Table 3. It is zero for other numbers of bits. -/
def stepFactor (B : ℕ) : ℚ :=
  [0, 1.2, 0.85, 0.65, 0.40, 0.28, 0.15, 0.08, 0.04, 0.02, 0.01].getD B 0

/-- The factors of the step sizes for the elements 2 to 6 of the transformed gain vector. They are
not in the standard, which has Table 3 for the higher order coefficients only and prints the step
sizes of the gains in Annex F. They were inferred from the annex. Their products with `stepFactor`
were compared with all 240 printed step sizes outside Lean. The five of Table 6 are checked below.
-/
def gainSpread : List ℚ := [0.310, 0.201, 0.168, 0.145, 0.132]

/-- The standard deviations of the coefficients 2 to 10 of a block, Table 4. -/
def higherSpread : List ℚ := [0.307, 0.241, 0.207, 0.190, 0.179, 0.173, 0.165, 0.170, 0.170]

/-! ### The bits and steps of a coefficient -/

/-- The bits of the element `m` of the transformed gain vector, Annex F. It is zero for `m = 0`: the
first element has its own quantizer, with the levels `gainLevels`. -/
def gainBit (L : ℕ) (m : Fin 6) : ℕ := if m = 0 then 0 else (gainBits L).getD (m - 1) 0

/-- The step size of the element `m` of the transformed gain vector, Annex F. It is zero if the
element has no bits here. -/
def gainStep (L : ℕ) (m : Fin 6) : ℚ :=
  stepFactor (gainBit L m) * gainSpread.getD (m - 1) 0

/-- The place of a higher order coefficient in the order of transmission. Equation (64) is
`m = 6 + k + ∑ n < i, J n`, which counts the first coefficient of each block. The order in Section
6.3.2 and in Annex G does not, so that `m = 7 + k - i + ∑ n < i, J n`. This is `m - 8`, with `i`
and `k` from zero. Table 7 also follows this order. The first coefficient of a block,
`k = 0`, is not a higher order coefficient. The value for it has no meaning, and `higherBit` does
not use it. -/
def higherIndex (L : ℕ) (i : Fin 6) (k : Fin (blockLength L i)) : ℕ :=
  ∑ n with n < i, (blockLength L n - 1) + (k - 1)

/-- The index goes through the higher order coefficients in order, and each has one place. -/
private example : ∀ L ∈ List.range' 9 48, (List.finRange 6).flatMap (fun i =>
    ((List.finRange (blockLength L i)).filter fun k => k.val ≠ 0).map (higherIndex L i)) =
      List.range (L - 6) ∧
      (higherBits L).length = L - 6 := by decide +kernel

/-- The bits of the coefficient `k` of the block `i`, with `k` from zero, Annex G. It is zero for
`k = 0`: the first coefficient of a block is coded with the gains. -/
def higherBit (L : ℕ) (i : Fin 6) (k : Fin (blockLength L i)) : ℕ :=
  if (k : ℕ) = 0 then 0 else (higherBits L).getD (higherIndex L i k) 0

/-- The step size of the coefficient `k` of the block `i`, with `k` from zero, from Tables 3 and 4.
It is zero if the coefficient has no bits here. -/
def higherStep (L : ℕ) (i : Fin 6) (k : Fin (blockLength L i)) : ℚ :=
  stepFactor (higherBit L i k) * higherSpread.getD (k - 1) 0

/-- Table 6: the example with 16 amplitudes. -/
private example : (List.range 5).map (fun m => (gainBit 16 (Fin.ofNat 6 (m + 1)),
    gainStep 16 (Fin.ofNat 6 (m + 1)))) =
      [(6, 0.04650), (6, 0.03015), (6, 0.02520), (5, 0.04060), (5, 0.03696)] := by decide +kernel

/-- Table 7: the example with 16 amplitudes. -/
private example : (List.finRange 6).flatMap (fun i =>
    ((List.finRange (blockLength 16 i)).filter fun k => k.val ≠ 0).map fun k =>
      (higherBit 16 i k, higherStep 16 i k)) =
      [(6, 0.04605), (6, 0.04605), (5, 0.08596), (4, 0.09640), (4, 0.12280), (3, 0.15665),
        (3, 0.19955), (3, 0.15665), (3, 0.19955), (2, 0.20485)] := by decide +kernel

/-- The places of the higher order coefficients in a block: all but the first. -/
def higherIndices (L : ℕ) (i : Fin 6) : Finset (Fin (blockLength L i)) :=
  univ.filter fun k => (k : ℕ) ≠ 0

/-- **The bit budget** of Table 1. The first gain has 6 bits. With the other gains and the higher
order coefficients, the spectral amplitudes of every frame have exactly `79 - K` bits. -/
theorem amplitude_bits {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) :
    6 + (∑ m with m ≠ 0, gainBit L m) + (∑ i, ∑ k ∈ higherIndices L i, higherBit L i k) +
      bandCount L = 79 := by
  have : ∀ L ∈ List.range' 9 48, 6 + (∑ m with m ≠ 0, gainBit L m) +
      (∑ i, ∑ k ∈ higherIndices L i, higherBit L i k) + bandCount L = 79 := by decide +kernel
  exact this L (by simp; omega)

end Cslib.IMBE
