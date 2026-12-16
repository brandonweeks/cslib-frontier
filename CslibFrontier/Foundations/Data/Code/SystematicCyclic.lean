/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
public import Mathlib.Algebra.CharP.Two

/-!
# Systematic cyclic encoding by a feedback shift register

Words use increasing coefficient order. The register reads the message from its highest
coefficient down and uses the low coefficients of a monic generator as taps. In characteristic
two, adding the feedback multiple of the generator cancels the leading coefficient.

* `step_rev` describes one update in descending register order.
* `step_eq_modByMonic` proves the one-symbol update for an arbitrary register state.
* `parity_eq_modByMonic` computes the remainder of the message shifted by the register width.
* `encode_mem_cyclicCodeOfGen` and `encode_systematic` give code membership and message recovery
  for any output length large enough to hold the parity and message.
* `encodeTransmission_eq` identifies the polynomial encoder in descending coefficient order
  with the same register fed from left to right.
* `ofFn_encodeTransmission` assembles the full word from the prefix, message and final register.

The extra high coordinates are zero, allowing shortened codes in a fixed ambient length.
-/

public section

namespace Cslib.Code.SystematicCyclic

open Polynomial BerlekampMasseyBCHForney

variable {F : Type*} {r k n : ℕ}

/-- Shift the register up one place and add the feedback times the generator taps. -/
@[expose] def step [Semiring F] (taps state : Fin r → F) (a : F) : Fin r → F :=
  fun i =>
    let feedback := a + state ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩
    (if h : 0 < i.val then state ⟨i.val - 1, by omega⟩ else 0) + feedback * taps i

/-- With the highest stage first, each position takes the next stage (zero at the end)
and adds its feedback term. The first stage supplies the feedback. -/
theorem step_rev [Semiring F] (taps state : Fin r → F) (a : F) (i : Fin r) :
    step taps state a i.rev =
      (if h : i.val + 1 < r then state (Fin.rev ⟨i.val + 1, h⟩) else 0) +
        (a + state (Fin.rev ⟨0, Nat.zero_lt_of_lt i.isLt⟩)) * taps i.rev := by
  simp only [step, Fin.val_rev, Nat.sub_pos_iff_lt]
  split <;> rfl

/-- The final register, starting from zero and processing the highest coefficient first. -/
@[expose] def parity [Semiring F] (taps : Fin r → F) (m : Fin k → F) : Fin r → F :=
  (List.ofFn m).reverse.foldl (step taps) 0

/-- Place parity first, followed by the message and any high zero padding. -/
@[expose] def encode [Semiring F] (n : ℕ) (taps : Fin r → F) (m : Fin k → F) : Fin n → F :=
  fun i => if h : i.val < r then parity taps m ⟨i.val, h⟩
    else if h' : i.val - r < k then m ⟨i.val - r, h'⟩ else 0

/-- The low coordinates contain the final register in coefficient order. -/
theorem encode_parity [Semiring F] (taps : Fin r → F) (m : Fin k → F)
    (fits : r ≤ n) (i : Fin r) : encode n taps m (Fin.castLE fits i) = parity taps m i := by
  simp [encode]

/-- The message starts immediately above the parity coordinates. -/
theorem encode_systematic [Semiring F] (taps : Fin r → F) (m : Fin k → F)
    (fits : k + r ≤ n) (i : Fin k) : encode n taps m ⟨i.val + r, by omega⟩ = m i := by
  simp [encode]

/-- Shortening leaves all coordinates above the message zero. -/
theorem encode_zero_of_le [Semiring F] (taps : Fin r → F) (m : Fin k → F)
    (i : Fin n) (hi : k + r ≤ i.val) : encode n taps m i = 0 := by
  rw [encode, dite_eq_right (by omega), dite_eq_right (by omega)]

/-- When a message is supplied highest coefficient first, a single left-to-right
fold produces the trailing parity symbols in descending register order. -/
theorem encode_rev_parity [Semiring F] (taps : Fin r → F) (m : Fin k → F)
    (hr : r ≤ n) (i : Fin r) :
    encode n taps (m ∘ Fin.rev) (⟨n - r + i.val, by omega⟩ : Fin n).rev =
      (List.ofFn m).foldl (step taps) 0 i.rev := by
  have order : (List.ofFn (m ∘ Fin.rev)).reverse = List.ofFn m := by
    apply List.ext_getElem (by simp)
    intro j _ hj
    simp only [List.length_ofFn] at hj
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, Function.comp_apply]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  have pos : (⟨n - r + i.val, by omega⟩ : Fin n).rev = Fin.castLE hr i.rev := by
    ext
    simp only [Fin.val_rev, Fin.val_castLE]
    omega
  rw [pos, encode_parity, parity, order]

/-- In descending coefficient order the systematic block follows the known leading zeros. -/
theorem encode_rev_systematic [Semiring F] (taps : Fin r → F) (m : Fin k → F)
    (fits : k + r ≤ n) (i : Fin k) :
    encode n taps (m ∘ Fin.rev) (⟨n - (k + r) + i.val, by omega⟩ : Fin n).rev = m i := by
  have pos : (⟨n - (k + r) + i.val, by omega⟩ : Fin n).rev =
      (⟨i.rev.val + r, by omega⟩ : Fin n) := by
    ext
    simp only [Fin.val_rev]
    omega
  rw [pos, encode_systematic _ _ fits i.rev, Function.comp_apply, Fin.rev_rev]

private theorem wordToPolyF_succ [Semiring F] (m : Fin (k + 1) → F) :
    wordToPolyF m = C (m 0) + wordToPolyF (fun i : Fin k => m i.succ) * X := by
  rw [wordToPolyF, Fin.sum_univ_succ, wordToPolyF, Finset.sum_mul]
  simp only [Fin.val_zero, monomial_zero_left, Fin.val_succ, monomial_mul_X]

variable [Field F] [CharP F 2] {g : F[X]}

/-- A register step reduces the shifted state plus the new symbol at degree `r` modulo `g`. -/
theorem step_eq_modByMonic (hg : g.Monic) (hd : g.degree = r) (state : Fin r → F) (a : F) :
    wordToPolyF (step (fun i : Fin r => g.coeff i) state a) =
      (wordToPolyF state * X + C a * X ^ r) %ₘ g := by
  let p := wordToPolyF state * X + C a * X ^ r
  let next := step (fun i : Fin r => g.coeff i) state a
  have cancel : wordToPolyF next = p - C (p.coeff r) * g := by
    ext i
    rw [wordToPolyF_coeff, coeff_sub, coeff_C_mul]
    rcases lt_trichotomy i r with h | rfl | h
    · rw [dite_eq_left h, CharTwo.sub_eq_add]
      have hr : r = r - 1 + 1 := by omega
      have top : (wordToPolyF state * X).coeff r = state ⟨r - 1, by omega⟩ := by
        conv_lhs => arg 2; rw [hr]
        rw [coeff_mul_X, wordToPolyF_coeff, dite_eq_left (by omega)]
      simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, ite_eq_right h.ne, mul_zero, add_zero,
        top, ite_true, mul_one, next, step]
      rw [add_comm _ a]
      cases i with
      | zero => simp
      | succ j => simp [coeff_mul_X, wordToPolyF_coeff, show j < r by omega]
    · have lead : g.coeff i = 1 := natDegree_eq_of_degree_eq_some hd ▸ hg.coeff_natDegree
      rw [dite_eq_right (lt_irrefl _), lead, mul_one, sub_self]
    · have high : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt
        ((natDegree_eq_of_degree_eq_some hd).trans_lt h)
      rw [dite_eq_right h.not_gt, high, mul_zero, sub_zero]
      obtain _ | j := i
      · omega
      simp [p, coeff_mul_X, wordToPolyF_coeff, show ¬j < r by omega, h.ne']
  have small : (wordToPolyF next).degree < g.degree := by
    rw [hd, degree_lt_iff_coeff_zero]
    intro i hi
    rw [wordToPolyF_coeff, dite_eq_right hi.not_gt]
  rw [← (modByMonic_eq_self_iff hg).mpr small]
  apply modByMonic_eq_of_dvd_sub hg
  rw [cancel, sub_right_comm, sub_self, zero_sub]
  exact dvd_neg.mpr (dvd_mul_left _ _)

/-- The register computes the remainder of the message shifted past the parity positions. -/
theorem parity_eq_modByMonic (hg : g.Monic) (hd : g.degree = r) (m : Fin k → F) :
    wordToPolyF (parity (fun i : Fin r => g.coeff i) m) = wordToPolyF m * X ^ r %ₘ g := by
  induction k with
  | zero => simp [parity, wordToPolyF]
  | succ k ih =>
    rw [parity, List.ofFn_succ, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, step_eq_modByMonic hg hd]
    let tail : Fin k → F := fun i => m i.succ
    rw [← parity, ih tail, wordToPolyF_succ m, add_mul, add_comm, mul_right_comm _ X]
    apply modByMonic_eq_of_dvd_sub hg
    rw [add_sub_add_left_eq_sub, ← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) _

/-- Systematic polynomial encoding with `r` parity symbols in the low coefficients. -/
@[expose] noncomputable def encodePoly (g : F[X]) (r : ℕ) (m : Fin k → F) : F[X] :=
  wordToPolyF m * X ^ r - wordToPolyF m * X ^ r %ₘ g

/-- Send the highest coefficient first in a length-`n` cyclic word. When `k + r ≤ n` this
gives a zero prefix, then the message in its original order, then the parity symbols. -/
@[expose] noncomputable def encodeTransmission (n : ℕ) (g : F[X]) (r : ℕ)
    (m : Fin k → F) : Fin n → F :=
  polyToWordF n (encodePoly g r (m ∘ Fin.rev)) ∘ Fin.rev

/-- The register encoder agrees with systematic polynomial encoding, including zero padding. -/
theorem wordToPolyF_encode (hg : g.Monic) (hd : g.degree = r) (m : Fin k → F)
    (fits : k + r ≤ n) :
    wordToPolyF (encode n (fun i : Fin r => g.coeff i) m) = encodePoly g r m := by
  rw [encodePoly, ← parity_eq_modByMonic hg hd, CharTwo.sub_eq_add]
  ext i
  rw [wordToPolyF_coeff, coeff_add, coeff_mul_X_pow', wordToPolyF_coeff, wordToPolyF_coeff]
  by_cases hi : i < r
  · rw [dite_eq_left (show i < n by omega), ite_eq_right hi.not_ge, zero_add, dite_eq_left hi]
    rw [encode, dite_eq_left hi]
  rw [ite_eq_left (le_of_not_gt hi), dite_eq_right hi, add_zero]
  by_cases hin : i < n
  · rw [dite_eq_left hin]
    rw [encode, dite_eq_right hi]
  rw [dite_eq_right hin, dite_eq_right (by omega)]

/-- Every encoded word of sufficient length is divisible by its monic generator. -/
theorem encode_mem_cyclicCodeOfGen (hg : g.Monic) (hd : g.degree = r) (m : Fin k → F)
    (fits : k + r ≤ n) :
    encode n (fun i : Fin r => g.coeff i) m ∈ cyclicCodeOfGen n g := by
  rw [mem_cyclicCodeOfGen_iff, wordToPolyF_encode hg hd m fits, encodePoly, dvd_sub_comm]
  exact dvd_modByMonic_sub _ _

/-- Reading the encoded polynomial back as coefficients yields the register word.
The length bound prevents reduction modulo `X ^ n - 1` from wrapping the message. -/
theorem polyToWordF_encodePoly (hg : g.Monic) (hd : g.degree = r) (m : Fin k → F)
    (fits : k + r ≤ n) :
    polyToWordF n (encodePoly g r m) = encode n (fun i : Fin r => g.coeff i) m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact funext fun i => Fin.elim0 i
  rw [← wordToPolyF_encode hg hd m fits, polyToWordF_wordToPolyF hn]

/-- In transmission order both the message and the output reverse coefficient order. -/
theorem encodeTransmission_eq (hg : g.Monic) (hd : g.degree = r) (m : Fin k → F)
    (fits : k + r ≤ n) :
    encodeTransmission n g r m = encode n (fun i : Fin r => g.coeff i) (m ∘ Fin.rev) ∘ Fin.rev := by
  rw [encodeTransmission, polyToWordF_encodePoly hg hd _ fits]

/-- The trailing parity is a single left-to-right fold, read highest stage first. -/
theorem encodeTransmission_parity (hg : g.Monic) (hd : g.degree = r) (m : Fin k → F)
    (fits : k + r ≤ n) (i : Fin r) :
    encodeTransmission n g r m ⟨n - r + i.val, by omega⟩ =
      (List.ofFn m).foldl (step (fun j : Fin r => g.coeff j)) 0 i.rev := by
  rw [encodeTransmission_eq hg hd m fits]
  exact encode_rev_parity _ m (by omega) i

/-- Shortening by deleting a prefix omits only known zeros. -/
theorem encodeTransmission_zero (hg : g.Monic) (hd : g.degree = r) (m : Fin k → F)
    (fits : k + r ≤ n) (i : Fin n) (hi : i.val < n - (k + r)) :
    encodeTransmission n g r m i = 0 := by
  rw [encodeTransmission_eq hg hd m fits]
  exact encode_zero_of_le _ _ i.rev (by rw [Fin.val_rev]; omega)

/-- The message follows the zero prefix without reordering. -/
theorem encodeTransmission_systematic (hg : g.Monic) (hd : g.degree = r) (m : Fin k → F)
    (fits : k + r ≤ n) (i : Fin k) :
    encodeTransmission n g r m ⟨n - (k + r) + i.val, by omega⟩ = m i := by
  rw [encodeTransmission_eq hg hd m fits]
  exact encode_rev_systematic _ m fits i

/-- Extracting the systematic positions recovers the message even after shortening. -/
theorem encodeTransmission_injective (hg : g.Monic) (hd : g.degree = r) (fits : k + r ≤ n) :
    Function.Injective (encodeTransmission (k := k) n g r) :=
  Function.LeftInverse.injective (g := fun c i => c ⟨n - (k + r) + i.val, by omega⟩)
    (fun m => funext (encodeTransmission_systematic hg hd m fits))

/-- The transmitted list consists of the known zero prefix, the message in input order
and the final register from highest to lowest stage. Padding does not enter the fold. -/
theorem ofFn_encodeTransmission (hg : g.Monic) (hd : g.degree = r) (m : Fin k → F)
    (fits : k + r ≤ n) :
    List.ofFn (encodeTransmission n g r m) =
      List.replicate (n - (k + r)) 0 ++ List.ofFn m ++
        List.ofFn ((List.ofFn m).foldl (step (fun i : Fin r => g.coeff i)) 0 ∘ Fin.rev) := by
  refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
  simp only [List.length_ofFn] at hi
  simp only [List.getElem_append, List.length_append, List.length_replicate, List.length_ofFn,
    List.getElem_ofFn, Function.comp_apply]
  split
  · split
    · rw [List.getElem_replicate, encodeTransmission_zero hg hd m fits _ (by dsimp; omega)]
    · rw [← encodeTransmission_systematic hg hd m fits]
      congr 1
      exact Fin.ext (by dsimp; omega)
  · rw [← encodeTransmission_parity hg hd m fits]
    congr 1
    exact Fin.ext (by dsimp; omega)

end Cslib.Code.SystematicCyclic
