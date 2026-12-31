/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.HammingCode
public import CslibFrontier.Foundations.Data.Hamming

/-!
# Bounded-distance search and binary syndrome decoding

Algorithms 2.5.1–2.5.3 of [GuruswamiRudraSudan2025]. Search enumerates coordinate
replacements, allowing repeated candidates. The syndrome decoder uses one-based column
numbers, so syndrome zero leaves the input unchanged. No machine time bound is claimed.
-/

public section

namespace Cslib.Code

open Function Matrix

variable {n r : ℕ} {α : Type*}

/-- Enumerate the radius-`t` ball by at most `t` single-coordinate replacements. -/
def editBall (alphabet : List α) (x : Fin n → α) : ℕ → List (Fin n → α)
  | 0 => [x]
  | t + 1 => (editBall alphabet x t).flatMap fun y =>
      y :: (List.finRange n).flatMap fun i => alphabet.map fun a => update y i a

theorem mem_editBall_iff [DecidableEq α] {alphabet : List α} (ha : ∀ a, a ∈ alphabet)
    {x y : Fin n → α} {t : ℕ} : y ∈ editBall alphabet x t ↔ hammingDist x y ≤ t := by
  induction t generalizing y with
  | zero => simp [editBall, eq_comm]
  | succ t ih =>
    simp only [editBall, List.mem_flatMap, List.mem_cons, List.mem_finRange, true_and,
      List.mem_map, ha, ih]
    constructor
    · rintro ⟨z, hz, rfl | ⟨i, a, rfl⟩⟩
      · exact Nat.le_succ_of_le hz
      · refine (hammingDist_triangle x z _).trans (Nat.add_le_add hz ?_)
        by_cases h : z i = a
        · simp [← h]
        · exact (hammingDist_update_of_ne h).le
    · intro h
      obtain ⟨z, hz, hzy⟩ := exists_hammingDist_le_and_hammingDist_le (s := 1) h
      refine ⟨z, hz, ?_⟩
      by_cases hy : z = y
      · exact Or.inl hy.symm
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      exact Or.inr ⟨i, y i, update_eq_of_hammingDist_le_one hzy hi⟩

/-- Exact candidate count including duplicates. -/
theorem length_editBall (alphabet : List α) (x : Fin n → α) (t : ℕ) :
    (editBall alphabet x t).length = (n * alphabet.length + 1) ^ t := by
  induction t with
  | zero => simp [editBall]
  | succ t ih =>
    simp [editBall, List.length_flatMap, List.map_const', ih, pow_succ]

/-- Run a codeword-valued decoder on every edited input and retain the first output
within the enlarged radius. -/
def boostDecoder [DecidableEq α] {C : Set (Fin n → α)} (D : (Fin n → α) → C)
    (alphabet : List α) (e c : ℕ) (y : Fin n → α) : Option C :=
  ((editBall alphabet y c).map D).find? fun x => decide (hammingDist x.val y ≤ e + c)

/-- Corrected Exercise 2.27: the enlarged balls must still be disjoint. A decoder
for radius `e` alone does not imply this. -/
theorem boostDecoder_eq_some [DecidableEq α] {C : Set (Fin n → α)} {D : (Fin n → α) → C}
    {alphabet : List α} (ha : ∀ a, a ∈ alphabet) {e c : ℕ}
    (hd : 2 * ((e + c : ℕ) : ℕ∞) < minDist C)
    (hD : ∀ (x : C) y, hammingDist x.val y ≤ e → D y = x)
    (x : C) (y : Fin n → α) (h : hammingDist x.val y ≤ e + c) :
    boostDecoder D alphabet e c y = some x := by
  obtain ⟨z, hz, hy⟩ := exists_hammingDist_le_and_hammingDist_le h
  rw [hammingDist_comm] at hy
  have hx : x ∈ (editBall alphabet y c).map D :=
    List.mem_map.mpr ⟨z, (mem_editBall_iff ha).mpr hy, hD x z hz⟩
  unfold boostDecoder
  cases he : ((editBall alphabet y c).map D).find?
      (fun w => decide (hammingDist w.val y ≤ e + c)) with
  | none => exact False.elim (List.find?_eq_none.mp he x hx (by simp [h]))
  | some w =>
    have hw : hammingDist w.val y ≤ e + c := by simpa using List.find?_some he
    exact congrArg some (Subtype.ext
      (eq_of_hammingDist_le_of_two_mul_lt_minDist hd w.property x.property hw h))

private theorem find_codeword_iff [DecidableEq α] {C : Set (Fin n → α)}
    [inst : DecidablePred (· ∈ C)] {x y : Fin n → α} {t : ℕ} {l : List (Fin n → α)}
    (hl : ∀ z, z ∈ l ↔ hammingDist z y ≤ t) (hd : 2 * (t : ℕ∞) < minDist C) :
    l.find? (fun z => decide (z ∈ C)) = some x ↔ x ∈ C ∧ hammingDist x y ≤ t := by
  constructor
  · intro h
    exact ⟨by simpa using List.find?_some h, (hl x).mp (List.mem_of_find?_eq_some h)⟩
  · rintro ⟨hx, hxy⟩
    cases h : l.find? (fun z => decide (z ∈ C)) with
    | none => exact False.elim (List.find?_eq_none.mp h x ((hl x).mpr hxy) (by simp [hx]))
    | some z =>
      exact congrArg some (eq_of_hammingDist_le_of_two_mul_lt_minDist hd
        (by simpa using List.find?_some h) hx ((hl z).mp (List.mem_of_find?_eq_some h)) hxy)

variable {F : Type*} [Field F] [DecidableEq F]

/-- Search for a word passing all parity checks within the given radius. -/
def decodeBySearch (H : Matrix (Fin r) (Fin n) F) (alphabet : List F) (t : ℕ) (y : Fin n → F) :=
  (editBall alphabet y t).find? fun z => decide (z ∈ parityCheckCode H)

theorem decodeBySearch_eq_some_iff {H : Matrix (Fin r) (Fin n) F} {alphabet : List F}
    (ha : ∀ a, a ∈ alphabet) {t : ℕ}
    (hd : 2 * (t : ℕ∞) < minDist (parityCheckCode H : Set (Fin n → F))) (x y : Fin n → F) :
    decodeBySearch H alphabet t y = some x ↔ x ∈ parityCheckCode H ∧ hammingDist x y ≤ t := by
  refine find_codeword_iff (x := x)
    (inst := fun z => inferInstanceAs (Decidable (z ∈ parityCheckCode H)))
    (l := editBall alphabet y t) (y := y)
    ?_ hd
  intro z
  rw [mem_editBall_iff ha, hammingDist_comm]

/-- Try the received word and then flip each bit in turn. -/
def decodeByFlip (y : Fin n → Bool) :=
  (y :: (List.finRange n).map fun i => update y i (!y i)).find? fun z =>
    decide (z ∈ parityCheckCode (hammingCheckMatrix n))

private theorem two_lt_hamming (n : ℕ) :
    2 * ((1 : ℕ) : ℕ∞) < minDist (parityCheckCode (hammingCheckMatrix n) : Set (Fin n → Bool)) :=
  lt_of_lt_of_le (by decide) (three_le_minDist_hammingParityCheckCode n)

theorem decodeByFlip_eq_some_iff (x y : Fin n → Bool) :
    decodeByFlip y = some x ↔ x ∈ parityCheckCode (hammingCheckMatrix n) ∧
      hammingDist x y ≤ 1 := by
  refine find_codeword_iff
    (inst := fun z => inferInstanceAs (Decidable (z ∈ parityCheckCode (hammingCheckMatrix n))))
    (l := y :: (List.finRange n).map fun i => update y i (!y i))
    (y := y) ?_ (two_lt_hamming n)
  intro z
  rw [hammingDist_comm]
  simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · simp
    · exact (hammingDist_update_of_ne (by cases y i <;> decide : y i ≠ !y i)).le
  · intro h
    by_cases hz : y = z
    · exact Or.inl hz.symm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Or.inr ⟨i, update_not_eq_of_hammingDist_le_one h hi⟩

/-- Read the syndrome as a binary numeral, flip the indicated bit if present, and verify. -/
def decodeHamming (y : Fin n → Bool) : Option (Fin n → Bool) :=
  let b := (BitString.equivFin _ (syndrome (hammingCheckMatrix n) y)).val
  let z := fun i : Fin n => if i.val + 1 = b then !y i else y i
  if z ∈ parityCheckCode (hammingCheckMatrix n) then some z else none

private theorem syndrome_index_of_one {x y : Fin n → Bool}
    (hx : x ∈ parityCheckCode (hammingCheckMatrix n)) (h : hammingDist x y ≤ 1)
    {i : Fin n} (hi : x i ≠ y i) :
    (BitString.equivFin _ (syndrome (hammingCheckMatrix n) y)).val = i.val + 1 := by
  have hy : y = x + Pi.single i 1 := by
    rw [← update_not_eq_of_hammingDist_le_one h hi]
    funext j
    by_cases hj : j = i
    · subst j
      simp only [update_self, Pi.add_apply, Pi.single_eq_same]
      cases x i <;> rfl
    · simp [hj]
  rw [hy, syndrome_eq, mulVec_add, mem_parityCheckCode.mp hx, zero_add, mulVec_single_one]
  change (BitString.equivFin _ (BitString.indexBits
    (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)))).val = _
  simp [BitString.indexBits]

/-- The syndrome decoder returns precisely the codeword at distance at most one, also
for shortened codes where the indicated position may lie outside the block. -/
theorem decodeHamming_eq_some_iff (x y : Fin n → Bool) :
    decodeHamming y = some x ↔ x ∈ parityCheckCode (hammingCheckMatrix n) ∧
      hammingDist x y ≤ 1 := by
  unfold decodeHamming
  dsimp only
  let b := (BitString.equivFin _ (syndrome (hammingCheckMatrix n) y)).val
  let z := fun i : Fin n => if i.val + 1 = b then !y i else y i
  change (if z ∈ parityCheckCode (hammingCheckMatrix n) then some z else none) = _ ↔ _
  constructor
  · split
    · intro heq
      rw [← Option.some.inj heq]
      refine ⟨by assumption, ?_⟩
      by_cases hz : z = y
      · simp [hz]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      have hi' : i.val + 1 = b := by by_contra hn; simp [z, hn] at hi
      exact (hammingDist_eq_one_iff.mpr ⟨i, hi, fun j hj => by
        simp [z, ← hi', Fin.val_inj, hj]⟩).le
    · simp
  · rintro ⟨hx, h⟩
    have hz : z = x := by
      by_cases he : x = y
      · subst x
        have hb : b = 0 := by
          simp [b, mem_parityCheckCode.mp hx, BitString.val_equivFin_eq_sum,
            show (0 : Bool) = false from rfl]
        simp [z, hb]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      have hb : b = i.val + 1 := syndrome_index_of_one hx h hi
      rw [hammingDist_comm] at h
      exact (show z = update y i (!y i) by
        funext j
        by_cases hj : j = i <;> simp [z, hb, Fin.val_inj, hj]).trans
          (update_not_eq_of_hammingDist_le_one h (Ne.symm hi))
    simp [hz, hx]

end Cslib.Code
