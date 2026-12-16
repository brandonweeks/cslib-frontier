/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Basic

/-!
# Unique decoding with errors and erasures

Two candidates can disagree only at erased positions or where one of them disagrees with the
received word. Thus erasures cost one unit of distance each, and an error budget shared by
both candidates costs two units per error. No linearity or common alphabet is required.
-/

public section

namespace Cslib.Code

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, DecidableEq (β i)]

/-- The coordinates where the received word and a candidate differ outside the erasure set. -/
@[expose] def disagreementsOutside (erased : Finset ι) (w x : ∀ i, β i) : Finset ι :=
  univ.filter fun i => i ∉ erased ∧ w i ≠ x i

/-- With no erasures the error count is the ordinary Hamming distance. -/
@[simp] theorem card_disagreementsOutside_empty (w x : ∀ i, β i) :
    (disagreementsOutside ∅ w x).card = hammingDist w x := by
  simp [disagreementsOutside, hammingDist]

/-- The erased and erroneous coordinates contribute separately to the locator. -/
theorem disjoint_disagreementsOutside (E : Finset ι) (w x : ∀ i, β i) :
    Disjoint E (disagreementsOutside E w x) :=
  disjoint_left.mpr fun _ hi hd => (mem_filter.mp hd).2.1 hi

/-- Every incorrect symbol lies in the union of erasures and observed disagreements. -/
theorem mem_union_disagreementsOutside_of_ne (E : Finset ι) {w c : ∀ i, β i} (i : ι)
    (hi : w i ≠ c i) : i ∈ E ∪ disagreementsOutside E w c := by
  by_cases h : i ∈ E
  · exact mem_union_left _ h
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h, hi⟩)

/-- Bound the distance between candidates by counting erased positions only once. -/
theorem hammingDist_le_card_erasures_add (erased : Finset ι) (w x y : ∀ i, β i) :
    hammingDist x y ≤ #erased + (#(disagreementsOutside erased w x) +
      #(disagreementsOutside erased w y)) := by
  have hsub : (univ.filter fun i => x i ≠ y i) ⊆
      erased ∪ (disagreementsOutside erased w x ∪ disagreementsOutside erased w y) := by
    intro i hi
    by_cases he : i ∈ erased
    · exact mem_union_left _ he
    apply mem_union_right
    by_cases hx : w i = x i
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, he, hx.symm ▸ (mem_filter.mp hi).2⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, he, hx⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))

/-- Two codewords compatible with the same unerased observations coincide if the erasure
count plus their two error budgets is strictly below the minimum distance. -/
theorem eq_of_errors_and_erasures_lt_minDist {C : Set (∀ i, β i)}
    {x y w : ∀ i, β i} {erased : Finset ι} {a b : ℕ}
    (h : ((#erased + (a + b) : ℕ) : ℕ∞) < minDist C)
    (hx : x ∈ C) (hy : y ∈ C) (ha : #(disagreementsOutside erased w x) ≤ a)
    (hb : #(disagreementsOutside erased w y) ≤ b) : x = y := by
  by_contra hne
  exact (natCast_lt_minDist_iff.mp h x hx y hy hne).not_ge
    ((hammingDist_le_card_erasures_add erased w x y).trans
      (Nat.add_le_add_left (Nat.add_le_add ha hb) _))

end Cslib.Code
