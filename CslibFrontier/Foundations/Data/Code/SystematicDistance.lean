/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.Data.Code.ReedSolomon

/-!
# Distance of systematic encoders

For a systematic encoder, varying one message symbol gives the Singleton upper bound even
over an infinite alphabet. Equality follows if every encoded word extends by zero to an
evaluation code of the same redundancy. This applies after puncturing parity coordinates
by choosing the evaluation points that are still present.
-/

public section

namespace Cslib.Code

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Systematic encoders have distance at most one plus the number of non-message positions.
The alphabet can be infinite and the encoder need not be linear. -/
theorem minDist_range_le_of_systematic {A : Type*} [DecidableEq A] [Nontrivial A] [Nonempty κ]
    {enc : (κ → A) → ι → A} (pos : κ ↪ ι) (hs : ∀ m i, enc m (pos i) = m i) :
    minDist (Set.range enc) ≤ ((Fintype.card ι - Fintype.card κ + 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  obtain ⟨j⟩ := ‹Nonempty κ›
  let x : κ → A := fun _ => a
  let y : κ → A := fun i => if i = j then b else a
  have ne : enc x ≠ enc y := by
    intro he
    have h := congrFun he (pos j)
    rw [hs, hs] at h
    exact hab (by simpa [x, y] using h)
  let fixed := (univ.erase j).image pos
  have sub : (univ.filter fun i => enc x i ≠ enc y i) ⊆ fixedᶜ := by
    intro i hi
    rw [mem_compl]
    intro h
    obtain ⟨l, hl, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2 (by rw [hs, hs]; simp [x, y, (mem_erase.mp hl).1])
  refine (minDist_le_hammingDist (Set.mem_range_self x) (Set.mem_range_self y) ne).trans ?_
  refine Nat.cast_le.mpr ((card_le_card sub).trans ?_)
  rw [card_compl, show #fixed = Fintype.card κ - 1 by
    unfold fixed
    rw [card_image_of_injective _ pos.injective, card_erase_of_mem (mem_univ _), card_univ]]
  omega

/-- If a systematic encoder takes values in a shortened Reed–Solomon code of the same
redundancy, its minimum distance is exactly one more than its redundancy. -/
theorem minDist_range_of_systematic_of_mem_shorten_reedSolomon
    {F ν : Type*} [Field F] [DecidableEq F] [Fintype ν] [Nonempty κ]
    {enc : (κ → F) → ι → F} (pos : κ ↪ ι) (hs : ∀ m i, enc m (pos i) = m i)
    {x : ν → F} (hx : Function.Injective x) {d : ℕ} (emb : ι ↪ ν)
    (hd : Fintype.card ν - d = Fintype.card ι - Fintype.card κ)
    (hc : ∀ m, extend emb (enc m) ∈ reedSolomon x d) :
    minDist (Set.range enc) = ((Fintype.card ι - Fintype.card κ + 1 : ℕ) : ℕ∞) := by
  refine le_antisymm (minDist_range_le_of_systematic pos hs) ?_
  rw [← hd]
  exact (le_minDist_reedSolomon hx d).trans ((le_minDist_shorten _ emb).trans
    (minDist_anti (Set.range_subset_iff.mpr fun m => (mem_shorten _ _ _).mpr (hc m))))

end Cslib.Code
