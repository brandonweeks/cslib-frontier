/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Certificates for tropical convex hulls

Following [MaclaganSturmfels2014], §5.2, we work with finite coordinates and the min-plus
convention. A generator covers coordinate `j` if translating it to touch the query there
leaves every other coordinate above the query. The test `contains` checks coverage.
All representatives of a projective point have the same membership.
-/

public section

namespace Cslib.Algorithms.Tropical

variable {ι G : Type*} [AddCommGroup G] [LinearOrder G]
  {V : Set (ι → G)} {x y z : ι → G}

/-- Closure under binary min-plus combinations (Definition 5.2.1). -/
@[expose] def Convex (V : Set (ι → G)) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ a b : G, (fun j => min (a + x j) (b + y j)) ∈ V

/-- The smallest tropically convex superset of the generators. -/
@[expose] def hull (V : Set (ι → G)) : Set (ι → G) :=
  {x | ∀ S, V ⊆ S → Convex S → x ∈ S}

/-- Membership of a generator in component `j` of the type of `x`, equation (5.2.5). -/
@[expose] def Covers (v x : ι → G) (j : ι) : Prop :=
  ∀ k, x k - x j ≤ v k - v j

theorem Covers.trans {j : ι} (h : Covers z y j) (g : Covers y x j) : Covers z x j :=
  fun k => (g k).trans (h k)

theorem subset_hull : V ⊆ hull V := fun _ hx _ h _ => h hx

theorem convex_hull : Convex (hull V) :=
  fun _ hx _ hy a b S h c => c _ (hx S h c) _ (hy S h c) a b

/-- Changing the projective representative preserves the membership verdict. -/
theorem translate_mem_hull_iff (a : G) :
    (fun k => a + x k) ∈ hull V ↔ x ∈ hull V := by
  have shift {y : ι → G} (hy : y ∈ hull V) (b : G) :
      (fun k => b + y k) ∈ hull V := by
    simpa only [min_self] using convex_hull _ hy _ hy b b
  refine ⟨fun h => ?_, fun h => shift h a⟩
  simpa only [neg_add_cancel_left] using shift h (-a)

variable [IsOrderedAddMonoid G]

/-- Every coordinate of a hull point is covered by an original generator. -/
theorem exists_cover (hx : x ∈ hull V) (j : ι) : ∃ v ∈ V, Covers v x j := by
  apply hx {y | ∃ v ∈ V, Covers v y j} (fun v hv => ⟨v, hv, fun _ => le_rfl⟩)
  rintro u ⟨v, hv, huv⟩ w ⟨t, ht, hwt⟩ a b
  rcases le_total (a + u j) (b + w j) with h | h
  · refine ⟨v, hv, fun k => ?_⟩
    simp only [min_eq_left h]
    apply (sub_le_sub_right (min_le_left _ _) _).trans
    rw [add_sub_add_left_eq_sub]
    exact huv k
  · refine ⟨t, ht, fun k => ?_⟩
    simp only [min_eq_right h]
    apply (sub_le_sub_right (min_le_right _ _) _).trans
    rw [add_sub_add_left_eq_sub]
    exact hwt k

section Finite

variable [Finite ι] [Nonempty ι]

/-- Coverage suffices: take successive minima of translated generators, maintaining
equality on the coordinates already processed. -/
theorem mem_hull_iff : x ∈ hull V ↔ ∀ j, ∃ v ∈ V, Covers v x j := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨exists_cover, fun h => ?_⟩
  have touch (j : ι) : ∃ y ∈ hull V, x ≤ y ∧ y j = x j := by
    obtain ⟨v, hv, hc⟩ := h j
    have hm := (translate_mem_hull_iff (x j - v j)).mpr (subset_hull hv)
    exact ⟨_, hm, fun k => by
      dsimp
      rw [sub_add_eq_add_sub, add_comm, ← sub_add_eq_add_sub]
      exact sub_le_iff_le_add.mp (hc k), sub_add_cancel _ _⟩
  have aux (s : Finset ι) : ∃ y ∈ hull V, x ≤ y ∧ ∀ j ∈ s, y j = x j := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨y, hy, hxy, _⟩ := touch (Classical.arbitrary ι)
      exact ⟨y, hy, hxy, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨y, hy, hxy, he⟩ := ih
      obtain ⟨z, hz, hxz, hj⟩ := touch j
      have hm := convex_hull _ hy _ hz 0 0
      simp only [zero_add] at hm
      refine ⟨_, hm, fun k => le_min (hxy k) (hxz k), fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (min_le_right _ _).trans_eq hj |>.antisymm (le_min (hxy _) (hxz _))
      · exact (min_le_left _ _).trans_eq (he k hk) |>.antisymm (le_min (hxy _) (hxz _))
  obtain ⟨y, hy, _, he⟩ := aux Finset.univ
  rwa [← show y = x from funext fun j => he j (Finset.mem_univ _)]

end Finite

section Fintype

variable [Fintype ι]

/-- Finite decision procedure for min-plus hull membership. Even in zero coordinates,
a combination needs at least one generator. -/
@[expose] def contains {α : Type*} [Fintype α] (v : α → ι → G) (x : ι → G) : Bool :=
  decide ((∃ _ : α, True) ∧ ∀ j, ∃ i, ∀ k, x k - x j ≤ v i k - v i j)

theorem contains_eq_true {α : Type*} [Fintype α] (v : α → ι → G) :
    contains v x = true ↔ x ∈ hull (Set.range v) := by
  rcases isEmpty_or_nonempty α with ha | ha
  · have h : hull (Set.range v) ⊆ ∅ :=
      fun _ hx => hx ∅ (by simpa using ha) (by simp [Convex])
    simp [contains, Set.eq_empty_of_subset_empty h]
  rcases isEmpty_or_nonempty ι with hi | hi
  · have i := Classical.choice ha
    have hx : x ∈ hull (Set.range v) :=
      subset_hull ⟨i, funext fun j => isEmptyElim j⟩
    simp [contains, hx]
  simp [contains, mem_hull_iff, Covers]

private example : contains (fun i j : Bool => if i = j then (0 : ℤ) else 2)
    (fun _ => 0) = true := by decide

private example : contains (fun i j : Bool => if i = j then (0 : ℤ) else 2)
    (fun j => if j then 3 else 0) = false := by decide

private example : contains (fun _ : Empty => fun _ : Bool => (0 : ℤ))
    (fun _ => 0) = false := by decide

private example : contains (fun _ : Empty => fun _ : Empty => (0 : ℤ))
    (fun _ => 0) = false := by decide

private example : contains (fun _ : Unit => fun _ : Empty => (0 : ℤ))
    (fun _ => 0) = true := by decide

variable [Nonempty ι]

/-- Tropical Carathéodory (Proposition 5.2.7). One witness per coordinate suffices. -/
theorem exists_small_generators (hx : x ∈ hull V) :
    ∃ s : Finset (ι → G), ↑s ⊆ V ∧ s.card ≤ Fintype.card ι ∧ x ∈ hull ↑s := by
  classical
  choose v hv hc using exists_cover hx
  refine ⟨Finset.univ.image v, ?_, Finset.card_image_le.trans_eq (Finset.card_univ),
    mem_hull_iff.mpr fun j => ⟨v j, Finset.mem_image_of_mem _ (Finset.mem_univ j), hc j⟩⟩
  intro y hy
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  exact hv j

end Fintype

variable [Finite ι] [Nonempty ι]

/-- Proposition 5.2.6. A hull point is precisely an attained finite pointwise minimum
of translates. The forward direction uses the least shift dominating the query. -/
theorem mem_hull_iff_combination :
    x ∈ hull V ↔ ∃ s : Finset (ι → G), ↑s ⊆ V ∧ ∃ a : (ι → G) → G,
      ∀ j, IsLeast ((fun v => a v + v j) '' (s : Set (ι → G))) (x j) := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · intro hx
    obtain ⟨s, hs, _, hm⟩ := exists_small_generators hx
    let a (v : ι → G) := Finset.univ.sup' Finset.univ_nonempty (fun j => x j - v j)
    refine ⟨s, hs, a, fun j => ?_⟩
    obtain ⟨v, hv, hc⟩ := exists_cover hm j
    have low (w : ι → G) (k : ι) : x k - w k ≤ a w :=
      Finset.le_sup' (fun i => x i - w i) (Finset.mem_univ k)
    refine ⟨⟨v, hv, ?_⟩, ?_⟩
    · apply le_antisymm _ (sub_le_iff_le_add.mp (low v j))
      rw [← le_sub_iff_add_le]
      exact Finset.sup'_le _ _ fun k _ => by
        simpa only [sub_le_sub_iff, add_comm (x j)] using hc k
    · rintro _ ⟨w, _, rfl⟩
      exact sub_le_iff_le_add.mp (low w j)
  · rintro ⟨s, hs, a, h⟩
    refine mem_hull_iff.mpr fun j => ?_
    obtain ⟨v, hv, he⟩ := (h j).1
    refine ⟨v, hs hv, fun k => ?_⟩
    rw [← he]
    apply (sub_le_sub_right ((h k).2 ⟨v, hv, rfl⟩) _).trans
    exact (add_sub_add_left_eq_sub _ _ _).le

/-- Tropical Farkas lemma (Proposition 5.2.10). A separating form has a minimizing
index at the query that never minimizes anywhere on the hull. -/
theorem notMem_hull_iff_separates :
    x ∉ hull V ↔ ∃ (a : ι → G) (j : ι), (∀ k, a j + x j ≤ a k + x k) ∧
      ∀ y ∈ hull V, ∃ k, a k + y k < a j + y j := by
  constructor
  · rw [mem_hull_iff]
    intro h
    obtain ⟨j, hj⟩ := not_forall.mp h
    refine ⟨fun i => -x i, j, by simp, fun y hy => ?_⟩
    obtain ⟨v, hv, hc⟩ := exists_cover hy j
    have hbad : ¬ Covers y x j := fun g => hj ⟨v, hv, hc.trans g⟩
    obtain ⟨k, hk⟩ := not_forall.mp hbad
    refine ⟨k, ?_⟩
    rw [add_comm, add_comm (-x j), ← sub_eq_add_neg, ← sub_eq_add_neg]
    simpa only [sub_lt_sub_iff, add_comm (y j)] using lt_of_not_ge hk
  · rintro ⟨a, j, hj, h⟩ hx
    obtain ⟨k, hk⟩ := h x hx
    exact (hj k).not_gt hk

omit [Finite ι] [Nonempty ι] [IsOrderedAddMonoid G] in
private theorem eq_of_covers {o j : ι} (hx : x o = 0) (hy : y o = 0)
    (h : Covers x y j) (g : Covers y x j) : x = y := by
  have eq (k : ι) := (g k).antisymm (h k)
  have hj := eq o
  rw [hx, hy, zero_sub, zero_sub, neg_inj] at hj
  funext k
  simpa only [hj, sub_left_inj] using eq k

omit [Nonempty ι] in
/-- Proposition 5.2.17. With one coordinate fixed to zero, there is a finite least
generating set, even when compared with infinite presentations of the same hull. -/
theorem exists_least_generators (hV : V.Finite) (o : ι) :
    ∃ W : Set (ι → G), W.Finite ∧
      IsLeast {U | hull U = hull V ∧ ∀ u ∈ U, u o = 0} W := by
  have : Nonempty ι := ⟨o⟩
  let norm (v : ι → G) := fun k => v k - v o
  let S := norm '' V
  have hs : S.Finite := hV.image norm
  have hz : ∀ v ∈ S, v o = 0 := by
    rintro _ ⟨v, _, rfl⟩
    exact sub_self _
  have he : hull S = hull V := by
    ext x
    simp [mem_hull_iff, S, Covers, norm, sub_sub_sub_cancel_right]
  let W := {v ∈ S | ∃ j, ∀ w ∈ S, Covers w v j → w = v}
  have hw : W ⊆ S := fun _ h => h.1
  refine ⟨W, hs.subset hw, ⟨?_, fun v hv => hz v (hw hv)⟩, ?_⟩
  · rw [← he]
    ext x
    rw [mem_hull_iff, mem_hull_iff]
    refine ⟨fun h j => ?_, fun h j => ?_⟩
    · obtain ⟨v, hv, hc⟩ := h j
      exact ⟨v, hw hv, hc⟩
    obtain ⟨v, hv, hc⟩ := h j
    let T := {w ∈ S | Covers w x j}
    have ht : T.Finite := hs.subset fun _ h => h.1
    obtain ⟨w, ⟨hw', hwx⟩, hmax⟩ := ht.exists_maximalFor
      (fun w k => w k - w j) T ⟨v, hv, hc⟩
    refine ⟨w, ⟨hw', j, fun u hu huw => ?_⟩, hwx⟩
    have hwu : Covers w u j := hmax ⟨hu, huw.trans hwx⟩ huw
    exact eq_of_covers (hz _ hu) (hz _ hw') huw hwu
  · rintro U ⟨hu, h0⟩ v ⟨hv, j, hj⟩
    obtain ⟨u, hu', huv⟩ := exists_cover (show v ∈ hull U by
      rw [hu, ← he]; exact subset_hull hv) j
    obtain ⟨w, hw', hwu⟩ := exists_cover (show u ∈ hull S by
      rw [he, ← hu]; exact subset_hull hu') j
    obtain rfl := hj w hw' (hwu.trans huv)
    rwa [eq_of_covers (hz _ hv) (h0 _ hu') hwu huv]

end Cslib.Algorithms.Tropical
