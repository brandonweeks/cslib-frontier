/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Closure
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs

/-!
# Simple temporal networks and path consistency

A simple temporal network (STN) constrains the times `t : V → G` of its time-points by
inequalities `t j ≤ t i + w`. It is given here by its distance matrix `D : V → V → WithTop G`:
the entry `D i j = w` is the constraint `t j ≤ t i + w`, and `⊤` constrains nothing. Its
*distance graph* (`distanceGraph`) has an arc `i → j` of weight `w` for each finite entry, and a
schedule of the network is a feasible potential of that graph
(`isFeasiblePotential_distanceGraph_iff`).

Path consistency closes the matrix under the triangle inequality by Floyd–Warshall rounds
(`relax`), one through each pivot of a list in turn (`close`). Before the round through a pivot
`k`, the run stops if the current entry `D k k` is negative. Through every time-point, this
decides consistency, and it certifies the answer either way:

* a stop at `k` comes with a closed walk at `k` of negative weight in the original distance
  graph (`exists_isWalk_walkWeight_neg_of_close_eq_inl`), so the network has no schedule;
* a closed matrix satisfies the triangle inequality through every pivot
  (`le_add_of_close_eq_inr`) and lies below the original (`le_of_close_eq_inr`). When the pivots
  include every time-point, reading each time-point off as `0` or the least entry into it,
  whichever is smaller (`schedule`), gives a schedule (`isFeasiblePotential_schedule`).

The name follows [DechterMeiriPearl1991], Theorem 5.2 (p. 77): applying the path-consistency
algorithm PC-1 to an STP is identical to applying Floyd–Warshall to its distance graph.

The algorithm and the proofs about it are for any weighted graph, in
`CslibFrontier.Algorithms.ShortestPaths.Closure`.

## Main definitions

* `Cslib.Algorithms.TemporalNetworks.schedule`: the schedule read off a closed matrix.

## Main results

* `Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_schedule`: the times read off a closed
  matrix are a schedule.
* `Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_iff_close_eq_inr`: path
  consistency through every time-point decides whether a network has a schedule.
* `Cslib.Algorithms.TemporalNetworks.integerSchedules_closed_of_nonempty`: the nonempty set of
  feasible integer schedules of a network is closed under pointwise minimum, pointwise maximum,
  and integer shifts.

## References

* [Dechter, Meiri and Pearl, *Temporal constraint networks*][DechterMeiriPearl1991], Section 3:
  Theorem 3.1, Corollary 3.2 and Fig. 4; Section 5: Theorem 5.2.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

variable {V G : Type*} [AddCommMonoid G] [LinearOrder G]

/-- The times read off a matrix: each time-point at `0`, or at the least entry into it if that is
negative. -/
def schedule [Fintype V] (D : V → V → WithTop G) (j : V) : G :=
  (min (Finset.univ.inf fun i => D i j) 0).untop
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))

/-- The read-off time as an entry: `0` or the least entry into the time-point, whichever is
smaller. -/
theorem coe_schedule [Fintype V] (D : V → V → WithTop G) (j : V) :
    ((schedule D j : G) : WithTop G) = min (Finset.univ.inf fun i => D i j) 0 :=
  WithTop.coe_untop _ _

/-- The read-off time is at most every entry into the time-point. -/
theorem schedule_le [Fintype V] (D : V → V → WithTop G) (i j : V) :
    ((schedule D j : G) : WithTop G) ≤ D i j := by
  rw [coe_schedule]
  exact (min_le_left _ _).trans (Finset.inf_le (Finset.mem_univ i))

/-- The read-off time is `0` or one of the entries into the time-point. -/
theorem schedule_eq_zero_or_exists [Fintype V] (D : V → V → WithTop G) (j : V) :
    schedule D j = 0 ∨ ∃ i, D i j = schedule D j := by
  have hj : (Finset.univ : Finset V).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf _ hj fun i => D i j
  have h := coe_schedule D j
  rcases min_choice (Finset.univ.inf fun i => D i j) 0 with e | e
  · exact Or.inr ⟨i, by rw [h, e, hi]⟩
  · left
    exact_mod_cast h.trans e

/-! ### Path consistency decides consistency -/

/-- On a matrix closed under the triangle inequality, times that are at most every entry into
them, and are each `0` or one of those entries, meet every entry. -/
private theorem le_add_of_triangle {D : V → V → WithTop G} (hD : ∀ i j k, D i j ≤ D i k + D k j)
    {s : V → G} (hle : ∀ i j, (s j : WithTop G) ≤ D i j)
    (hsrc : ∀ j, s j = 0 ∨ ∃ i, D i j = s j) (i j : V) :
    (s j : WithTop G) ≤ s i + D i j := by
  rcases hsrc i with h0 | ⟨f, hf⟩
  · rw [h0, WithTop.coe_zero, zero_add]
    exact hle i j
  · rw [← hf]
    exact (hle f j).trans (hD f j i)

/-- **The times read off a closed matrix are a schedule** of the original network. -/
theorem isFeasiblePotential_schedule [IsOrderedAddMonoid G] [Fintype V]
    {D D' : V → V → WithTop G} {ks : List V} (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D') :
    (distanceGraph D).IsFeasiblePotential (fun _ => True) (schedule D') := by
  rw [isFeasiblePotential_distanceGraph_iff]
  intro i j
  have hs := le_add_of_triangle (fun i j k => le_add_of_close_eq_inr h (hks k) i j) (schedule_le D')
    (schedule_eq_zero_or_exists D')
  exact (hs i j).trans (add_le_add_right (le_of_close_eq_inr h i j) _)

/-- **Path consistency decides consistency**: a network has a schedule exactly when path
consistency through every time-point closes its matrix.

This combines [DechterMeiriPearl1991], Theorem 3.1 (p. 69: an STP is consistent iff its distance
graph has no negative cycle, credited there to Shostak, Liao and Wong, and Leiserson and Saxe)
with the consistency test in the paragraph before Fig. 4 (p. 72): Floyd–Warshall, with a negative
cycle detected by the sign of a diagonal entry. The negative-cycle form of Theorem 3.1 for any
arc graph is `exists_isFeasiblePotential_iff_not_exists_negSimpleCycle`.

The setting differs from the source in these ways:

* Times lie in any linearly ordered cancellative commutative monoid rather than the reals. Only
  this theorem needs cancellation: the certificates hold in any linearly ordered commutative
  monoid.
* The run stops before the round through the first pivot whose current diagonal entry is
  negative, instead of a scan of the diagonal at the end; pivots may come in any order and repeat.
* The diagonal is neither reset to `0` first nor `0` after closing, so a negative self-loop, which
  the source's model has no room for, is kept and found.
* The source's networks contain a reference time-point `X₀`; here there is none. The schedule
  read off puts each time-point at `0` or at the least entry into it. It plays the role of the
  scenario `S₁` of Corollary 3.2 for the network extended by a fresh `X₀` with an arc of weight
  `0` to every time-point, not of a network that already contains `X₀`; that correspondence, and
  whether the schedule is the latest of its kind, are not proved here. -/
theorem exists_isFeasiblePotential_iff_close_eq_inr [IsOrderedCancelAddMonoid G]
    {D : V → V → WithTop G} {ks : List V} (hks : ∀ v, v ∈ ks) :
    (∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s) ↔
      ∃ D', close D ks = .inr D' := by
  constructor
  · rintro ⟨s, hs⟩
    cases h : close D ks with
    | inl k =>
      obtain ⟨arcs, harcs, hneg⟩ := exists_isWalk_walkWeight_neg_of_close_eq_inl h
      exact absurd (hs.walkWeight_nonneg harcs) (not_le.mpr hneg)
    | inr D' => exact ⟨D', rfl⟩
  · rintro ⟨D', h⟩
    classical
    have := Fintype.ofList ks hks
    exact ⟨_, isFeasiblePotential_schedule hks h⟩

/-- The nonempty set of feasible integer schedules is closed under pointwise min, max, and
shifts by any common integer. For a list of pivots containing
every time-point, `exists_isFeasiblePotential_iff_close_eq_inr` supplies the witness from a
successful closure and recovers successful closure from the witness. -/
theorem integerSchedules_closed_of_nonempty {D : V → V → WithTop ℤ}
    (h : ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s) :
    let S := {s | (distanceGraph D).IsFeasiblePotential (fun _ => True) s}
    S.Nonempty ∧
      (∀ ⦃s t⦄, s ∈ S → t ∈ S → (fun v => min (s v) (t v)) ∈ S ∧
        (fun v => max (s v) (t v)) ∈ S) ∧
      (∀ ⦃s⦄, s ∈ S → ∀ c : ℤ, (fun v => s v + c) ∈ S) :=
  ⟨h, fun {_ _} hs ht => ⟨ArcGraph.IsFeasiblePotential.min hs ht,
      ArcGraph.IsFeasiblePotential.max hs ht⟩,
    fun {_} hs c => (ArcGraph.isFeasiblePotential_add_const_iff c).mpr hs⟩

/-! A negative self-loop stops the run at once; two constraints that agree close the matrix, and
two that contradict each other stop it at the second pivot, once the round through the
first has found the cycle. Without that second pivot the run closes the matrix of the same
inconsistent network, which is why the headline asks for every time-point among the pivots. -/

private def selfLoop : Fin 2 → Fin 2 → WithTop ℤ := fun i j => if i = 0 ∧ j = 0 then ((-1 : ℤ) :
    WithTop ℤ) else ⊤

private example : (close selfLoop [0, 1]).isLeft = true := by decide

private example : ¬ ∃ s, (distanceGraph selfLoop).IsFeasiblePotential (fun _ => True) s := by
  rintro ⟨s, hs⟩
  have h := isFeasiblePotential_distanceGraph_iff.mp hs 0 0
  have h' : s 0 ≤ s 0 + (-1) := by
    simpa only [selfLoop, eq_self, and_self, ite_true, ← WithTop.coe_add, WithTop.coe_le_coe]
      using h
  omega

private def agree : Fin 2 → Fin 2 → WithTop ℤ := fun i j =>
  if i = 0 ∧ j = 1 then 5 else if i = 1 ∧ j = 0 then ((-3 : ℤ) : WithTop ℤ) else ⊤

private example : (close agree [0, 1]).isRight = true := by decide

/-! The two schedules of `agree` below attain opposite finite bounds, with the diagonal entries
absent. Fixing time-point `0` at zero preserves min and max but excludes a common shift by one. -/

private def agreeSchedule (t : ℤ) (i : Fin 2) : ℤ := if i = 0 then 0 else t

private theorem agreeSchedule_feasible :
    (distanceGraph agree).IsFeasiblePotential (fun _ => True) (agreeSchedule 3) ∧
      (distanceGraph agree).IsFeasiblePotential (fun _ => True) (agreeSchedule 5) := by
  rw [isFeasiblePotential_distanceGraph_iff, isFeasiblePotential_distanceGraph_iff]
  decide

private example : agreeSchedule 3 ≠ agreeSchedule 5 := by
  intro h
  have := congrFun h 1
  simp [agreeSchedule] at this

private example (s t : Fin 2 → ℤ)
    (hs : (distanceGraph agree).IsFeasiblePotential (fun _ => True) s ∧ s 0 = 0)
    (ht : (distanceGraph agree).IsFeasiblePotential (fun _ => True) t ∧ t 0 = 0) :
    ((distanceGraph agree).IsFeasiblePotential (fun _ => True) (fun v => min (s v) (t v)) ∧
      min (s 0) (t 0) = 0) ∧
    ((distanceGraph agree).IsFeasiblePotential (fun _ => True) (fun v => max (s v) (t v)) ∧
      max (s 0) (t 0) = 0) := by
  obtain ⟨hmin, hmax⟩ := (integerSchedules_closed_of_nonempty ⟨s, hs.1⟩).2.1 hs.1 ht.1
  exact ⟨⟨hmin, by simp [hs.2, ht.2]⟩, ⟨hmax, by simp [hs.2, ht.2]⟩⟩

private example :
    (distanceGraph agree).IsFeasiblePotential (fun _ => True) (fun v => agreeSchedule 3 v + 1) ∧
      agreeSchedule 3 0 = 0 ∧ agreeSchedule 3 0 + 1 ≠ 0 :=
  ⟨(integerSchedules_closed_of_nonempty ⟨_, agreeSchedule_feasible.1⟩).2.2
    agreeSchedule_feasible.1 1, by decide, by decide⟩

private example (s : V → ℤ) :
    (distanceGraph (fun _ _ : V => ⊤)).IsFeasiblePotential (fun _ => True) s := by
  simp [isFeasiblePotential_distanceGraph_iff]

private def contradict : Fin 2 → Fin 2 → WithTop ℤ := fun i j =>
  if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then ((-3 : ℤ) : WithTop ℤ) else ⊤

private example : (close contradict [0, 1]).getLeft? = some 1 := by decide

private example : (close contradict [0]).isRight = true := by decide

end Cslib.Algorithms.TemporalNetworks
