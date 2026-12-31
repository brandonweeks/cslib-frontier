/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.TemporalNetworks.PreferredDurationSchedule
import CslibFrontier.Algorithms.TemporalNetworks.MinimalNetwork
import CslibFrontier.Algorithms.TemporalNetworks.Saturation
import CslibFrontier.Foundations.Algebra.Order.WithTop
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Std.Data.ExtTreeMap.Lemmas
meta import CslibFrontier.Algorithms.ShortestPaths.Closure
meta import CslibFrontier.Algorithms.TemporalNetworks.PreferredDurationSchedule
meta import CslibFrontier.Algorithms.TemporalNetworks.Saturation
meta import Mathlib.Data.Fintype.Basic
meta import Mathlib.Tactic.Ring

/-!
# Preferred durations from integer temporal constraints

This independently derived application finds a minimum-cost schedule of an integer simple
temporal network with indexed weighted duration preferences. It first closes the hard bounds
intersected with the positively weighted sides of the preferences. If successful, the schedule
read off from that closure has zero penalty. Otherwise it closes the original hard bounds and
projects each target onto its feasible difference interval. The total penalty at these projected
targets is a lower bound on the original cost. If any target changes, closing the hard bounds
with the projected zero-penalty restrictions can produce a schedule attaining that bound.
If the preferences still conflict, the solver uses `minimizePreferredDurationSchedule` from the
hard closure schedule, dropping preferences whose penalties are constant on feasible schedules.
It then combines preferences with the same ordered endpoints and target by summing their
shortfall and excess weights separately.
Schedules read off from closures are normalized to put the origin at zero.

## Main definitions

* `minimizePreferredDurationFromConstraints`: solve from a matrix of hard bounds and indexed
  preferences, with `none` as the origin time point.

## Main results

* `minimizePreferredDurationFromConstraints_spec`: failure certifies inconsistency, and success
  gives an origin-zero global minimizer among all feasible origin-zero schedules.

## References

* `SimpleTemporalNetwork` for path consistency and schedule read-off, following
  [DechterMeiriPearl1991].
* `PreferredDurationSchedule` for the weighted deviation objective and signed cut descent.
-/

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

public section

private def preferredTimePointIndex {V : Type*} {n : ℕ} (e : V ≃ Fin n) :
    Option V ≃ Fin (n + 1) :=
  e.optionCongr.trans (finSuccEquiv n).symm

-- Use two successive intersections so both sides contribute even at coincident endpoints.
private def zeroPenaltyBounds {V : Type*} [DecidableEq V] (p : DurationPreference V) :
    Option V → Option V → WithTop ℤ :=
  tightenArc (tightenArc (fun _ _ => ⊤) p.src p.dst
    (if 0 < p.aboveWeight then ↑p.target else ⊤)) p.dst p.src
    (if 0 < p.belowWeight then ↑(-p.target) else ⊤)

private def tightenForZeroPenalty {V ι : Type*} [DecidableEq V] [Fintype ι]
    (D : Option V → Option V → WithTop ℤ) (preferences : ι → DurationPreference V) :
    Option V → Option V → WithTop ℤ :=
  fun i j => min (D i j) (Finset.univ.inf fun k => zeroPenaltyBounds (preferences k) i j)

private theorem le_zeroPenaltyBounds_iff {V : Type*} [DecidableEq V]
    (p : DurationPreference V) (s : Option V → ℤ) :
    (∀ i j, ((s j - s i : ℤ) : WithTop ℤ) ≤ zeroPenaltyBounds p i j) ↔
      (0 < p.belowWeight → p.target ≤ s p.dst - s p.src) ∧
      (0 < p.aboveWeight → s p.dst - s p.src ≤ p.target) := by
  simp only [zeroPenaltyBounds, le_tightenArc_iff, le_top, implies_true, true_and]
  by_cases hb : 0 < p.belowWeight <;> by_cases ha : 0 < p.aboveWeight <;>
    simp only [hb, ha, ite_true, ite_false, le_top, WithTop.coe_le_coe, true_implies,
      false_implies, and_true, true_and]
  · rw [and_comm, ← neg_sub, neg_le_neg_iff]
  · rw [← neg_sub, neg_le_neg_iff]

private theorem isFeasiblePotential_tightenForZeroPenalty_iff {V ι : Type*}
    [DecidableEq V] [Fintype ι] (D : Option V → Option V → WithTop ℤ)
    (preferences : ι → DurationPreference V) (s : Option V → ℤ) :
    (distanceGraph (tightenForZeroPenalty D preferences)).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧
      preferredDurationCost preferences s = 0 := by
  rw [isFeasiblePotential_distanceGraph_iff, isFeasiblePotential_distanceGraph_iff]
  simp only [Cslib.ForMathlib.WithTop.coe_le_coe_add_iff, tightenForZeroPenalty, le_min_iff,
    Finset.le_inf_iff, Finset.mem_univ, true_implies, forall_and]
  rw [preferredDurationCost_eq_zero_iff]
  exact and_congr Iff.rfl ⟨
    fun h k => (le_zeroPenaltyBounds_iff (preferences k) s).mp (fun i j => h i j k),
    fun h i j k => (le_zeroPenaltyBounds_iff (preferences k) s).mpr (h k) i j⟩

private def originZeroSchedule {V : Type*} [Fintype (Option V)]
    (closed : Option V → Option V → WithTop ℤ) : Option V → ℤ :=
  let s := schedule closed
  fun v => s v + -s none

private theorem isFeasiblePotential_originZeroSchedule {V : Type*} [Fintype (Option V)]
    {D closed : Option V → Option V → WithTop ℤ} {ks : List (Option V)}
    (hall : ∀ v, v ∈ ks) (hclose : close D ks = .inr closed) :
    (distanceGraph D).IsFeasiblePotential (fun _ => True) (originZeroSchedule closed) :=
  (ArcGraph.isFeasiblePotential_add_const_iff (-(schedule closed) none)).mpr
    (isFeasiblePotential_schedule hall hclose)

-- A self-loop has difference zero regardless of the stored diagonal entry.
private def projectPreference {V : Type*} [DecidableEq V]
    (closed : Option V → Option V → WithTop ℤ) (p : DurationPreference V) :
    DurationPreference V :=
  { p with target :=
      if p.src = p.dst then 0
      else
        let capped := min p.target ((closed p.src p.dst).untopD p.target)
        max capped (-((closed p.dst p.src).untopD (-capped))) }

private theorem closedDifference_le {V : Type*}
    {closed : Option V → Option V → WithTop ℤ} {s : Option V → ℤ}
    (hs : (distanceGraph closed).IsFeasiblePotential (fun _ => True) s) (i j : Option V) :
    ((s j - s i : ℤ) : WithTop ℤ) ≤ closed i j :=
  Cslib.ForMathlib.WithTop.coe_le_coe_add_iff.mp (isFeasiblePotential_distanceGraph_iff.mp hs i j)

private theorem projectPreference_target_between {V : Type*} [DecidableEq V]
    {closed : Option V → Option V → WithTop ℤ} {s : Option V → ℤ}
    (hs : (distanceGraph closed).IsFeasiblePotential (fun _ => True) s)
    (p : DurationPreference V) :
    let z := s p.dst - s p.src
    min p.target z ≤ (projectPreference closed p).target ∧
      (projectPreference closed p).target ≤ max p.target z := by
  dsimp only [projectPreference]
  split_ifs with heq
  · rw [heq, sub_self]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hu := closedDifference_le hs p.src p.dst
  have hl := closedDifference_le hs p.dst p.src
  generalize closed p.src p.dst = upper at hu ⊢
  generalize closed p.dst p.src = reverse at hl ⊢
  cases upper <;> cases reverse <;>
    simp only [WithTop.untopD_top, WithTop.untopD_coe, WithTop.coe_le_coe] at * <;> omega

private theorem penalty_eq_retarget_add {V : Type*} (p : DurationPreference V) {q z : ℤ}
    (hl : min p.target z ≤ q) (hu : q ≤ max p.target z) :
    p.penalty z = ({ p with target := q }).penalty z + p.penalty q := by
  rcases le_total p.target z with h | h <;>
    simp (disch := omega) only [DurationPreference.penalty, max_eq_left, max_eq_right,
      mul_zero, zero_add, add_zero] <;> ring

private theorem preferredDurationCost_eq_project_add {V ι : Type*} [DecidableEq V] [Fintype ι]
    {closed : Option V → Option V → WithTop ℤ} {s : Option V → ℤ}
    (hs : (distanceGraph closed).IsFeasiblePotential (fun _ => True) s)
    (preferences : ι → DurationPreference V) :
    preferredDurationCost preferences s =
      preferredDurationCost (fun k => projectPreference closed (preferences k)) s +
        ∑ k, (preferences k).penalty (projectPreference closed (preferences k)).target := by
  simp only [preferredDurationCost, integerDifferenceCost, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨hl, hu⟩ := projectPreference_target_between hs (preferences k)
  exact penalty_eq_retarget_add (preferences k) hl hu

private def tryProjectedClosure {V ι : Type*} [DecidableEq V] [Fintype ι]
    (D closed : Option V → Option V → WithTop ℤ) (preferences : ι → DurationPreference V)
    (pivots : List (Option V)) : Option (Option V → Option V → WithTop ℤ) :=
  let projected := fun k => projectPreference closed (preferences k)
  if ∃ k, (projected k).target ≠ (preferences k).target then
    (close (tightenForZeroPenalty D projected) pivots).getRight?
  else none

private abbrev omitPreference {V : Type*} (closed : Option V → Option V → WithTop ℤ)
    (p : DurationPreference V) : Prop :=
  (p.belowWeight = 0 ∧ p.aboveWeight = 0) ∨
    p.src = p.dst ∨ AtFixedDistance closed p.src p.dst

private def retainedPreferences {V ι : Type*} (closed : Option V → Option V → WithTop ℤ)
    (preferences : ι → DurationPreference V) :
    {k // ¬ omitPreference closed (preferences k)} → DurationPreference V :=
  fun k => preferences k.val

private theorem difference_eq_of_atFixedDistance {V : Type*}
    {closed : Option V → Option V → WithTop ℤ} {s : Option V → ℤ}
    (hs : (distanceGraph closed).IsFeasiblePotential (fun _ => True) s) {i j : Option V}
    (h : AtFixedDistance closed i j) :
    s j - s i = (closed i j).untopD 0 := by
  obtain ⟨upper, hupper⟩ := WithTop.ne_top_iff_exists.mp h.ne_top
  obtain ⟨reverse, hreverse⟩ := WithTop.ne_top_iff_exists.mp h.symm.ne_top
  have hu := closedDifference_le hs i j
  have hr := closedDifference_le hs j i
  simp only [AtFixedDistance, ← hupper, ← hreverse, ← WithTop.coe_add, ← WithTop.coe_zero,
    WithTop.coe_eq_coe, WithTop.untopD_coe, WithTop.coe_le_coe] at hu hr h ⊢
  omega

private theorem penalty_eq_of_omitPreference {V : Type*}
    {closed : Option V → Option V → WithTop ℤ} {s t : Option V → ℤ}
    (hs : (distanceGraph closed).IsFeasiblePotential (fun _ => True) s)
    (ht : (distanceGraph closed).IsFeasiblePotential (fun _ => True) t)
    (p : DurationPreference V) (h : omitPreference closed p) :
    p.penalty (s p.dst - s p.src) = p.penalty (t p.dst - t p.src) := by
  rcases h with ⟨hb, ha⟩ | heq | hfixed
  · simp [DurationPreference.penalty, hb, ha]
  · simp [heq]
  · rw [difference_eq_of_atFixedDistance hs hfixed, difference_eq_of_atFixedDistance ht hfixed]

private theorem preferredDurationCost_le_iff_retained {V ι : Type*} [DecidableEq V] [Fintype ι]
    {closed : Option V → Option V → WithTop ℤ} {s t : Option V → ℤ}
    (hs : (distanceGraph closed).IsFeasiblePotential (fun _ => True) s)
    (ht : (distanceGraph closed).IsFeasiblePotential (fun _ => True) t)
    (preferences : ι → DurationPreference V) :
    preferredDurationCost preferences s ≤ preferredDurationCost preferences t ↔
      preferredDurationCost (retainedPreferences closed preferences) s ≤
        preferredDurationCost (retainedPreferences closed preferences) t := by
  let omitted := fun k => omitPreference closed (preferences k)
  let penalty (u : Option V → ℤ) (k : ι) :=
    (preferences k).penalty (u (preferences k).dst - u (preferences k).src)
  have hsplit (u : Option V → ℤ) :
      preferredDurationCost preferences u =
        (∑ k : {k // omitted k}, penalty u k.val) +
          preferredDurationCost (retainedPreferences closed preferences) u :=
    (Fintype.sum_subtype_add_sum_subtype omitted (penalty u)).symm
  have hconstant : (∑ k : {k // omitted k}, penalty s k.val) =
      ∑ k : {k // omitted k}, penalty t k.val :=
    Finset.sum_congr rfl fun k _ =>
      penalty_eq_of_omitPreference hs ht (preferences k.val) k.property
  rw [hsplit s, hsplit t, hconstant, add_le_add_iff_left]

/-- The ordered endpoints and target shared by a group of duration preferences. -/
private structure PreferenceKey (V : Type*) where
  /-- The starting time point. -/
  src : Option V
  /-- The ending time point. -/
  dst : Option V
  /-- The preferred ending time minus starting time. -/
  target : ℤ
  deriving DecidableEq

private def preferenceKey {V : Type*} (p : DurationPreference V) : PreferenceKey V :=
  ⟨p.src, p.dst, p.target⟩

private def preferenceKeys {V ι : Type*} [DecidableEq V] [Fintype ι]
    (preferences : ι → DurationPreference V) : Finset (PreferenceKey V) :=
  Finset.univ.image (preferenceKey ∘ preferences)

attribute [local instance] lexOrd

private def PreferenceKey.code {V : Type*} {n : ℕ} (index : Option V ≃ Fin n)
    (key : PreferenceKey V) : ℕ × ℕ × ℤ :=
  ((index key.src).val, (index key.dst).val, key.target)

private instance {V : Type*} {n : ℕ} (index : Option V ≃ Fin n) :
    Std.LawfulEqCmp (compareOn (PreferenceKey.code index)) where
  eq_of_compare {a b} h := by
    have hc := Std.LawfulEqOrd.eq_of_compare (α := ℕ × ℕ × ℤ) h
    obtain ⟨a₁, a₂, a₃⟩ := a
    obtain ⟨b₁, b₂, b₃⟩ := b
    simp only [PreferenceKey.code, Prod.mk.injEq] at hc
    obtain ⟨h₁, h₂, h₃⟩ := hc
    rw [index.injective (Fin.ext h₁), index.injective (Fin.ext h₂), h₃]

private abbrev PreferenceTable {V : Type*} {n : ℕ} (index : Option V ≃ Fin n) :=
  Std.ExtTreeMap (PreferenceKey V) (ℕ × ℕ) (compareOn (PreferenceKey.code index))

private def addPreference {V : Type*} {n : ℕ} (index : Option V ≃ Fin n)
    (p : DurationPreference V) (table : PreferenceTable index) : PreferenceTable index :=
  table.alter (preferenceKey p) fun old =>
    let weights := old.getD (0, 0)
    some (weights.1 + p.belowWeight, weights.2 + p.aboveWeight)

private theorem getElem?_addPreference {V : Type*} [DecidableEq V] {n : ℕ}
    (index : Option V ≃ Fin n)
    (p : DurationPreference V) (table : PreferenceTable index) (key : PreferenceKey V) :
    (addPreference index p table)[key]? =
      if preferenceKey p = key then
        let weights := table[key]?.getD (0, 0)
        some (weights.1 + p.belowWeight, weights.2 + p.aboveWeight)
      else table[key]? := by
  rw [addPreference, Std.ExtTreeMap.getElem?_alter]
  by_cases h : preferenceKey p = key
  · subst key
    simp only [Std.ReflCmp.compare_self, ite_true]
  · have hc : compareOn (PreferenceKey.code index) (preferenceKey p) key ≠ .eq :=
      fun hc => h (Std.LawfulEqCmp.eq_of_compare hc)
    simp only [hc, h, ite_false]

private instance {V : Type*} {n : ℕ} (index : Option V ≃ Fin n) :
    LeftCommutative (addPreference index) where
  left_comm p q table := by
    classical
    apply Std.ExtTreeMap.ext_getElem?
    intro key
    by_cases hp : preferenceKey p = key <;> by_cases hq : preferenceKey q = key <;>
      simp only [getElem?_addPreference, hp, hq, ite_true, ite_false, Option.getD_some,
        add_right_comm]

private def preferenceTable {V ι : Type*} {n : ℕ} (index : Option V ≃ Fin n)
    (preferences : ι → DurationPreference V) (ids : Multiset ι) : PreferenceTable index :=
  (ids.map preferences).foldr (addPreference index) ∅

private theorem preferenceTable_lookup {V ι : Type*} {n : ℕ} [DecidableEq V]
    (index : Option V ≃ Fin n) (preferences : ι → DurationPreference V)
    (ids : Multiset ι) (key : PreferenceKey V) :
    let group := ids.filter fun k => preferenceKey (preferences k) = key
    let entry := (preferenceTable index preferences ids)[key]?
    (entry.isSome = true ↔ group ≠ 0) ∧
      entry.getD (0, 0) =
        ((group.map fun k => (preferences k).belowWeight).sum,
         (group.map fun k => (preferences k).aboveWeight).sum) := by
  induction ids using Multiset.induction_on with
  | empty =>
    simp [preferenceTable]
  | @cons k ids ih =>
    have hstep : preferenceTable index preferences (k ::ₘ ids) =
        addPreference index (preferences k) (preferenceTable index preferences ids) := by
      simp only [preferenceTable, Multiset.map_cons, Multiset.foldr_cons]
    dsimp only
    rw [hstep, getElem?_addPreference]
    by_cases hk : preferenceKey (preferences k) = key
    · rw [ite_eq_left hk,
        Multiset.filter_cons_of_pos (p := fun i => preferenceKey (preferences i) = key) ids hk]
      refine ⟨⟨fun _ => Multiset.cons_ne_zero, fun _ => rfl⟩, ?_⟩
      simp only [Multiset.map_cons, Multiset.sum_cons, Option.getD_some, ih.2, add_comm]
    · rw [ite_eq_right hk,
        Multiset.filter_cons_of_neg (p := fun i => preferenceKey (preferences i) = key) ids hk]
      exact ih

private def preferenceOfEntry {V : Type*} (entry : PreferenceKey V × (ℕ × ℕ)) :
    DurationPreference V :=
  ⟨entry.1.src, entry.1.dst, entry.1.target, entry.2.1, entry.2.2⟩

-- Materialize the grouped weights before descent, which repeatedly indexes the same family.
private def coalescedPreferences {V ι : Type*} {n : ℕ} [Fintype ι]
    (index : Option V ≃ Fin n) (preferences : ι → DurationPreference V) :
    Array (DurationPreference V) :=
  ((preferenceTable index preferences Finset.univ.val).toList.map preferenceOfEntry).toArray

private theorem preferredDurationCost_coalesced {V ι : Type*} {n : ℕ}
    [Fintype ι] (index : Option V ≃ Fin n)
    (preferences : ι → DurationPreference V) (s : Option V → ℤ) :
    preferredDurationCost
        (fun k : Fin (coalescedPreferences index preferences).size =>
          (coalescedPreferences index preferences)[k.val]) s =
      preferredDurationCost preferences s := by
  let : DecidableEq V := (index.injective.comp (Option.some_injective V)).decidableEq
  let table := preferenceTable index preferences Finset.univ.val
  let cost := fun p : DurationPreference V => p.penalty (s p.dst - s p.src)
  let costOfKey := fun key : PreferenceKey V =>
    cost (preferenceOfEntry (key, table.getD key (0, 0)))
  have hkeys : table.keys.toFinset = preferenceKeys preferences := by
    ext key
    have h := (preferenceTable_lookup index preferences Finset.univ.val key).1
    rw [List.mem_toFinset, Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_iff_isSome_getElem?]
    change table[key]?.isSome = true ↔ _ at h
    simp only [h, Multiset.ne_zero_iff_exists_mem, Multiset.mem_filter, Finset.mem_val,
      preferenceKeys, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  have hentries : (table.toList.map (cost ∘ preferenceOfEntry)) = table.keys.map costOfKey := by
    rw [← Std.ExtTreeMap.map_fst_toList_eq_keys, List.map_map]
    apply List.map_congr_left
    rintro ⟨key, weights⟩ h
    have hlookup := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp h
    simp only [Function.comp_apply, costOfKey, Std.ExtTreeMap.getD_eq_getD_getElem?,
      hlookup, Option.getD_some]
  simp only [preferredDurationCost, integerDifferenceCost, ← List.sum_ofFn]
  -- The array is the materialized tree traversal, so its finite sum is the list sum.
  change (List.ofFn (fun k : Fin (coalescedPreferences index preferences).size =>
    cost (coalescedPreferences index preferences)[k.val])).sum = ∑ k, cost (preferences k)
  have harray : List.ofFn (fun k : Fin (coalescedPreferences index preferences).size =>
      cost (coalescedPreferences index preferences)[k.val]) =
      table.toList.map (cost ∘ preferenceOfEntry) := by
    apply List.ext_getElem
    · simp [coalescedPreferences, table]
    · simp [coalescedPreferences, table]
  rw [harray, hentries, ← List.sum_toFinset costOfKey table.nodup_keys, hkeys,
    ← Finset.sum_fiberwise_of_maps_to (g := preferenceKey ∘ preferences)
      (s := Finset.univ) (t := preferenceKeys preferences)
      (fun _ hk => Finset.mem_image_of_mem _ hk)]
  refine Finset.sum_congr rfl fun key _ => ?_
  have h := (preferenceTable_lookup index preferences Finset.univ.val key).2
  simp only [costOfKey, table, Std.ExtTreeMap.getD_eq_getD_getElem?, h, cost, preferenceOfEntry,
    DurationPreference.penalty, ← Finset.sum_eq_multiset_sum, ← Finset.filter_val,
    Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Function.comp_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkey := (Finset.mem_filter.mp hk).2
  rw [← hkey]
  rfl

/-- Find an origin-zero schedule of minimum total weighted deviation for an integer STN.
An entry `D i j` bounds the difference from `i` to `j` above, with `⊤` for an absent bound.
If the positively weighted sides of all preferences are feasible together with the hard bounds,
return a zero-cost schedule directly from their closure.
Otherwise, try attaining the penalty floor from the hard closure when projecting the targets
changes at least one of them. If the trial does not yield a schedule, use signed cut descent
after dropping zero-weight preferences, self-loops, and preferences fixed by the hard closure.
Combine terms with identical ordered endpoints and target before descent.
Return `none` exactly when the hard bounds have no feasible schedule. -/
@[nospecialize]
def minimizePreferredDurationFromConstraints {V ι : Type*} [Fintype ι] {n : ℕ}
    (e : V ≃ Fin n) (D : Option V → Option V → WithTop ℤ)
    (preferences : ι → DurationPreference V) : Option (Option V → ℤ) :=
  let index := preferredTimePointIndex e
  let : DecidableEq V := e.decidableEq
  let : Fintype (Option V) := Fintype.ofEquiv (Fin (n + 1)) index.symm
  match close (tightenForZeroPenalty D preferences) (listAll index) with
  | .inr closed => some (originZeroSchedule closed)
  | .inl _ =>
    match close D (listAll index) with
    | .inl _ => none
    | .inr closed =>
      match tryProjectedClosure D closed preferences (listAll index) with
      | some projectedClosed => some (originZeroSchedule projectedClosed)
      | none =>
        let grouped := coalescedPreferences index (retainedPreferences closed preferences)
        minimizePreferredDurationSchedule e D
          (fun k : Fin grouped.size => grouped[k.val]) (originZeroSchedule closed)

/-- The solver fails exactly when the hard bounds are inconsistent. Its successful result is
feasible, has origin zero, and minimizes the total weighted deviation over all feasible schedules
with origin zero. -/
theorem minimizePreferredDurationFromConstraints_spec {V ι : Type*} [Fintype ι] {n : ℕ}
    (e : V ≃ Fin n) (D : Option V → Option V → WithTop ℤ)
    (preferences : ι → DurationPreference V) :
    match minimizePreferredDurationFromConstraints e D preferences with
    | none => ¬ ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s
    | some t => t none = 0 ∧ (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧
      ∀ u, u none = 0 → (distanceGraph D).IsFeasiblePotential (fun _ => True) u →
        preferredDurationCost preferences t ≤ preferredDurationCost preferences u := by
  let index := preferredTimePointIndex e
  let : DecidableEq V := e.decidableEq
  let : Fintype (Option V) := Fintype.ofEquiv (Fin (n + 1)) index.symm
  unfold minimizePreferredDurationFromConstraints
  dsimp only
  have hall := mem_listAll index
  cases hzeroClose : close (tightenForZeroPenalty D preferences) (listAll index) with
  | inr closed =>
    have ⟨hfeasible, hcost⟩ :=
      (isFeasiblePotential_tightenForZeroPenalty_iff D preferences _).mp
        (isFeasiblePotential_originZeroSchedule hall hzeroClose)
    exact ⟨add_neg_cancel _, hfeasible, fun u _ _ =>
      hcost ▸ preferredDurationCost_nonneg preferences u⟩
  | inl k =>
    cases hclose : close D (listAll index) with
    | inl j =>
      intro hfeasible
      obtain ⟨closed, hclosed⟩ :=
        (exists_isFeasiblePotential_iff_close_eq_inr hall).mp hfeasible
      rw [hclose] at hclosed
      contradiction
    | inr closed =>
      dsimp only
      have hclosed (s : Option V → ℤ) := (isFeasiblePotential_iff_of_close_eq_inr
        (s := s) hclose).mpr
      cases hprojected : tryProjectedClosure D closed preferences (listAll index) with
      | none =>
        have hzero : originZeroSchedule closed none = 0 := add_neg_cancel _
        let grouped := coalescedPreferences index (retainedPreferences closed preferences)
        obtain ⟨t, ht, horigin, hfeasible, hmin⟩ := minimizePreferredDurationSchedule_spec e D
          (fun k : Fin grouped.size => grouped[k.val]) (originZeroSchedule closed)
          (isFeasiblePotential_originZeroSchedule hall hclose)
        dsimp only
        rw [ht]
        refine ⟨horigin.trans hzero, hfeasible, fun u hu hufeasible => ?_⟩
        apply (preferredDurationCost_le_iff_retained (hclosed _ hfeasible)
          (hclosed _ hufeasible) preferences).mpr
        simpa only [grouped, preferredDurationCost_coalesced] using
          hmin u (hu.trans hzero.symm) hufeasible
      | some projectedClosed =>
        unfold tryProjectedClosure at hprojected
        dsimp only at hprojected
        split at hprojected
        · have ⟨hfeasible, hcost⟩ := (isFeasiblePotential_tightenForZeroPenalty_iff D
            (fun k => projectPreference closed (preferences k)) _).mp
            (isFeasiblePotential_originZeroSchedule hall (Sum.getRight?_eq_some_iff.mp hprojected))
          refine ⟨add_neg_cancel _, hfeasible, fun u _ hu => ?_⟩
          rw [preferredDurationCost_eq_project_add (hclosed _ hfeasible),
            preferredDurationCost_eq_project_add (hclosed _ hu), hcost, zero_add]
          exact le_add_of_nonneg_left (preferredDurationCost_nonneg _ _)
        · contradiction

end

section Examples

-- The first event must lie in [2, 4]. The second event is disconnected.
private def durationWindow : Option (Fin 2) → Option (Fin 2) → WithTop ℤ
  | none, some 0 => 4
  | some 0, none => (-2 : ℤ)
  | _, _ => ⊤

private def laterPreference : Fin 1 → DurationPreference (Fin 2) :=
  fun _ => ⟨none, some 0, 5, 2, 1⟩

-- All-zero times violate the lower bound.
private example : ¬ (distanceGraph durationWindow).IsFeasiblePotential (fun _ => True)
    (fun _ => 0) := by
  intro h
  have hbound := isFeasiblePotential_distanceGraph_iff.mp h (some 0) none
  exact (by decide : ¬ ((0 : WithTop ℤ) ≤ (0 : ℤ) + durationWindow (some 0) none)) hbound

-- The closest feasible time to five is four, with two units of penalty.
/-- info: some (0, 4, 2) -/
#guard_msgs in
#eval (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 2))
    durationWindow laterPreference).map
    (fun t => (t none, t (some 0), preferredDurationCost laterPreference t))

private def attainableFloorPreferences : Fin 2 → DurationPreference (Fin 2) :=
  ![laterPreference 0, ⟨none, some 1, -3, 1, 1⟩]

-- The first preference incurs a penalty of two, and the disconnected event can reach its target.
private example :
    let pivots := listAll (preferredTimePointIndex (Equiv.refl (Fin 2)))
    (close (tightenForZeroPenalty durationWindow attainableFloorPreferences) pivots).isRight =
        false ∧
      ((close durationWindow pivots).getRight?.bind fun closed =>
        tryProjectedClosure durationWindow closed attainableFloorPreferences pivots).isSome =
        true := by
  decide

/-- info: some (0, 4, -3, 2) -/
#guard_msgs in
#eval (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 2))
    durationWindow attainableFloorPreferences).map
    (fun t => (t none, t (some 0), t (some 1), preferredDurationCost attainableFloorPreferences t))

-- One finite bound clips in its own direction. Self-loops always project to zero.
private example :
    let closed : Option (Fin 1) → Option (Fin 1) → WithTop ℤ :=
      fun i j => if i = j then 7 else if i = none then 4 else ⊤
    let self : DurationPreference (Fin 1) := ⟨some 0, some 0, 2, 1, 1⟩
    (projectPreference closed ⟨none, some 0, 5, 1, 1⟩).target = 4 ∧
      (projectPreference closed ⟨some 0, none, -5, 1, 1⟩).target = -4 ∧
      (projectPreference closed self).target = 0 ∧
      (projectPreference (fun _ _ => ⊤) self).target = 0 := by
  decide

private def oneSidedPreference : Fin 1 → DurationPreference (Fin 2) :=
  fun _ => ⟨none, some 0, 3, 2, 0⟩

private example : (close (tightenForZeroPenalty durationWindow oneSidedPreference)
    (listAll (preferredTimePointIndex (Equiv.refl (Fin 2))))).isRight = true := by decide

-- The first event is delayed to three at zero cost, with the second event disconnected.
/-- info: some (0, 3, 0) -/
#guard_msgs in
#eval (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 2))
    durationWindow oneSidedPreference).map
    (fun t => (t none, t (some 0), preferredDurationCost oneSidedPreference t))

-- The hard window is feasible, but the preferences ask for time at least four and at most two.
private def incompatiblePreferences : Fin 2 → DurationPreference (Fin 2) :=
  ![⟨none, some 0, 4, 2, 0⟩, ⟨none, some 0, 2, 0, 1⟩]

private example : (close (tightenForZeroPenalty durationWindow incompatiblePreferences)
    (listAll (preferredTimePointIndex (Equiv.refl (Fin 2))))).isRight = false := by decide

/-- info: some (0, 4, 2) -/
#guard_msgs in
#eval (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 2))
    durationWindow incompatiblePreferences).map
    (fun t => (t none, t (some 0), preferredDurationCost incompatiblePreferences t))

private def incompatibleProjectedPreferences : Fin 3 → DurationPreference (Fin 2) :=
  ![laterPreference 0, incompatiblePreferences 0, incompatiblePreferences 1]

private example :
    let pivots := listAll (preferredTimePointIndex (Equiv.refl (Fin 2)))
    let result := (close durationWindow pivots).getRight?.map fun closed =>
      let target := (projectPreference closed (incompatibleProjectedPreferences 0)).target
      let trial := tryProjectedClosure durationWindow closed incompatibleProjectedPreferences pivots
      (target, trial.isNone)
    result = some (4, true) := by
  decide

/-- info: some (0, 4, 4) -/
#guard_msgs in
#eval (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 2))
    durationWindow incompatibleProjectedPreferences).map
    (fun t => (t none, t (some 0), preferredDurationCost incompatibleProjectedPreferences t))

private def rigidFallbackWindow : Option (Fin 2) → Option (Fin 2) → WithTop ℤ
  | none, some 1 => 3
  | some 1, none => (-3 : ℤ)
  | i, j => durationWindow i j

private def rigidFallbackPreferences : Fin 4 → DurationPreference (Fin 2) :=
  ![incompatiblePreferences 0, incompatiblePreferences 1, ⟨none, some 0, 4, 1, 4⟩,
    ⟨none, some 1, 5, 2, 1⟩]

-- An empty preference family produces an empty array and zero cost.
private example :
    let grouped := coalescedPreferences (preferredTimePointIndex (Equiv.refl (Fin 0)))
      (Fin.elim0 : Fin 0 → DurationPreference (Fin 0))
    grouped.size = 0 ∧
      preferredDurationCost (fun k : Fin grouped.size => grouped[k.val]) (fun _ => 0) = 0 := by
  decide

-- Changing only the target or swapping the endpoints gives a separate group.
private example :
    let preferences : Fin 4 → DurationPreference (Fin 2) :=
      ![incompatiblePreferences 0, incompatiblePreferences 1, rigidFallbackPreferences 2,
        ⟨some 0, none, 4, 5, 6⟩]
    let grouped := coalescedPreferences (preferredTimePointIndex (Equiv.refl (Fin 2))) preferences
    grouped.size = 3 ∧ ∀ k : Fin grouped.size,
      let p := grouped[k.val]
      (p.src, p.dst, p.target, p.belowWeight, p.aboveWeight) =
        (if p.src = some 0 then (some 0, none, 4, 5, 6)
         else if p.target = 2 then (none, some 0, 2, 0, 1)
         else (none, some 0, 4, 3, 4)) ∧
        ∀ j : Fin grouped.size, preferenceKey grouped[j.val] = preferenceKey p → j = k := by
  decide

-- Both closure trials fail. The fallback groups the three retained preferences into two.
-- The fixed difference contributes four to the full cost.
private example :
    let pivots := listAll (preferredTimePointIndex (Equiv.refl (Fin 2)))
    (close (tightenForZeroPenalty rigidFallbackWindow rigidFallbackPreferences) pivots).isRight =
        false ∧
      (close rigidFallbackWindow pivots).getRight?.map (fun closed =>
        let ids := (Finset.univ :
          Finset {k // ¬ omitPreference closed (rigidFallbackPreferences k)})
        let trial := tryProjectedClosure rigidFallbackWindow closed rigidFallbackPreferences pivots
        (trial.isNone, ids.map (Function.Embedding.subtype _),
          (coalescedPreferences (preferredTimePointIndex (Equiv.refl (Fin 2)))
            (retainedPreferences closed rigidFallbackPreferences)).size)) =
          some (true, ({0, 1, 2} : Finset (Fin 4)), 2) := by
  decide

/-- info: some (0, 4, 3, 6) -/
#guard_msgs in
#eval (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 2))
    rigidFallbackWindow rigidFallbackPreferences).map
    (fun t => (t none, t (some 0), t (some 1), preferredDurationCost rigidFallbackPreferences t))

-- A one-sided window keeps the charged preference. A disconnected uncharged preference
-- and a charged self-loop leave an empty family when considered on their own.
private example :
    let D : Option (Fin 2) → Option (Fin 2) → WithTop ℤ :=
      fun i j => if i = none ∧ j = some 0 then 4 else ⊤
    let charged : DurationPreference (Fin 2) := ⟨none, some 0, 5, 1, 1⟩
    let constant : Fin 2 → DurationPreference (Fin 2) :=
      ![⟨none, some 1, 5, 0, 0⟩, ⟨some 1, some 1, 2, 1, 1⟩]
    let pivots := listAll (preferredTimePointIndex (Equiv.refl (Fin 2)))
    (close D pivots).getRight?.map (fun closed =>
      (decide (omitPreference closed charged),
        Fintype.card {k // ¬ omitPreference closed (constant k)})) = some (false, 0) := by
  decide

-- Repeated endpoints keep the strongest bound, and the uncharged preference adds no entry.
private example :
    let preferences : Fin 3 → DurationPreference (Fin 2) :=
      ![⟨none, some 0, 3, 2, 0⟩, ⟨none, some 0, 1, 1, 0⟩, ⟨none, some 1, -9, 0, 0⟩]
    let tightened := tightenForZeroPenalty (fun _ _ => ⊤) preferences
    tightened (some 0) none = (-3 : ℤ) ∧ tightened none (some 0) = ⊤ ∧
      tightened none (some 1) = ⊤ ∧ tightened (some 1) none = ⊤ := by
  decide

-- The reversed lower bound wins at positive targets, and the upper bound wins at negative ones.
private example :
    let preferences : Fin 2 → DurationPreference (Fin 2) :=
      ![⟨some 0, some 0, 2, 1, 1⟩, ⟨some 1, some 1, -3, 1, 1⟩]
    let tightened := tightenForZeroPenalty (fun _ _ => ⊤) preferences
    tightened (some 0) (some 0) = (-2 : ℤ) ∧ tightened (some 1) (some 1) = (-3 : ℤ) := by
  decide

-- Changing the upper bound to one makes the two bounds inconsistent.
private def inconsistentWindow : Option (Fin 2) → Option (Fin 2) → WithTop ℤ
  | none, some 0 => 1
  | i, j => durationWindow i j

private example : (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 2))
    inconsistentWindow laterPreference).isNone = true := by decide

-- The origin is still a pivot when there are no events or preferences.
private example : (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 0)) (fun _ _ => ⊤)
    (Fin.elim0 : Fin 0 → DurationPreference (Fin 0))).map (fun t => t none) = some 0 := by
  have hspec := minimizePreferredDurationFromConstraints_spec (Equiv.refl (Fin 0))
    (fun _ _ => ⊤) (Fin.elim0 : Fin 0 → DurationPreference (Fin 0))
  split at hspec <;> rename_i hresult
  · exact (hspec ⟨fun _ => 0, isFeasiblePotential_distanceGraph_iff.mpr (by simp)⟩).elim
  · rw [hresult]
    exact congrArg some hspec.1

private example : (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 0)) (fun _ _ => -1)
    (Fin.elim0 : Fin 0 → DurationPreference (Fin 0))).isNone = true := by decide

end Examples

end Cslib.Algorithms.TemporalNetworks
