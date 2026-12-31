/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.Indexed
public import CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Minimum cuts for signed subset moves on integer schedules

This independent formulation of a fixed-sign subset step uses the integer objective and
distance-graph constraints of `DifferenceCostDescent`. The cut source is an extra vertex.
The sink represents the fixed origin, and the free events on the source side are moved.

For a penalty at duration `z`, let `a = ψ (z + q) - ψ z` and `b = ψ (z - q) - ψ z`.
With membership indicators `x`, the penalty change is the sum of the two unary terms
`a * x_dst - a * x_src` and a capacity `a + b` on the tail-only crossing. A negative
unary coefficient contributes a constant offset through its source terminal arc. The
hard arcs encode only saturated bounds, with capacity one greater than all ordinary
capacities combined.

## Main definitions

* `differenceCostCutNetwork` constructs the indexed integral network.
* `differenceCostMoveOfCut` reads its source-side free events.

## Main results

* `differenceCostCut_encoding` characterizes feasibility by the capacity threshold and
  gives the exact capacity of each feasible move, including the common offset.
* `differenceCostCut_decode_minimum` makes any minimum cut a feasible least-delta move
  of the fixed sign. `differenceCostCut_exists_minimum` supplies a minimum cut.

## References

[Murota, *Discrete Convex Analysis*][Murota2003], §10.3.1, pp. 305–307, gives background
on signed subset steps. The delta here equals the full integer cost difference, which
is also the quantity computed by the private `crossingScore` in `DifferenceCostDescent`.
Executable integration would require choosing and connecting a cut solver to a descent
routine and proving the resulting step selection and termination.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.Lean.MaxFlow Cslib.Algorithms.ShortestPaths
open scoped BigOperators

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
variable (D : Option V → Option V → WithTop ℤ)
variable (src dst : ι → Option V) (penalty : ι → ℤ → ℤ) (s : Option V → ℤ) (q : ℤ)

/-- Arc identifiers of the move network. The first summand indexes the penalty crossing and
its two unary arcs separately for each penalty. The second indexes the ordered hard bounds. -/
abbrev DifferenceCostCutArc (V ι : Type*) := (ι ⊕ (ι ⊕ ι)) ⊕ (Option V × Option V)

private def slope (i : ι) : ℤ :=
  let z := s (dst i) - s (src i)
  penalty i (z + q) - penalty i z

private def unaryTail (w : ℤ) (v : Option V) : Option (Option V) :=
  if w < 0 then none else some v

private def unaryHead (w : ℤ) (v : Option V) : Option (Option V) :=
  if w < 0 then some v else some none

private def ordinary (src dst : ι → Option V) (penalty : ι → ℤ → ℤ) (s : Option V → ℤ)
    (q : ℤ) : IndexedNetwork (Option (Option V)) (ι ⊕ (ι ⊕ ι)) where
  s := none
  t := some none
  tail
    | .inl i => some (src i)
    | .inr (.inl i) => unaryTail (slope src dst penalty s q i) (dst i)
    | .inr (.inr i) => unaryTail (-slope src dst penalty s q i) (src i)
  head
    | .inl i => some (dst i)
    | .inr (.inl i) => unaryHead (slope src dst penalty s q i) (dst i)
    | .inr (.inr i) => unaryHead (-slope src dst penalty s q i) (src i)
  cap
    | .inl i => (slope src dst penalty s q i + slope src dst penalty s (-q) i).toNat
    | .inr (.inl i) => (slope src dst penalty s q i).natAbs
    | .inr (.inr i) => (-slope src dst penalty s q i).natAbs

/-- The common offset added to the integer move delta. Each penalty contributes the sum
of the magnitudes of its negative unary coefficients. -/
def differenceCostCutOffset : ℤ :=
  ∑ i, ((slope src dst penalty s q i).natAbs : ℤ)

/-- One more than the sum of all ordinary arc capacities. A violated hard bound contributes
at least this much to the cut. -/
def differenceCostCutThreshold : ℕ :=
  (∑ e, (ordinary src dst penalty s q).cap e) + 1

private def hardTail (q : ℤ) (p : Option V × Option V) : Option (Option V) :=
  some (if q = 1 then p.2 else p.1)

private def hardHead (q : ℤ) (p : Option V × Option V) : Option (Option V) :=
  some (if q = 1 then p.1 else p.2)

/-- The network for a unit move of sign `q`. The source is `none`, the sink (the
schedule origin) is `some none`, and each free event `v` is represented by `some (some v)`. -/
def differenceCostCutNetwork : IndexedNetwork (Option (Option V)) (DifferenceCostCutArc V ι) where
  s := none
  t := some none
  tail := Sum.elim (ordinary src dst penalty s q).tail (hardTail q)
  head := Sum.elim (ordinary src dst penalty s q).head (hardHead q)
  cap := Sum.elim (ordinary src dst penalty s q).cap fun p =>
    if D p.1 p.2 = ↑(s p.2 - s p.1) then differenceCostCutThreshold src dst penalty s q else 0

omit [Fintype V] [DecidableEq V] in
/-- The source terminal is the extra vertex, distinct from all schedule vertices. -/
@[simp] theorem differenceCostCutNetwork_source :
    (differenceCostCutNetwork D src dst penalty s q).s = none := by
  unfold differenceCostCutNetwork
  rfl

omit [Fintype V] [DecidableEq V] in
/-- The sink terminal represents the fixed schedule origin. -/
@[simp] theorem differenceCostCutNetwork_sink :
    (differenceCostCutNetwork D src dst penalty s q).t = some none := by
  unfold differenceCostCutNetwork
  rfl

/-- Decode the free events on the source side of a cut. -/
def differenceCostMoveOfCut (C : Finset (Option (Option V))) : Finset V :=
  Finset.univ.filter fun v => some (some v) ∈ C

/-- A free event is decoded exactly when its vertex lies on the source side. -/
@[simp] theorem mem_differenceCostMoveOfCut {C : Finset (Option (Option V))} {v : V} :
    v ∈ differenceCostMoveOfCut C ↔ some (some v) ∈ C := by
  simp only [differenceCostMoveOfCut, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Move the selected free events by `q`, leaving the origin fixed. -/
@[expose] def differenceCostMove (S : Finset V) : Option V → ℤ
  | none => s none
  | some v => s (some v) + if v ∈ S then q else 0

/-- Integer cost of the moved schedule minus integer cost of the original schedule,
before testing the hard bounds. -/
@[expose] def differenceCostMoveDelta (S : Finset V) : ℤ :=
  (∑ i, penalty i (differenceCostMove s q S (dst i) - differenceCostMove s q S (src i))) -
    ∑ i, penalty i (s (dst i) - s (src i))

private def eventEmbedding : V ↪ Option (Option V) :=
  ⟨fun v => some (some v), fun _ _ h => Option.some.inj (Option.some.inj h)⟩

private def moveCut (S : Finset V) : Finset (Option (Option V)) :=
  insert none (S.map eventEmbedding)

private theorem moveCut_isCut (S : Finset V) :
    (differenceCostCutNetwork D src dst penalty s q).aggregate.IsCut (moveCut S) := by
  change none ∈ moveCut S ∧ some none ∉ moveCut S
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  simp only [moveCut, Finset.mem_insert, Option.some_ne_none, false_or]
  intro h
  obtain ⟨v, _, hv⟩ := Finset.mem_map.mp h
  change some (some v) = some none at hv
  simp at hv

private theorem moveOf_moveCut (S : Finset V) : differenceCostMoveOfCut (moveCut S) = S := by
  ext v
  simp only [mem_differenceCostMoveOfCut, moveCut,
    Finset.mem_insert, Option.some_ne_none, false_or]
  exact Finset.mem_map' eventEmbedding

private theorem move_of_cut (C : Finset (Option (Option V))) (ht : some none ∉ C) (v : Option V) :
    differenceCostMove s q (differenceCostMoveOfCut C) v =
      s v + (if some v ∈ C then q else 0) := by
  cases v <;> simp [differenceCostMove, ht]

private def cutTerm {E : Type*} (N : IndexedNetwork (Option (Option V)) E)
    (C : Finset (Option (Option V))) (e : E) : ℕ :=
  if N.tail e ∈ C ∧ N.head e ∉ C then N.cap e else 0

omit [Fintype V] in
private theorem cutCapacity_eq_sum_cutTerm {E : Type*} [Fintype E]
    (N : IndexedNetwork (Option (Option V)) E) (C : Finset (Option (Option V))) :
    N.cutCapacity C = ∑ e, cutTerm N C e := by
  unfold IndexedNetwork.cutCapacity Multidigraph.outArcs
  rw [Finset.sum_filter]
  rfl

private theorem capacity_split (C : Finset (Option (Option V))) :
    let N := differenceCostCutNetwork D src dst penalty s q
    N.cutCapacity C = (ordinary src dst penalty s q).cutCapacity C + ∑ p, cutTerm N C (.inr p) := by
  dsimp only
  simp only [cutCapacity_eq_sum_cutTerm, Fintype.sum_sum_type]
  rfl

private theorem bound_iff (C : Finset (Option (Option V))) (ht : some none ∉ C)
    {q : ℤ} (hq : q = 1 ∨ q = -1) (u v : Option V)
    (hs : (s v : WithTop ℤ) ≤ s u + D u v) :
    let t := differenceCostMove s q (differenceCostMoveOfCut C)
    (t v : WithTop ℤ) ≤ t u + D u v ↔
      ¬ (D u v = ↑(s v - s u) ∧ hardTail q (u, v) ∈ C ∧ hardHead q (u, v) ∉ C) := by
  dsimp only
  rw [move_of_cut s q C ht, move_of_cut s q C ht]
  cases hD : D u v with
  | top => simp
  | coe w =>
    rw [hD, ← WithTop.coe_add, WithTop.coe_le_coe] at hs
    simp only [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_inj]
    rcases hq with rfl | rfl <;>
      by_cases hu : some u ∈ C <;> by_cases hv : some v ∈ C <;>
      simp [hardTail, hardHead, hu, hv] <;> omega

private theorem hard_zero_iff (C : Finset (Option (Option V))) (ht : some none ∉ C)
    (hq : q = 1 ∨ q = -1) (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (p : Option V × Option V) :
    cutTerm (differenceCostCutNetwork D src dst penalty s q) C (.inr p) = 0 ↔
      let t := differenceCostMove s q (differenceCostMoveOfCut C)
      (t p.2 : WithTop ℤ) ≤ t p.1 + D p.1 p.2 := by
  have hb := (isFeasiblePotential_distanceGraph_iff.mp hs) p.1 p.2
  obtain ⟨u, v⟩ := p
  have hbound := bound_iff D s C ht hq u v hb
  dsimp only at hbound ⊢
  rw [hbound]
  by_cases hsat : D u v = ↑(s v - s u) <;>
    by_cases hcross : hardTail q (u, v) ∈ C ∧ hardHead q (u, v) ∉ C <;>
    simp [cutTerm, differenceCostCutNetwork, hsat, hcross, differenceCostCutThreshold]

private theorem below_threshold (C : Finset (Option (Option V))) (ht : some none ∉ C)
    (hq : q = 1 ∨ q = -1) (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s) :
    let N := differenceCostCutNetwork D src dst penalty s q
    N.cutCapacity C < differenceCostCutThreshold src dst penalty s q ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True)
        (differenceCostMove s q (differenceCostMoveOfCut C)) := by
  dsimp only
  rw [capacity_split D src dst penalty s q C, isFeasiblePotential_distanceGraph_iff]
  constructor
  · intro h u v
    apply (hard_zero_iff D src dst penalty s q C ht hq hs (u, v)).mp
    by_contra hn
    let N := differenceCostCutNetwork D src dst penalty s q
    have hterm : cutTerm N C (.inr (u, v)) = differenceCostCutThreshold src dst penalty s q := by
      by_cases hsat : D u v = ↑(s v - s u) <;>
        by_cases hcross : hardTail q (u, v) ∈ C ∧ hardHead q (u, v) ∉ C <;>
        simp_all [N, cutTerm, differenceCostCutNetwork]
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun p => cutTerm N C (.inr p)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (u, v))
    rw [hterm] at hle
    change _ + (∑ p, cutTerm N C (.inr p)) < _ at h
    omega
  · intro h
    have hz : ∀ p, cutTerm (differenceCostCutNetwork D src dst penalty s q) C (.inr p) = 0 :=
      fun p => (hard_zero_iff D src dst penalty s q C ht hq hs p).mpr (h p.1 p.2)
    simp only [hz, Finset.sum_const_zero, add_zero, differenceCostCutThreshold]
    apply Nat.lt_succ_of_le
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

omit [Fintype V] [DecidableEq V] [Fintype ι] in
private theorem slope_add_nonneg (hq : q = 1 ∨ q = -1)
    (hpenalty : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z) (i : ι) :
    0 ≤ slope src dst penalty s q i + slope src dst penalty s (-q) i := by
  let z := s (dst i) - s (src i)
  have h := hpenalty i (show z - 1 ≤ z by omega)
  change penalty i (z - 1 + 1) - penalty i (z - 1) ≤ penalty i (z + 1) - penalty i z at h
  rw [sub_add_cancel] at h
  rcases hq with rfl | rfl <;>
    change 0 ≤ (penalty i (z + _) - penalty i z) + (penalty i (z + _) - penalty i z)
  · rw [← sub_eq_add_neg]
    omega
  · rw [neg_neg, ← sub_eq_add_neg]
    omega

omit [Fintype V] in
private theorem unary_value (C : Finset (Option (Option V))) (hs : none ∈ C)
    (ht : some none ∉ C) (v : Option V) (w : ℤ) :
    ((if unaryTail w v ∈ C ∧ unaryHead w v ∉ C then w.natAbs else 0 : ℕ) : ℤ) =
      (if some v ∈ C then w else 0) + ((-w).toNat : ℤ) := by
  by_cases hw : w < 0
  · have hw' : 0 ≤ -w := by omega
    by_cases hv : some v ∈ C <;>
      simp [unaryTail, unaryHead, hw, hs, hv, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hw),
        Int.toNat_of_nonneg hw']
  · have hw' : 0 ≤ w := by omega
    have hz : (-w).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    by_cases hv : some v ∈ C <;>
      simp [unaryTail, unaryHead, hw, ht, hv, hz, Int.natAbs_of_nonneg hw']

private theorem ordinary_value (C : Finset (Option (Option V))) (hs : none ∈ C)
    (ht : some none ∉ C) (hq : q = 1 ∨ q = -1)
    (hpenalty : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z) :
    ((ordinary src dst penalty s q).cutCapacity C : ℤ) =
      differenceCostMoveDelta src dst penalty s q (differenceCostMoveOfCut C) +
        differenceCostCutOffset src dst penalty s q := by
  simp only [cutCapacity_eq_sum_cutTerm, Fintype.sum_sum_type, Nat.cast_add, Nat.cast_sum,
    differenceCostMoveDelta,
    differenceCostCutOffset, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [cutTerm, ordinary]
  rw [unary_value C hs ht, unary_value C hs ht, move_of_cut s q C ht, move_of_cut s q C ht]
  have hnonneg := Int.toNat_of_nonneg (slope_add_nonneg src dst penalty s q hq hpenalty i)
  let a := slope src dst penalty s q i
  have hoff : ((-a).toNat : ℤ) + (a.toNat : ℤ) = a.natAbs := by omega
  by_cases hu : some (src i) ∈ C <;> by_cases hv : some (dst i) ∈ C
  all_goals
    simp only [hu, hv, not_true_eq_false, not_false_eq_true, and_true, and_false,
      ite_true, ite_false, Nat.cast_zero, Int.neg_neg, hnonneg]
    have hdiff (x y : ℤ) : s (dst i) + x - (s (src i) + y) =
        s (dst i) - s (src i) + (x - y) := by omega
    rw [hdiff]
    simp only [sub_self, add_zero, sub_zero, zero_sub]
    simp only [slope, a] at hoff ⊢
    omega

/-- A cut encodes a feasible move exactly when its capacity is below the hard-arc
threshold. For a feasible move, capacity is the integer cost delta plus the common offset. -/
theorem differenceCostCut_encoding {C : Finset (Option (Option V))}
    (hC : (differenceCostCutNetwork D src dst penalty s q).aggregate.IsCut C)
    (hq : q = 1 ∨ q = -1) (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hpenalty : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z) :
    let N := differenceCostCutNetwork D src dst penalty s q
    let S := differenceCostMoveOfCut C
    let feasible := (distanceGraph D).IsFeasiblePotential (fun _ => True) (differenceCostMove s q S)
    (N.cutCapacity C < differenceCostCutThreshold src dst penalty s q ↔ feasible) ∧
    (feasible → (N.cutCapacity C : ℤ) =
      differenceCostMoveDelta src dst penalty s q S +
        differenceCostCutOffset src dst penalty s q) := by
  have hlt := below_threshold D src dst penalty s q C hC.2 hq hs
  refine ⟨hlt, fun hf => ?_⟩
  have hz p : cutTerm (differenceCostCutNetwork D src dst penalty s q) C (.inr p) = 0 :=
    (hard_zero_iff D src dst penalty s q C hC.2 hq hs p).mpr
      (isFeasiblePotential_distanceGraph_iff.mp hf p.1 p.2)
  simp only [capacity_split D src dst penalty s q C, hz, Finset.sum_const_zero, add_zero]
  exact ordinary_value src dst penalty s q C hC.1 hC.2 hq hpenalty

/-- Any minimum cut decodes to a feasible move of least integer cost delta among all
feasible subsets moved by `q`. The origin retains its initial value, so this applies in
particular to schedules anchored at zero. -/
theorem differenceCostCut_decode_minimum {C : Finset (Option (Option V))}
    (hC : (differenceCostCutNetwork D src dst penalty s q).aggregate.IsCut C)
    (hmin : ∀ T, (differenceCostCutNetwork D src dst penalty s q).aggregate.IsCut T →
      (differenceCostCutNetwork D src dst penalty s q).cutCapacity C ≤
        (differenceCostCutNetwork D src dst penalty s q).cutCapacity T)
    (hq : q = 1 ∨ q = -1) (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hpenalty : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z) :
    let S := differenceCostMoveOfCut C
    (distanceGraph D).IsFeasiblePotential (fun _ => True) (differenceCostMove s q S) ∧
      ∀ T : Finset V, (distanceGraph D).IsFeasiblePotential (fun _ => True)
        (differenceCostMove s q T) →
        differenceCostMoveDelta src dst penalty s q S ≤
          differenceCostMoveDelta src dst penalty s q T := by
  have henc := differenceCostCut_encoding D src dst penalty s q hC hq hs hpenalty
  have hcut T := moveCut_isCut D src dst penalty s q T
  have hencode T := differenceCostCut_encoding D src dst penalty s q (hcut T) hq hs hpenalty
  have hempty : differenceCostMove s q (∅ : Finset V) = s := by
    funext v
    cases v <;> simp [differenceCostMove]
  have hlt := (hencode ∅).1.mpr (by rwa [moveOf_moveCut, hempty])
  have hf := henc.1.mp ((hmin _ (hcut ∅)).trans_lt hlt)
  refine ⟨hf, fun T hT => ?_⟩
  have hcost := (hencode T).2 (by rwa [moveOf_moveCut])
  rw [moveOf_moveCut] at hcost
  have hle := Int.ofNat_le.mpr (hmin _ (hcut T))
  rw [henc.2 hf, hcost] at hle
  omega

/-- The indexed network for a fixed-sign subset move has an attained minimum cut. -/
theorem differenceCostCut_exists_minimum :
    let N := differenceCostCutNetwork D src dst penalty s q
    ∃ C, N.aggregate.IsCut C ∧
      ∀ T, N.aggregate.IsCut T → N.cutCapacity C ≤ N.cutCapacity T := by
  let N := differenceCostCutNetwork D src dst penalty s q
  obtain ⟨_, C, hC, _, hmin, _⟩ := N.exists_maxFlow_eq_minCut (by intro h; cases h)
  exact ⟨C, hC, hmin⟩

-- Two parallel penalties give distinct negative coefficients at the free event.
private example :
    let D : Option Unit → Option Unit → WithTop ℤ := fun _ _ => ⊤
    let src : Bool → Option Unit := fun _ => none
    let dst : Bool → Option Unit := fun _ => some ()
    let penalty : Bool → ℤ → ℤ := fun i z => if i then -2 * z else -z
    let s : Option Unit → ℤ := fun _ => 0
    let N := differenceCostCutNetwork D src dst penalty s 1
    differenceCostCutOffset src dst penalty s 1 = 3 ∧
      N.cutCapacity {none} = 3 ∧ N.cutCapacity {none, some (some ())} = 0 ∧
      differenceCostMoveDelta src dst penalty s 1 {()} = -3 := by decide

-- At the tight false-to-true bound, the forbidden singleton switches with the sign.
private example :
    let D : Option Bool → Option Bool → WithTop ℤ := fun u v =>
      if u = some false ∧ v = some true then 0 else ⊤
    let N (q : ℤ) := differenceCostCutNetwork D (ι := Fin 0)
      (fun _ => none) (fun _ => none) (fun _ _ => 0) (fun _ => 0) q
    (N 1).cutCapacity {none, some (some true)} = 1 ∧
      (N 1).cutCapacity {none, some (some false)} = 0 ∧
      (N (-1)).cutCapacity {none, some (some false)} = 1 ∧
      (N (-1)).cutCapacity {none, some (some true)} = 0 := by decide

-- With no free events or penalties the source-only cut decodes to the empty move.
private example :
    let D : Option (Fin 0) → Option (Fin 0) → WithTop ℤ := fun _ _ => ⊤
    let src : Fin 0 → Option (Fin 0) := fun _ => none
    let dst : Fin 0 → Option (Fin 0) := fun _ => none
    let penalty : Fin 0 → ℤ → ℤ := fun _ _ => 0
    let s : Option (Fin 0) → ℤ := fun _ => 0
    let N := differenceCostCutNetwork D src dst penalty s 1
    N.cutCapacity {none} = 0 ∧ differenceCostCutThreshold src dst penalty s 1 = 1 ∧
      differenceCostMoveOfCut ({none} : Finset (Option (Option (Fin 0)))) = ∅ := by decide

-- A quadratic penalty creates positive crossing capacity on the soft loop, and the
-- tight hard loop has positive capacity as well. Neither loop crosses any cut.
private example :
    let D : Option Bool → Option Bool → WithTop ℤ := fun u v =>
      if u = some true ∧ v = some true then 0 else ⊤
    let src : Bool → Option Bool := some
    let dst : Bool → Option Bool := fun _ => some true
    let penalty : Bool → ℤ → ℤ := fun _ z => z * z
    let s : Option Bool → ℤ := fun _ => 0
    let N := differenceCostCutNetwork D src dst penalty s 1
    N.cap (.inl (.inl true)) = 2 ∧ N.cap (.inr (some true, some true)) = 9 ∧
      N.cutCapacity {none} = 2 ∧
      N.cutCapacity {none, some (some false)} = 3 ∧
      N.cutCapacity {none, some (some true)} = 3 ∧
      N.cutCapacity {none, some (some false), some (some true)} = 2 := by decide

end Cslib.Algorithms.TemporalNetworks
