/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistanceRealization
public import Mathlib.Data.Finset.Lattice.Fold
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
import CslibFrontier.Foundations.Algebra.Order.WithTop
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Graphs with hubs

A *hub* is an auxiliary vertex with arcs from and to the given vertices only. An arc from `i` to `j`
can be replaced by a way through a hub. This file says when a graph with hubs has given shortest
distances between the other vertices.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.hubGraph`: a graph with hubs, and no arcs between them.

## Main results

* `isDistanceRealization_hubGraph_iff`: eliminating the hubs replaces the arcs by the smallest of
  their weights and the (min,+) product of the weights into and out of the hubs.
* `IsShortestDistanceMatrix.isDistanceRealization_hubGraph`: if no way through a single hub is
  shorter than the distance between its ends, then all arcs that are covered by a way through a hub
  may be removed together. Nothing needs to be checked about ways through several hubs, about cycles
  or about the order of the removals. Both conditions on the new arcs are also necessary, because
  the shortest distances in `isDistanceRealization_hubGraph_iff` lie below the weights.
* `ncard_hubGraph`: the number of arcs.

With one arc for each way through a hub, the number of arcs can only drop if some hub is on shortest
paths for more pairs than it has arcs. For Boolean matrices, Nechiporuk's theorem says that this
needs two rows and two columns with four entries `true`. An example shows that the corresponding
statement for weights is wrong: one hub can save an arc although no two sources and two sinks
satisfy `M i j + M k l = M i l + M k j`. There, the pairs of sources and sinks with a shortest path
through the hub form a graph without cycles of length four, but with more edges than vertices.

If the vertices of `hubGraph` are only sources and sinks, then this is a factorization of a matrix
over the (min,+) semiring; see `CslibFrontier.Algorithms.Lean.Assignment.TropicalRankRealization`.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V K G : Type*}

/-- The graph with the arcs `A` on `V`, and for each hub `k : K` an arc of weight `X i k` from `i`
to `k` and one of weight `Y k j` from `k` to `j`. There are no arcs between hubs. -/
@[expose] def hubGraph (A : V → V → WithTop G) (X : V → K → WithTop G) (Y : K → V → WithTop G) :
    V ⊕ K → V ⊕ K → WithTop G
  | .inl i, .inl j => A i j
  | .inl i, .inr k => X i k
  | .inr k, .inl j => Y k j
  | .inr _, .inr _ => ⊤

/-- The arcs of a graph with hubs. -/
theorem ncard_hubGraph [Finite V] [Finite K] (A : V → V → WithTop G) (X : V → K → WithTop G)
    (Y : K → V → WithTop G) : {e : (V ⊕ K) × (V ⊕ K) | hubGraph A X Y e.1 e.2 ≠ ⊤}.ncard =
      {e : V × V | A e.1 e.2 ≠ ⊤}.ncard + {e : V × K | X e.1 e.2 ≠ ⊤}.ncard +
        {e : K × V | Y e.1 e.2 ≠ ⊤}.ncard := by
  have h : {e : (V ⊕ K) × (V ⊕ K) | hubGraph A X Y e.1 e.2 ≠ ⊤} =
      Prod.map .inl .inl '' {e : V × V | A e.1 e.2 ≠ ⊤} ∪
        Prod.map .inl .inr '' {e : V × K | X e.1 e.2 ≠ ⊤} ∪
          Prod.map .inr .inl '' {e : K × V | Y e.1 e.2 ≠ ⊤} := by
    ext ⟨_ | _, _ | _⟩ <;> simp [hubGraph]
  rw [h, Set.ncard_union_eq, Set.ncard_union_eq,
    Set.ncard_image_of_injective _ (Sum.inl_injective.prodMap Sum.inl_injective),
    Set.ncard_image_of_injective _ (Sum.inl_injective.prodMap Sum.inr_injective),
    Set.ncard_image_of_injective _ (Sum.inr_injective.prodMap Sum.inl_injective)]
  all_goals
    rw [Set.disjoint_left]
    rintro ⟨_ | _, _ | _⟩ <;> simp

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Finite V] [Fintype K]
  {A D d : V → V → WithTop G} {X : V → K → WithTop G} {Y : K → V → WithTop G}

/-- The feasible potentials of a graph with hubs are, on `V`, those of the graph in which every way
through a hub is an arc. -/
private theorem exists_isFeasiblePotential_hubGraph_iff {p : V → G} :
    (∃ s, (distanceGraph (hubGraph A X Y)).IsFeasiblePotential (fun _ => True) s ∧
      s ∘ Sum.inl = p) ↔
      (distanceGraph fun i j => min (A i j) (Finset.univ.inf fun k => X i k + Y k j)
        ).IsFeasiblePotential (fun _ => True) p := by
  simp only [isFeasiblePotential_distanceGraph_iff]
  have key : (∀ i j, (p j : WithTop G) ≤
      p i + min (A i j) (Finset.univ.inf fun k => X i k + Y k j)) ↔
      ∀ i j, (p j : WithTop G) ≤ p i + A i j ∧ ∀ k, (p j : WithTop G) ≤ p i + (X i k + Y k j) := by
    simp only [ForMathlib.WithTop.coe_le_coe_add_iff, le_min_iff, Finset.le_inf_iff,
      Finset.mem_univ, true_imp_iff]
  rw [key]
  constructor
  · rintro ⟨s, hs, rfl⟩ i j
    refine ⟨hs (.inl i) (.inl j), fun k => (hs (.inr k) (.inl j)).trans ?_⟩
    rw [← add_assoc]
    exact add_le_add_left (hs (.inl i) (.inr k)) _
  · intro h
    -- The value at a hub is the least one that its incoming arcs allow, if there are any.
    have step (k : K) : ∃ t : G, (∀ i, (t : WithTop G) ≤ p i + X i k) ∧
        ∀ j, (p j : WithTop G) ≤ t + Y k j := by
      by_cases hX : ∃ i, X i k ≠ ⊤
      · obtain ⟨i₁, hi₁⟩ := hX
        have : Nonempty V := ⟨i₁⟩
        obtain ⟨i, hi⟩ := Finite.exists_min fun i => (p i : WithTop G) + X i k
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp
          (ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, hi₁⟩) (hi i₁))
        exact ⟨t, fun j => ht ▸ hi j, fun j => by rw [ht, add_assoc]; exact (h i j).2 k⟩
      · push Not at hX
        obtain ⟨t, ht⟩ := Finite.exists_le fun j => p j - (Y k j).untopD 0
        refine ⟨t, fun i => by simp [hX], fun j => ?_⟩
        cases hY : Y k j with
        | top => simp
        | coe y =>
          have := ht j
          rw [hY, WithTop.untopD_coe, sub_le_iff_le_add] at this
          exact_mod_cast this
    choose t ht₁ ht₂ using step
    refine ⟨Sum.elim p t, ?_, rfl⟩
    rintro (i | k) (j | l)
    · exact (h i j).1
    · exact ht₁ l i
    · exact ht₂ k j
    · simp [hubGraph]

/-- **Hubs replace arcs by sums**: a graph with hubs realizes the distances `d` on `V` if and only
if `d` holds the shortest distances of the graph on `V` whose weights are the smallest of those of
`A` and the (min,+) product of `X` and `Y`. -/
theorem isDistanceRealization_hubGraph_iff [Nontrivial G] :
    IsDistanceRealization (hubGraph A X Y) Sum.inl d ↔
      IsShortestDistanceMatrix
        (fun i j => min (A i j) (Finset.univ.inf fun k => X i k + Y k j)) d := by
  constructor
  · intro h
    have hd := h.isDistanceMatrix
    rw [isDistanceRealization_iff_forall hd] at h
    exact (isFeasiblePotential_iff_iff_isShortestDistanceMatrix hd.isShortestDistanceMatrix).mp
      fun p => exists_isFeasiblePotential_hubGraph_iff.symm.trans (h p)
  · intro h
    exact (isDistanceRealization_iff_forall h.toIsDistanceMatrix).mpr fun p =>
      exists_isFeasiblePotential_hubGraph_iff.trans h.isFeasiblePotential_iff

omit [Fintype K] in
/-- **Compression by hubs**: let `d` hold the shortest distances of `D`. Add hubs such that no way
through one of them is shorter than the distance between its ends, for all pairs of vertices. Then
every arc of `D` for which some way through a hub is no longer may be removed, all of them at the
same time. -/
theorem IsShortestDistanceMatrix.isDistanceRealization_hubGraph [Finite K] [Nontrivial G]
    (hd : IsShortestDistanceMatrix D d) (hXY : ∀ i k j, d i j ≤ X i k + Y k j)
    (hA : ∀ i j, d i j ≤ A i j) (hD : ∀ i j, A i j ≤ D i j ∨ ∃ k, X i k + Y k j ≤ D i j) :
    IsDistanceRealization (hubGraph A X Y) Sum.inl d := by
  have := Fintype.ofFinite K
  refine isDistanceRealization_hubGraph_iff.mpr <|
    (isFeasiblePotential_iff_iff_isShortestDistanceMatrix hd).mp fun p => ⟨fun h => ?_, fun h => ?_⟩
  · rw [isFeasiblePotential_distanceGraph_iff] at h ⊢
    refine fun i j => (h i j).trans (add_le_add_right ?_ _)
    exact (hD i j).elim min_le_of_left_le fun ⟨k, hk⟩ =>
      min_le_of_right_le ((Finset.inf_le (Finset.mem_univ k)).trans hk)
  · rw [hd.isFeasiblePotential_iff, isFeasiblePotential_distanceGraph_iff] at h
    exact isFeasiblePotential_distanceGraph_iff.mpr fun i j => (h i j).trans
      (add_le_add_right (le_min (hA i j) (Finset.le_inf fun k _ => hXY i k j)) _)

/-! ### Example -/

section Example

/-- Sixteen distances between four sources and four sinks. -/
private def thetaBlock : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![0, 0, 0, -2], ![0, -1, -2, 0], ![-2, 0, -3, 0], ![-1, -3, 0, 0]]

/-- No two sources and two sinks have `M i j + M k l = M i l + M k j`. -/
private example : ∀ i k j l, i < k → j < l →
    thetaBlock i j + thetaBlock k l ≠ thetaBlock i l + thetaBlock k j := by decide

/-- Still, one hub saves an arc: it replaces the nine arcs of weight `0` by eight. -/
private example : ∃ H : (Fin 4 ⊕ Fin 4) ⊕ Fin 1 → (Fin 4 ⊕ Fin 4) ⊕ Fin 1 → WithTop ℤ,
    IsDistanceRealization H Sum.inl (zeroDiag (blockGraph thetaBlock)) ∧
      {e : _ × _ | H e.1 e.2 ≠ ⊤}.ncard = 15 := by
  refine ⟨hubGraph (blockGraph fun i j => if thetaBlock i j = 0 then ⊤ else thetaBlock i j)
    (fun i _ => i.elim (fun _ => 0) fun _ => ⊤) (fun _ j => j.elim (fun _ => ⊤) fun _ => 0),
    (isShortestDistanceMatrix_blockGraph _).isDistanceRealization_hubGraph ?_ ?_ ?_, ?_⟩
  · decide
  · decide
  · decide
  · rw [ncard_hubGraph, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
      Set.ncard_eq_toFinset_card']
    decide

end Example

end Cslib.Algorithms.ShortestPaths
