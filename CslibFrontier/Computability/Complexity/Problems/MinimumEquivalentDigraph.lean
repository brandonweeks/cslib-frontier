/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.Digraph
public import Mathlib.Data.Set.Card
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.AnyEndpoints
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Foundations.Data.List.ConsecutivePairs

/-!
# The minimum equivalent digraph

An arc of a directed graph can be removed without changing which vertices reach which, if another
path does its work. To decide whether `k` of the arcs are enough for the same reachability is
`NP`-hard (`minimumEquivalentDigraph_npHard`).

A set of arcs from which no further arc can be removed is another matter: removing one arc after the
other gives one, but it need not be a smallest one.

## Proof

The reduction is from `DirHamPathAny`, directed Hamiltonian paths with any endpoints. A new vertex
is linked to all others in both directions, so that all vertices reach each other, and `k` is the
new number of vertices.

A Hamiltonian path and the new vertex form a cycle through all vertices, which is enough for the
same reachability and has as many arcs as vertices.

Conversely, take arcs with the same reachability. Every vertex has one to another vertex. If there
are no more arcs than vertices, then these are all, and each vertex has a single successor. From
the new vertex the successors lead to all others, so they form a cycle, and without the new vertex
it is a Hamiltonian path.

## Relation to the source

[KhullerRaghavachariYoung1995] is about approximating the problem. It states that the problem is
`NP`-hard, and refers to Garey and Johnson for the case of strongly connected graphs. The graphs of
the reduction here are of that kind, but this is not stated as a separate result. Nothing is proved
here about membership in `NP`, or about approximation.

## Main definitions

* `Cslib.Complexity.IsEquivalentSubgraph`: some of the arcs, with the same reachability.
* `Cslib.Complexity.minimumEquivalentDigraph`: the decision problem.

## Main results

* `Cslib.Complexity.minimumEquivalentDigraph_npHard`: it is `NP`-hard.

## References

* [S. Khuller, B. Raghavachari and N. Young, *Approximating the Minimum Equivalent
  Digraph*][KhullerRaghavachariYoung1995]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Relation

section Subgraph

variable {V : Type*}

/-- `B` consists of some of the arcs of `A`, and the same vertices can be reached from each
other. -/
structure IsEquivalentSubgraph (B A : V → V → Prop) : Prop where
  /-- Arcs are not added. -/
  le : ∀ u v, B u v → A u v
  /-- The reachability is the same. -/
  reflTransGen_iff : ∀ u v, ReflTransGen B u v ↔ ReflTransGen A u v

/-- A cycle through all vertices has the same reachability as any graph with its arcs. -/
private theorem exists_isEquivalentSubgraph_of_cycle {A : V → V → Prop} {z : V} {l : List V}
    (hl : ∀ v, v ∈ z :: l) (hA : (z :: l ++ [z]).IsChain A) :
    ∃ B, IsEquivalentSubgraph B A ∧ {e : V × V | B e.1 e.2}.ncard ≤ l.length + 1 := by
  classical
  let B : V → V → Prop := fun u v => (u, v) ∈ (z :: l ++ [z]).consecutivePairs
  have hBA : ∀ u v, B u v → A u v := fun u v h =>
    List.isChain_iff_forall_mem_consecutivePairs.mp hA (u, v) h
  have hc : (z :: l ++ [z]).Pairwise (ReflTransGen B) :=
    ((List.isChain_iff_forall_mem_consecutivePairs (r := B)).mpr fun _ h => h).imp
      (fun _ _ => .single) |>.pairwise
  have hz : ∀ v, ReflTransGen B z v ∧ ReflTransGen B v z := fun v => by
    obtain ⟨h₁, -, h₂⟩ := List.pairwise_append.mp hc
    refine ⟨?_, h₂ v (hl v) z (by simp)⟩
    rcases List.mem_cons.mp (hl v) with rfl | hv
    exacts [.refl, List.rel_of_pairwise_cons h₁ hv]
  refine ⟨B, ⟨hBA, fun u v => ⟨ReflTransGen.mono hBA u v, fun _ => (hz u).2.trans (hz v).1⟩⟩, ?_⟩
  have : {e : V × V | B e.1 e.2} = ((z :: l ++ [z]).consecutivePairs.toFinset : Set (V × V)) := by
    ext e
    simp [B]
  rw [this, Set.ncard_coe_finset]
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_consecutivePairs]
  simp

/-- If all vertices reach each other by at most as many arcs as there are vertices, then these form
a cycle. -/
private theorem exists_cycle [Fintype V] [Nontrivial V] {B : V → V → Prop} (z : V)
    (hB : ∀ u v, ReflTransGen B u v) (hn : {e : V × V | B e.1 e.2}.ncard ≤ Fintype.card V) :
    ∃ l : List V, (z :: l).Nodup ∧ (∀ v, v ∈ z :: l) ∧ (z :: l).IsChain B := by
  -- every vertex has an arc to another one, and there are no more arcs
  have hout : ∀ u, ∃ v, B u v := fun u => by
    obtain ⟨v, hv⟩ := exists_ne u
    obtain h | ⟨w, hw, -⟩ := (hB u v).cases_head
    exacts [absurd h.symm hv, ⟨w, hw⟩]
  choose f hf using hout
  have hBf : ∀ u v, B u v → v = f u := fun u v h => by
    have hcard : (Set.range fun u => (u, f u)).ncard = Fintype.card V := by
      rw [Set.ncard_range_of_injective fun _ _ h => (Prod.ext_iff.mp h).1, Nat.card_eq_fintype_card]
    obtain ⟨w, hw⟩ := (Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hf)
      (hn.trans hcard.ge) (Set.toFinite _)).ge (show (u, v) ∈ {e : V × V | B e.1 e.2} from h)
    grind
  have hreach : ∀ v, ∃ n, f^[n] (f z) = v := fun v => by
    induction hB (f z) v with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih =>
      obtain ⟨n, rfl⟩ := ih
      exact ⟨n + 1, by rw [hBf _ _ h, Function.iterate_succ_apply']⟩
  have hper : z ∈ Function.periodicPts f := by
    obtain ⟨n, hn⟩ := hreach z
    refine ⟨n + 1, n.succ_pos, ?_⟩
    rwa [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply]
  have hchain : (Function.periodicOrbit f z).Chain B :=
      (Function.periodicOrbit_chain B).mpr fun n _ => by
    rw [Function.iterate_succ_apply']
    exact hf _
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Function.minimalPeriod_pos_of_mem_periodicPts hper).ne'
  have horb : Function.periodicOrbit f z =
      ((z :: (List.range m).map fun n => f^[n + 1] z : List V) : Cycle V) := by
    rw [Function.periodicOrbit_def, hm, List.range_succ_eq_map]
    simp [Function.comp_def]
  refine ⟨(List.range m).map fun n => f^[n + 1] z, ?_, fun v => ?_, ?_⟩
  · exact Cycle.nodup_coe_iff.mp (horb ▸ Function.nodup_periodicOrbit)
  · obtain ⟨n, hn⟩ := hreach v
    have : v ∈ Function.periodicOrbit f z := (Function.mem_periodicOrbit_iff hper).mpr
      ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
    rw [horb] at this
    exact Cycle.mem_coe_iff.mp this
  · rw [horb, Cycle.chain_coe_cons] at hchain
    exact (List.isChain_append.mp (show (z :: _ ++ [z]).IsChain B from hchain)).1

end Subgraph

/-- **The minimum equivalent digraph problem.** Do at most `k` of the arcs of a graph have the same
reachability as all of them? Repeated arcs count once, and arcs with an end that is not a declared
vertex are ignored. -/
@[expose] def minimumEquivalentDigraph : Set (Graph × ℕ) :=
  {x | ∃ B, IsEquivalentSubgraph B x.1.toDigraph.Adj ∧ {e : _ × _ | B e.1 e.2}.ncard ≤ x.2}

/-! ### The reduction -/

/-- The graph with one more vertex, `0`, linked to all others in both directions. The old vertex `v`
becomes `v + 1`. -/
private def addHub (G : Graph) : Graph where
  vertices := 0 :: G.vertices.map fun v => v + 1
  edges := (G.vertices.map fun v => (0, v + 1)) ++
    ((G.vertices.map fun v => (v + 1, 0)) ++ G.edges.map fun e => (e.1 + 1, e.2 + 1))

private theorem mem_edges_addHub {G : Graph} {i j : ℕ} : (i, j) ∈ (addHub G).edges ↔
    (i = 0 ∧ ∃ v ∈ G.vertices, v + 1 = j) ∨ (j = 0 ∧ ∃ v ∈ G.vertices, v + 1 = i) ∨
      ∃ e ∈ G.edges, e.1 + 1 = i ∧ e.2 + 1 = j := by
  simp only [addHub, List.mem_append, List.mem_map]
  grind

private theorem card_addHub (G : Graph) :
    Fintype.card {v // v ∈ (addHub G).vertices} = G.distinctVertices.length + 1 := by
  rw [Fintype.card_of_subtype (insert 0 (G.vertices.toFinset.image fun v => v + 1))
    (by simp [addHub]), Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (add_left_injective 1), Graph.length_distinctVertices]

/-- A Hamiltonian path gives a small equivalent subgraph. -/
private theorem mem_of_mem_dirHamPathAny {G : Graph} (h : G ∈ DirHamPathAny) :
    (addHub G, G.distinctVertices.length + 1) ∈ minimumEquivalentDigraph := by
  obtain ⟨p, hnd, hp, hne, hch⟩ := h
  have hmem : ∀ v ∈ p.map (fun v => v + 1), v ∈ (addHub G).vertices := fun v hv => by
    simp only [List.mem_map, hp] at hv
    exact List.mem_cons_of_mem _ (List.mem_map.mpr hv)
  let l := (p.map fun v => v + 1).pmap Subtype.mk hmem
  have hl : l.map Subtype.val = p.map fun v => v + 1 := by simp [l, List.map_pmap]
  have hchain : (0 :: p.map (fun v => v + 1) ++ [0]).IsChain
      fun i j => (i, j) ∈ (addHub G).edges := by
    simp only [mem_edges_addHub]
    obtain ⟨a, q, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine List.isChain_append.mpr ⟨?_, by simp, ?_⟩
    · rw [List.map_cons, List.isChain_cons_cons,
        ← List.map_cons (f := fun v => v + 1) (a := a), List.isChain_map]
      exact ⟨.inl ⟨rfl, a, (hp a).mp (by simp), rfl⟩,
        hch.imp fun u v h => .inr (.inr ⟨_, h, rfl, rfl⟩)⟩
    · intro x hx y hy
      obtain rfl : 0 = y := by simpa using hy
      rw [List.getLast?_cons_of_ne_nil (by simp)] at hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hx)
      exact .inr (.inl ⟨rfl, v, (hp v).mp hv, rfl⟩)
  let z : {v // v ∈ (addHub G).vertices} := ⟨0, by simp [addHub]⟩
  have hall : ∀ i, i ∈ z :: l := fun i =>
    List.mem_cons.mpr ((List.mem_cons.mp i.property).imp Subtype.ext fun h =>
      (List.mem_map_of_injective Subtype.val_injective).mp (by simpa [hl, hp] using h))
  have hchain' : (z :: l ++ [z]).IsChain (addHub G).toDigraph.Adj := by
    refine (List.isChain_map (f := Subtype.val)
      (R := fun i j => (i, j) ∈ (addHub G).edges)).mp ?_
    simpa [hl, z] using hchain
  obtain ⟨B, hB, hn⟩ := exists_isEquivalentSubgraph_of_cycle hall hchain'
  refine ⟨B, hB, hn.trans_eq ?_⟩
  rw [← List.length_map (f := Subtype.val), hl, List.length_map, Graph.length_distinctVertices,
    ← List.toFinset_card_of_nodup hnd]
  congr 2
  ext v
  simp [hp]

/-- A small equivalent subgraph gives a Hamiltonian path. -/
private theorem mem_dirHamPathAny_of_mem {G : Graph} (hG : G.vertices ≠ [])
    (h : (addHub G, G.distinctVertices.length + 1) ∈ minimumEquivalentDigraph) :
    G ∈ DirHamPathAny := by
  obtain ⟨B, hB, hn⟩ := h
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hG
  let z : {v // v ∈ (addHub G).vertices} := ⟨0, by simp [addHub]⟩
  have : Nontrivial {v // v ∈ (addHub G).vertices} :=
    ⟨z, ⟨a + 1, by simp [addHub, ha]⟩, fun h => by simpa [z] using congrArg Subtype.val h⟩
  have hcase : ∀ i : {v // v ∈ (addHub G).vertices}, i = z ∨ ∃ v ∈ G.vertices, v + 1 = i.val := by
    rintro ⟨i, hi⟩
    simpa [addHub, z, Subtype.ext_iff] using hi
  have hz : ∀ i, ReflTransGen (addHub G).toDigraph.Adj z i ∧
      ReflTransGen (addHub G).toDigraph.Adj i z := fun i => by
    rcases hcase i with rfl | h
    · exact ⟨.refl, .refl⟩
    · exact ⟨.single (mem_edges_addHub.mpr (.inl ⟨rfl, h⟩)),
        .single (mem_edges_addHub.mpr (.inr (.inl ⟨rfl, h⟩)))⟩
  obtain ⟨l, hnd, hl, hch⟩ := exists_cycle z
    (fun i j => (hB.reflTransGen_iff i j).mpr ((hz i).2.trans (hz j).1))
    (hn.trans (card_addHub G).ge)
  have hzl : z ∉ l := (List.nodup_cons.mp hnd).1
  have hsucc : ∀ i ∈ l, ∃ v ∈ G.vertices, v + 1 = i.val := fun i hi =>
    (hcase i).resolve_left fun h => hzl (h ▸ hi)
  have hmem : ∀ v (hv : v ∈ G.vertices), ⟨v + 1, by simp [addHub, hv]⟩ ∈ l := fun v hv =>
    (List.mem_cons.mp (hl _)).resolve_left fun h => by simpa [z] using congrArg Subtype.val h
  refine ⟨l.map fun i => i.val - 1, ?_, fun v => ?_, ?_, ?_⟩
  · refine (List.nodup_cons.mp hnd).2.map_on fun i hi j hj h => Subtype.ext ?_
    obtain ⟨_, _, hu⟩ := hsucc i hi
    obtain ⟨_, _, hv⟩ := hsucc j hj
    omega
  · rw [List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨u, hu, hui⟩ := hsucc i hi
      rwa [← hui, Nat.add_sub_cancel]
    · intro hv
      exact ⟨_, hmem v hv, Nat.add_sub_cancel ..⟩
  · exact List.ne_nil_of_mem (List.mem_map_of_mem (hmem a ha))
  · rw [List.isChain_map]
    refine List.IsChain.imp_of_mem_imp (fun i j hi hj h => ?_) hch.tail
    obtain ⟨u, -, hu⟩ := hsucc i hi
    obtain ⟨v, -, hv⟩ := hsucc j hj
    obtain ⟨h, -⟩ | ⟨h, -⟩ | ⟨e, he, h₁, h₂⟩ := mem_edges_addHub.mp (hB.le i j h)
    · omega
    · omega
    · rwa [← h₁, ← h₂, Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- A graph with a vertex, and with a Hamiltonian path if and only if `G` has one. -/
private def nonempty (G : Graph) : Graph :=
  if G.vertices.length = 0 then ⟨[0, 1], []⟩ else G

private theorem nonempty_spec (G : Graph) :
    (nonempty G).vertices ≠ [] ∧ (nonempty G ∈ DirHamPathAny ↔ G ∈ DirHamPathAny) := by
  unfold nonempty
  split_ifs with h
  · refine ⟨by simp, iff_of_false ?_ (DirHamPathAny.notMem_of_vertices_eq_nil
      (List.length_eq_zero_iff.mp h))⟩
    rintro ⟨p, -, hp, -, hch⟩
    match p with
    | [] => simpa using hp 0
    | [a] => have h₀ := hp 0; have h₁ := hp 1; simp at h₀ h₁; omega
    | a :: b :: l => simp at hch
  · exact ⟨fun h' => h (by simp [h']), Iff.rfl⟩

/-- The reduction: the graph with the new vertex, and its number of vertices. -/
private def reduce (G : Graph) : Graph × ℕ :=
  (addHub (nonempty G), (nonempty G).distinctVertices.length + 1)

private theorem computableInPolyTime_reduce :
    ComputableInPolyTime reduce encGraph (encProd encGraph encNat) := by
  have h : ComputableInPolyTime nonempty encGraph encGraph := by
    unfold nonempty
    fun_prop
  have h' : ComputableInPolyTime addHub encGraph encGraph := by
    unfold addHub
    fun_prop
  unfold reduce
  fun_prop

/-- **The minimum equivalent digraph problem is `NP`-hard.** -/
theorem minimumEquivalentDigraph_npHard :
    NPHard (encProd encGraph encNat) minimumEquivalentDigraph :=
  DirHamPathAny_npHard.trans ⟨reduce, computableInPolyTime_reduce, fun G =>
    (nonempty_spec G).2.symm.trans
      ⟨mem_of_mem_dirHamPathAny, mem_dirHamPathAny_of_mem (nonempty_spec G).1⟩⟩

/-! ### Examples -/

/-- In a triangle with a transitive arc, two arcs are enough. -/
private example : (⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩, 2) ∈ minimumEquivalentDigraph := by
  let G : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩
  let v (i : ℕ) (h : i ∈ G.vertices) : {v // v ∈ G.vertices} := ⟨i, h⟩
  let S : Finset ({v // v ∈ G.vertices} × {v // v ∈ G.vertices}) :=
    {(v 0 (by decide), v 1 (by decide)), (v 1 (by decide), v 2 (by decide))}
  have hSG : ∀ i j, (i, j) ∈ S → (i.val, j.val) ∈ G.edges := by decide
  have hGS : ∀ i j, (i.val, j.val) ∈ G.edges →
      (i, j) ∈ S ∨ i = v 0 (by decide) ∧ j = v 2 (by decide) := by decide
  refine ⟨fun i j => (i, j) ∈ S, ⟨hSG, fun i j => ⟨ReflTransGen.mono hSG i j, fun h => ?_⟩⟩, ?_⟩
  · induction h with
    | refl => rfl
    | tail _ h ih =>
      obtain h | ⟨rfl, rfl⟩ := hGS _ _ h
      · exact ih.tail h
      · exact (ih.tail (show (_, v 1 (by decide)) ∈ S by decide)).tail (by decide)
  · exact (Set.ncard_coe_finset S).le.trans (by decide)

end Cslib.Complexity
