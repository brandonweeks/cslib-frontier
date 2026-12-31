/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Perfect matchings across a tight cut

Contracting a shore identifies its vertices and deletes the resulting loops. Each surviving
edge retains its original unordered pair as its identity, so parallel edges remain distinct.
For a tight cut, a crossing edge belongs to an original perfect matching exactly when both
shore contractions have perfect matchings selecting that same edge. The proof removes the
selected edge on each side and glues the residual matchings along it. Projection and gluing
also preserve the selected internal edge IDs, yielding an edge-coverage equivalence.

## Main definitions

* `contractShore` contracts a shore in a simple graph, producing a multigraph.
* `IsContractedPerfectMatching` requires the selected surviving edges to cover each vertex once.
* `IsTightCut` requires every original perfect matching to use exactly one crossing edge.

## Main results

* `contractShore_mem_edgeSet_iff` characterizes the original edges that survive.
* `contractShore_crossing_link` identifies the contracted endpoints of a crossing edge.
* `exists_edgePerfectMatching_contractShore_iff_residual` characterizes perfect matchings
  of one contraction that select a specified crossing edge.
* `exists_perfectMatching_adj_iff_of_isTightCut` characterizes which crossing edges belong
  to an original perfect matching.
* `edge_coverage_iff_of_isTightCut` relates edge coverage in the original graph and both
  contractions for a tight cut with nonempty shores.

## References

Chapter 37 of [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003],
Vol. A (Springer, 2003), provides the background. The author's contents list the chapter at
p. 610 and the brick decomposition in §37.3 at p. 613. The chapter text was unavailable
during the fixed-edge development. Section 37.1 defines matching-coveredness by edge
coverage (p. 609) and treats each contraction's edge set as a subset of the original edge set
for projection (pp. 609–610). The proof of Corollary 37.2a (p. 611) observes that both
contractions are connected and matching-covered in its setting. The edge-coverage
equivalence here is independently derived for simple input graphs. Both formal results
retain original edge identities after contraction and apply without a matching-covered
hypothesis.
-/

public section

open SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}

private theorem map_verts_eq {T : Set V} {N : (G.induce T).Subgraph}
    (hN : N.IsSpanning) : (N.map (Hom.comap Subtype.val G)).verts = T := by
  change Set.image Subtype.val N.verts = T
  rw [hN.verts_eq_univ, Set.image_univ, Subtype.range_coe]

/-- Glue the residual matchings and the crossing edge, keeping their original edge IDs. -/
private theorem glue_residual_matchings
    (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v)
    {L : (G.induce (S \ {u})).Subgraph} (hL : L.IsPerfectMatching)
    {R : (G.induce (Sᶜ \ {v})).Subgraph} (hR : R.IsPerfectMatching) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      M.edgeSet = insert s(u, v)
        ((L.map (Hom.comap Subtype.val G)).edgeSet ∪
          (R.map (Hom.comap Subtype.val G)).edgeSet) := by
  classical
  let L' := L.map (Hom.comap Subtype.val G)
  let R' := R.map (Hom.comap Subtype.val G)
  let E := G.subgraphOfAdj huv
  have hLverts : L'.verts = S \ {u} := map_verts_eq hL.2
  have hRverts : R'.verts = Sᶜ \ {v} := map_verts_eq hR.2
  have hEverts : E.verts = {u, v} := subgraphOfAdj_verts G huv
  have hLR : Disjoint L'.verts R'.verts := by
    rw [hLverts, hRverts, Set.disjoint_left]
    exact fun _ hx hy => hy.1 hx.1
  have hLRE : Disjoint (L' ⊔ R').verts E.verts := by
    rw [Subgraph.verts_sup, hLverts, hRverts, hEverts, Set.disjoint_left]
    intro x hx he
    rcases Set.mem_insert_iff.mp he with rfl | he
    · exact hx.elim (fun h => h.2 rfl) (fun h => h.1 hu)
    · have : x = v := he
      subst x
      exact hx.elim (fun h => hv h.1) (fun h => h.2 rfl)
  have hmatch : ((L' ⊔ R') ⊔ E).IsMatching :=
    ((hL.1.map _ Subtype.val_injective).sup (hR.1.map _ Subtype.val_injective)
      (hLR.mono L'.support_subset_verts R'.support_subset_verts)).sup
      (Subgraph.IsMatching.subgraphOfAdj huv)
      (hLRE.mono (L' ⊔ R').support_subset_verts E.support_subset_verts)
  refine ⟨(L' ⊔ R') ⊔ E, ⟨hmatch, ?_⟩, ?_⟩
  · intro x
    rw [Subgraph.verts_sup, Subgraph.verts_sup, hLverts, hRverts, hEverts]
    by_cases hxu : x = u
    · exact Or.inr (Set.mem_insert_iff.mpr (Or.inl hxu))
    by_cases hxv : x = v
    · exact Or.inr (Set.mem_insert_iff.mpr (Or.inr hxv))
    by_cases hx : x ∈ S
    · exact Or.inl (Or.inl ⟨hx, hxu⟩)
    · exact Or.inl (Or.inr ⟨hx, hxv⟩)
  · rw [Subgraph.edgeSet_sup, Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj,
      Set.union_singleton]

open Classical in
private noncomputable abbrev collapse (S : Set V) (x : V) : Option {x // x ∉ S} :=
  if hx : x ∉ S then some ⟨x, hx⟩ else none

/-- Collapse the shore `S` to `none`, retaining each vertex outside `S` as `some x`.
Delete loops and keep the original edge identities of all surviving edges. The collapsed
vertex is present exactly when the shore is nonempty. -/
noncomputable def contractShore (G : SimpleGraph V) (S : Set V) :
    Graph (Option {x // x ∉ S}) (Sym2 V) :=
  ((Graph.ofSimpleGraph G).map (collapse S)).restrict {e | ¬ (Sym2.map (collapse S) e).IsDiag}

/-- The selected original edges survive the shore contraction and cover each contracted
vertex by exactly one edge. -/
@[expose] def IsContractedPerfectMatching
    (G : SimpleGraph V) (S : Set V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ (contractShore G S).edgeSet ∧
    ∀ x ∈ (contractShore G S).vertexSet, ∃! e, e ∈ F ∧ (contractShore G S).Inc e x

/-- Every perfect matching of `G` uses exactly one edge crossing the shore `S`.
This condition holds vacuously when `G` has no perfect matching. When one exists, both
shores are nonempty. Singleton shores are allowed. -/
@[expose] def IsTightCut (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ M : G.Subgraph, M.IsPerfectMatching →
    ∃! e : Sym2 V, ∃ x ∈ S, ∃ y ∉ S, M.Adj x y ∧ e = s(x, y)

/-- An original edge survives contraction exactly when at least one endpoint is outside
the contracted shore. -/
theorem contractShore_mem_edgeSet_iff (a b : V) :
    s(a, b) ∈ (contractShore G S).edgeSet ↔ G.Adj a b ∧ (a ∉ S ∨ b ∉ S) := by
  change (s(a, b) ∈ G.edgeSet ∧ ¬ (Sym2.map (collapse S) s(a, b)).IsDiag) ↔ _
  rw [SimpleGraph.mem_edgeSet, Sym2.map_mk, Sym2.mk_isDiag_iff]
  refine and_congr_right fun hab => ?_
  by_cases ha : a ∉ S <;> by_cases hb : b ∉ S
  · simp [collapse, ha, hb, hab.ne]
  · simp [collapse, ha, hb]
  · simp [collapse, ha, hb]
  · simp [collapse, ha, hb]

private theorem contractShore_inc_mk (w : Option {x // x ∉ S}) (a b : V) :
    (contractShore G S).Inc s(a, b) w ↔
      G.Adj a b ∧ collapse S a ≠ collapse S b ∧
        (w = collapse S a ∨ w = collapse S b) := by
  have hinc (z : V) : (Graph.ofSimpleGraph G).Inc s(a, b) z ↔
      (z = a ∨ z = b) ∧ G.Adj a b := by
    rw [← Sym2.mem_iff, Sym2.mem_iff_exists]
    simp only [Graph.Inc, Graph.ofSimpleGraph_isLink, SimpleGraph.mem_edgeSet, exists_and_right]
  change (((Graph.ofSimpleGraph G).map (collapse S)).restrict
    {e | ¬ (Sym2.map (collapse S) e).IsDiag}).Inc s(a, b) w ↔ _
  simp only [Graph.restrict_inc, Graph.map_inc, hinc, Sym2.map_mk, Set.mem_ofPred_eq,
    Sym2.mk_isDiag_iff, or_and_right, exists_or, and_assoc, exists_eq_left]
  tauto

/-- Incidence at an exterior vertex is exactly original incidence with the same edge identity. -/
private theorem contractShore_inc_some (x : {x // x ∉ S}) (e : Sym2 V) :
    (contractShore G S).Inc e (some x) ↔ ∃ y, G.Adj x.val y ∧ e = s(x.val, y) := by
  have hcollapse (a : V) : some x = collapse S a ↔ x.val = a := by
    by_cases ha : a ∉ S
    · simp [collapse, ha, Subtype.ext_iff]
    · simp [collapse, ha, show x.val ≠ a from fun h => ha (h ▸ x.property)]
  induction e using Sym2.ind with
  | _ a b =>
    constructor
    · intro hi
      rw [contractShore_inc_mk, hcollapse, hcollapse] at hi
      rcases hi with ⟨hab, _, h | h⟩
      · exact ⟨b, h ▸ hab, by rw [h]⟩
      · exact ⟨a, h ▸ hab.symm, by rw [h, Sym2.eq_swap]⟩
    · rintro ⟨y, hadj, he⟩
      rw [he, contractShore_inc_mk]
      have hx := (hcollapse _).mpr rfl
      exact ⟨hadj, fun h => hadj.ne ((hcollapse y).mp (hx.trans h)), Or.inl hx⟩

/-- A crossing edge keeps its original identity and links the collapsed vertex to its
original exterior endpoint. -/
theorem contractShore_crossing_link (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v) :
    (contractShore G S).IsLink s(u, v) none (some ⟨v, hv⟩) := by
  have hlink : (Graph.ofSimpleGraph G).IsLink s(u, v) u v :=
    ⟨rfl, (SimpleGraph.mem_edgeSet (G := G)).mpr huv⟩
  have hu' : collapse S u = none := by simp [collapse, hu]
  have hv' : collapse S v = some ⟨v, hv⟩ := by simp [collapse, hv]
  change ¬ (Sym2.map (collapse S) s(u, v)).IsDiag ∧
    ((Graph.ofSimpleGraph G).map (collapse S)).IsLink s(u, v) none (some ⟨v, hv⟩)
  refine ⟨?_, hu' ▸ hv' ▸ hlink.map (collapse S)⟩
  rw [Sym2.map_mk, Sym2.mk_isDiag_iff, hu', hv']
  intro h
  cases h

/-- Every exterior vertex is present in the contraction. -/
private theorem contractShore_some_mem (x : {x // x ∉ S}) :
    some x ∈ (contractShore G S).vertexSet := by
  change some x ∈ collapse S '' Set.univ
  exact ⟨x.val, Set.mem_univ _, by simp [collapse, x.property]⟩

/-- The edges incident to the collapsed vertex are precisely the original crossing edges. -/
private theorem contractShore_inc_none (e : Sym2 V) :
    (contractShore G S).Inc e none ↔
      ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ e = s(x, y) := by
  constructor
  · induction e using Sym2.ind with
    | _ a b =>
      intro hi
      obtain ⟨hab, hne, ha | hb⟩ := (contractShore_inc_mk none a b).mp hi
      · by_cases haS : a ∈ S
        · refine ⟨a, haS, b, fun hbS => hne ?_, hab, rfl⟩
          simp [collapse, haS, hbS]
        · simp [collapse, haS] at ha
      · by_cases hbS : b ∈ S
        · refine ⟨b, hbS, a, fun haS => hne ?_, hab.symm, Sym2.eq_swap⟩
          simp [collapse, haS, hbS]
        · simp [collapse, hbS] at hb
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact (contractShore_crossing_link hx hy hxy).inc_left

private theorem project_perfectMatching (hS : IsTightCut G S)
    {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    IsContractedPerfectMatching G S (M.edgeSet ∩ (contractShore G S).edgeSet) := by
  refine ⟨Set.inter_subset_right, fun w _ => ?_⟩
  cases w with
  | none =>
    obtain ⟨e, ⟨x, hx, y, hy, hxy, rfl⟩, huniq⟩ := hS M hM
    have hi := (contractShore_crossing_link hx hy (M.adj_sub hxy)).inc_left
    refine ⟨s(x, y), ⟨⟨Subgraph.mem_edgeSet.mpr hxy, hi.edge_mem⟩, hi⟩, ?_⟩
    intro e he
    obtain ⟨a, ha, b, hb, _, rfl⟩ := (contractShore_inc_none e).mp he.2
    exact huniq _ ⟨a, ha, b, hb, Subgraph.mem_edgeSet.mp he.1.1, rfl⟩
  | some x =>
    obtain ⟨y, hxy, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM x.val
    have hi := (contractShore_inc_some x _).mpr ⟨y, M.adj_sub hxy, rfl⟩
    refine ⟨s(x.val, y), ⟨⟨Subgraph.mem_edgeSet.mpr hxy, hi.edge_mem⟩, hi⟩, ?_⟩
    intro e he
    obtain ⟨z, _, rfl⟩ := (contractShore_inc_some x e).mp he.2
    rw [huniq z (Subgraph.mem_edgeSet.mp he.1.1)]

private theorem exists_residual_of_contractShore
    (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v) {F : Set (Sym2 V)}
    (hF : IsContractedPerfectMatching G S F) (he : s(u, v) ∈ F) :
    ∃ N : (G.induce (Sᶜ \ {v})).Subgraph, N.IsPerfectMatching ∧
      F = insert s(u, v) (N.map (Hom.comap Subtype.val G)).edgeSet := by
  let T := Sᶜ \ {v}
  have hlink := contractShore_crossing_link hu hv huv
  let N : (G.induce T).Subgraph :=
    (G.induce T).toSubgraph (G.induce T ⊓ (fromEdgeSet F).comap Subtype.val) inf_le_left
  have hNadj (x y : T) : N.Adj x y ↔ G.Adj x.val y.val ∧ s(x.val, y.val) ∈ F := by
    change (G.Adj x.val y.val ∧ (fromEdgeSet F).Adj x.val y.val) ↔ _
    rw [fromEdgeSet_adj]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1.ne⟩⟩
  have exterior {x y : V} (hx : x ∉ S) (hxy : G.Adj x y)
      (hsel : s(x, y) ∈ F) (hne : s(x, y) ≠ s(u, v)) : x ∈ T := by
    refine ⟨hx, fun hxv => hne ?_⟩
    subst x
    have hi := (contractShore_inc_some ⟨v, hv⟩ _).mpr ⟨y, hxy, rfl⟩
    exact (hF.2 _ hlink.right_mem).unique ⟨hsel, hi⟩ ⟨he, hlink.inc_right⟩
  have partner_mem {x y : V} (hx : x ∈ T) (hxy : G.Adj x y) (hsel : s(x, y) ∈ F) :
      y ∈ T := by
    have hne : s(x, y) ≠ s(u, v) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨hxu, _⟩ | ⟨hxv, _⟩
      · exact hx.1 (hxu ▸ hu)
      · exact hx.2 hxv
    have hy : y ∉ S := by
      intro hy
      have hi : (contractShore G S).Inc s(x, y) none :=
        (contractShore_crossing_link hy hx.1 hxy.symm).inc_left |> (Sym2.eq_swap ▸ ·)
      have h := (hF.2 _ hlink.left_mem).unique ⟨hsel, hi⟩ ⟨he, hlink.inc_left⟩
      exact hne h
    exact exterior hy hxy.symm (Sym2.eq_swap ▸ hsel) (Sym2.eq_swap ▸ hne)
  refine ⟨N, Subgraph.isPerfectMatching_iff.mpr fun x => ?_, ?_⟩
  · obtain ⟨e, hsel, huniq⟩ := hF.2 _ (contractShore_some_mem ⟨x.val, x.property.1⟩)
    obtain ⟨y, hxy, rfl⟩ := (contractShore_inc_some _ _).mp hsel.2
    refine ⟨⟨y, partner_mem x.property hxy hsel.1⟩, (hNadj _ _).mpr ⟨hxy, hsel.1⟩, fun z hz => ?_⟩
    have hz' := (hNadj _ _).mp hz
    exact Subtype.ext (Sym2.congr_right.mp
      (huniq _ ⟨hz'.2, (contractShore_inc_some _ _).mpr ⟨z.val, hz'.1, rfl⟩⟩))
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [Set.mem_insert_iff]
    constructor
    · intro hab
      by_cases hp : s(a, b) = s(u, v)
      · exact Or.inl hp
      have ⟨hGab, hout⟩ := (contractShore_mem_edgeSet_iff a b).mp (hF.1 hab)
      have mapped {x y : V} (hx : x ∈ T) (hxy : G.Adj x y) (hsel : s(x, y) ∈ F) :
          s(x, y) ∈ (N.map (Hom.comap Subtype.val G)).edgeSet :=
        Subgraph.mem_edgeSet.mpr
          ⟨⟨x, hx⟩, ⟨y, partner_mem hx hxy hsel⟩, (hNadj _ _).mpr ⟨hxy, hsel⟩, rfl, rfl⟩
      rcases hout with ha | hb
      · exact Or.inr (mapped (exterior ha hGab hab hp) hGab hab)
      · rw [Sym2.eq_swap]
        have hba : s(b, a) ∈ F := Sym2.eq_swap ▸ hab
        exact Or.inr (mapped (exterior hb hGab.symm hba (Sym2.eq_swap ▸ hp)) hGab.symm hba)
    · rintro (hp | hN')
      · exact hp ▸ he
      obtain ⟨x, y, hxy, rfl, rfl⟩ := Subgraph.mem_edgeSet.mp hN'
      exact ((hNadj x y).mp hxy).2

private theorem exists_contractShore_of_residual
    (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v)
    (N : (G.induce (Sᶜ \ {v})).Subgraph) (hN : N.IsPerfectMatching) :
    ∃ F, IsContractedPerfectMatching G S F ∧ s(u, v) ∈ F := by
  let T := Sᶜ \ {v}
  have hlink := contractShore_crossing_link hu hv huv
  let N' := N.map (Hom.comap Subtype.val G)
  have hverts : N'.verts = T := map_verts_eq hN.2
  have hadj {a b : V} (hab : N'.Adj a b) : a ∈ T ∧ b ∈ T :=
    ⟨hverts ▸ hab.fst_mem, hverts ▸ hab.snd_mem⟩
  refine ⟨insert s(u, v) N'.edgeSet, ⟨?_, ?_⟩, Set.mem_insert _ _⟩
  · intro e he'
    rcases Set.mem_insert_iff.mp he' with rfl | he'
    · exact hlink.edge_mem
    induction e using Sym2.ind with
    | _ a b =>
      have hab := Subgraph.mem_edgeSet.mp he'
      exact ((contractShore_inc_some (S := S) ⟨a, (hadj hab).1.1⟩ _).mpr
        ⟨b, N'.adj_sub hab, rfl⟩).edge_mem
  · intro w _
    cases w with
    | none =>
      refine ⟨s(u, v), ⟨Set.mem_insert _ _, hlink.inc_left⟩, ?_⟩
      intro e h
      rcases Set.mem_insert_iff.mp h.1 with he' | he'
      · exact he'
      induction e using Sym2.ind with
      | _ a b =>
        have ⟨ha, hb⟩ := hadj (Subgraph.mem_edgeSet.mp he')
        have hi := ((contractShore_inc_mk _ _ _).mp h.2).2.2
        have ha' : a ∉ S := ha.1
        have hb' : b ∉ S := hb.1
        simp [collapse, ha', hb'] at hi
    | some x =>
      by_cases hx : x.val = v
      · have heq : x = ⟨v, hv⟩ := Subtype.ext hx
        subst x
        refine ⟨s(u, v), ⟨Set.mem_insert _ _, hlink.inc_right⟩, ?_⟩
        intro e h
        rcases Set.mem_insert_iff.mp h.1 with he' | he'
        · exact he'
        obtain ⟨y, _, rfl⟩ := (contractShore_inc_some _ _).mp h.2
        exact ((hadj (Subgraph.mem_edgeSet.mp he')).1.2 rfl).elim
      · have hxT : x.val ∈ T := ⟨x.property, hx⟩
        have hmatch := hN.1.map (Hom.comap Subtype.val G) Subtype.val_injective
        obtain ⟨y, hy, huniq⟩ := hmatch (hverts ▸ hxT)
        refine ⟨s(x.val, y), ⟨Set.mem_insert_of_mem _ (Subgraph.mem_edgeSet.mpr hy),
          (contractShore_inc_some _ _).mpr ⟨y, N'.adj_sub hy, rfl⟩⟩, ?_⟩
        intro e h
        obtain ⟨z, _, rfl⟩ := (contractShore_inc_some _ _).mp h.2
        rcases Set.mem_insert_iff.mp h.1 with he' | he'
        · rcases Sym2.eq_iff.mp he' with ⟨he', _⟩ | ⟨he', _⟩
          · exact (x.property (he' ▸ hu)).elim
          · exact (hx he').elim
        · rw [huniq z (Subgraph.mem_edgeSet.mp he')]

/-- A perfect matching of the contraction selecting `s(u, v)` exists exactly when the
exterior induced graph with `v` removed has a perfect matching. -/
theorem exists_edgePerfectMatching_contractShore_iff_residual
    (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v) :
    (∃ F, IsContractedPerfectMatching G S F ∧ s(u, v) ∈ F) ↔
    (∃ N : (G.induce (Sᶜ \ {v})).Subgraph, N.IsPerfectMatching) :=
  ⟨fun ⟨_, hF, he⟩ => let ⟨N, hN, _⟩ := exists_residual_of_contractShore hu hv huv hF he
    ⟨N, hN⟩,
    fun ⟨N, hN⟩ => exists_contractShore_of_residual hu hv huv N hN⟩

private theorem glue_contracted_matchings (hu : u ∈ S) (hv : v ∉ S)
    {L R : Set (Sym2 V)} (hL : IsContractedPerfectMatching G Sᶜ L)
    (hR : IsContractedPerfectMatching G S R) (heL : s(u, v) ∈ L) (heR : s(u, v) ∈ R) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.edgeSet = L ∪ R := by
  have huv := ((contractShore_mem_edgeSet_iff u v).mp (hR.1 heR)).1
  obtain ⟨N, hN, hNe⟩ := exists_residual_of_contractShore hu hv huv hR heR
  have heL' : s(v, u) ∈ L := Sym2.eq_swap ▸ heL
  have hleft := exists_residual_of_contractShore hv (not_not.mpr hu) huv.symm hL heL'
  rw [compl_compl, (Sym2.eq_swap : s(v, u) = s(u, v))] at hleft
  obtain ⟨P, hP, hPe⟩ := hleft
  obtain ⟨M, hM, hMe⟩ := glue_residual_matchings hu hv huv hP hN
  exact ⟨M, hM, by rw [hMe, hPe, hNe, Set.insert_union, Set.union_insert, Set.insert_idem]⟩

private theorem isTightCut_compl (hS : IsTightCut G S) : IsTightCut G Sᶜ := by
  intro M hM
  refine (existsUnique_congr fun e => ?_).mp (hS M hM)
  simp only [Set.mem_compl_iff, not_not]
  constructor <;> rintro ⟨x, hx, y, hy, hxy, rfl⟩ <;>
    exact ⟨y, hy, x, hx, hxy.symm, Sym2.eq_swap⟩

/-- Across a tight cut, a crossing pair belongs to some original perfect matching exactly
when each shore contraction admits a perfect matching selecting the same original edge.
The endpoint memberships ensure both shores are nonempty. Either side implies adjacency
of the pair in `G` and existence of a perfect matching of `G`. -/
theorem exists_perfectMatching_adj_iff_of_isTightCut
    (hS : IsTightCut G S) (hu : u ∈ S) (hv : v ∉ S) :
    (∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.Adj u v) ↔
      (∃ L, IsContractedPerfectMatching G Sᶜ L ∧ s(u, v) ∈ L) ∧
      (∃ R, IsContractedPerfectMatching G S R ∧ s(u, v) ∈ R) := by
  constructor
  · rintro ⟨M, hM, huv⟩
    have he := Subgraph.mem_edgeSet.mpr huv
    exact ⟨⟨_, project_perfectMatching (isTightCut_compl hS) hM,
      he, (contractShore_mem_edgeSet_iff u v).mpr ⟨M.adj_sub huv, Or.inl (not_not.mpr hu)⟩⟩,
      ⟨_, project_perfectMatching hS hM,
        he, (contractShore_mem_edgeSet_iff u v).mpr ⟨M.adj_sub huv, Or.inr hv⟩⟩⟩
  · rintro ⟨⟨L, hL, heL⟩, ⟨R, hR, heR⟩⟩
    obtain ⟨M, hM, hMe⟩ := glue_contracted_matchings hu hv hL hR heL heR
    exact ⟨M, hM, Subgraph.mem_edgeSet.mp (hMe.symm ▸ Or.inl heL)⟩

private theorem contractShore_none_mem (hS : S.Nonempty) :
    none ∈ (contractShore G S).vertexSet := by
  obtain ⟨x, hx⟩ := hS
  change none ∈ collapse S '' Set.univ
  exact ⟨x, Set.mem_univ _, by simp [collapse, hx]⟩

private theorem exists_matching_of_contraction_edge
    (hS : S.Nonempty) {e : Sym2 V} (he : e ∈ (contractShore G S).edgeSet)
    (hcover : ∀ e ∈ (contractShore G S).edgeSet,
      ∃ F, IsContractedPerfectMatching G S F ∧ e ∈ F)
    (hcover' : ∀ e ∈ (contractShore G Sᶜ).edgeSet,
      ∃ F, IsContractedPerfectMatching G Sᶜ F ∧ e ∈ F) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet := by
  obtain ⟨R, hR, heR⟩ := hcover e he
  obtain ⟨p, ⟨hpR, hpInc⟩, _⟩ := hR.2 none (contractShore_none_mem hS)
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := (contractShore_inc_none p).mp hpInc
  have hp : s(u, v) ∈ (contractShore G Sᶜ).edgeSet :=
    (contractShore_mem_edgeSet_iff u v).mpr ⟨huv, Or.inl (not_not.mpr hu)⟩
  obtain ⟨L, hL, hpL⟩ := hcover' _ hp
  obtain ⟨M, hM, hMe⟩ := glue_contracted_matchings hu hv hL hR hpL hpR
  exact ⟨M, hM, hMe.symm ▸ Or.inr heR⟩

/-- For a tight cut with two nonempty shores, every original edge belongs to a perfect
matching if and only if every surviving edge of each shore contraction belongs to a
contracted perfect matching. This is an independently derived edge-coverage equivalence
using the convention in [Schrijver2003], §37.1 (pp. 609–610). -/
theorem edge_coverage_iff_of_isTightCut (hS : IsTightCut G S)
    (h : S.Nonempty) (hc : Sᶜ.Nonempty) :
    (∀ e ∈ G.edgeSet, ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet) ↔
      (∀ e ∈ (contractShore G S).edgeSet,
        ∃ F, IsContractedPerfectMatching G S F ∧ e ∈ F) ∧
      (∀ e ∈ (contractShore G Sᶜ).edgeSet,
        ∃ F, IsContractedPerfectMatching G Sᶜ F ∧ e ∈ F) := by
  classical
  constructor
  · intro hcover
    have project {T : Set V} (ht : IsTightCut G T) (e) (he : e ∈ (contractShore G T).edgeSet) :
        ∃ F, IsContractedPerfectMatching G T F ∧ e ∈ F := by
      have heG : e ∈ G.edgeSet := (show e ∈ G.edgeSet ∧ _ from he).1
      obtain ⟨M, hM, heM⟩ := hcover e heG
      exact ⟨_, project_perfectMatching ht hM, heM, he⟩
    exact ⟨project hS, project (isTightCut_compl hS)⟩
  · rintro ⟨hcover, hcover'⟩ e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab := (SimpleGraph.mem_edgeSet (G := G)).mp he
      by_cases ha : a ∈ S
      · have he' : s(a, b) ∈ (contractShore G Sᶜ).edgeSet :=
          (contractShore_mem_edgeSet_iff a b).mpr ⟨hab, Or.inl (not_not.mpr ha)⟩
        have hcover'' := hcover
        rw [← compl_compl S] at hcover''
        exact exists_matching_of_contraction_edge hc he' hcover' hcover''
      · exact exists_matching_of_contraction_edge h
          ((contractShore_mem_edgeSet_iff a b).mpr ⟨hab, Or.inl ha⟩) hcover hcover'

private theorem singleton_isTightCut (G : SimpleGraph V) (x : V) :
    IsTightCut G {x} := by
  intro M hM
  obtain ⟨y, hxy, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM x
  refine ⟨s(x, y), ⟨x, rfl, y, (M.adj_sub hxy).ne.symm, hxy, rfl⟩, ?_⟩
  rintro e ⟨a, ha, b, _, hab, rfl⟩
  have ha' : a = x := ha
  subst a
  rw [huniq b hab]

private theorem path_four_leaf_residual :
    ∃ R : ((pathGraph 4).induce (({1} : Set (Fin 4))ᶜ \ {0})).Subgraph,
      R.IsPerfectMatching := by
  let a : (({1} : Set (Fin 4))ᶜ \ {0} : Set (Fin 4)) := ⟨2, by decide, by decide⟩
  let b : (({1} : Set (Fin 4))ᶜ \ {0} : Set (Fin 4)) := ⟨3, by decide, by decide⟩
  have hab : ((pathGraph 4).induce _).Adj a b := pathGraph_adj.mpr (Or.inl rfl)
  refine ⟨_, Subgraph.IsMatching.subgraphOfAdj hab, ?_⟩
  intro x
  rw [subgraphOfAdj_verts]
  have hx0 : x.val.val ≠ 0 := fun h => x.property.2 (Fin.ext h)
  have hx1 : x.val.val ≠ 1 := fun h => x.property.1 (Fin.ext h)
  rcases (show x.val.val = 2 ∨ x.val.val = 3 by omega) with hx | hx
  · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext (Fin.ext hx)))
  · exact Set.mem_insert_iff.mpr (Or.inr (Subtype.ext (Fin.ext hx)))

private theorem path_four_internal_residual :
    ¬ ∃ R : ((pathGraph 4).induce (({1} : Set (Fin 4))ᶜ \ {2})).Subgraph,
      R.IsPerfectMatching := by
  rintro ⟨R, hR⟩
  let a : (({1} : Set (Fin 4))ᶜ \ {2} : Set (Fin 4)) := ⟨0, by decide, by decide⟩
  obtain ⟨b, hab, _⟩ := Subgraph.isPerfectMatching_iff.mp hR a
  rcases pathGraph_adj.mp (show (pathGraph 4).Adj a.val b.val from R.adj_sub hab) with h | h
  · exact b.property.1 (Fin.ext h.symm)
  · change b.val.val + 1 = 0 at h
    omega

private theorem path_four_leaf_matching :
    ∃ M : (pathGraph 4).Subgraph, M.IsPerfectMatching ∧ M.Adj 1 0 := by
  let S : Set (Fin 4) := {1}
  have hleaf : (pathGraph 4).Adj 1 0 := pathGraph_adj.mpr (Or.inr rfl)
  have htight : IsTightCut (pathGraph 4) S := singleton_isTightCut _ 1
  have hleft := exists_edgePerfectMatching_contractShore_iff_residual
    (S := Sᶜ) (u := 0) (v := 1) (by decide) (not_not.mpr rfl) hleaf.symm
  rw [compl_compl, (Sym2.eq_swap : s((0 : Fin 4), 1) = s(1, 0))] at hleft
  refine (exists_perfectMatching_adj_iff_of_isTightCut htight rfl (by decide)).mpr
    ⟨hleft.mpr ⟨⊥, Subgraph.isPerfectMatching_iff.mpr ?_⟩,
      (exists_edgePerfectMatching_contractShore_iff_residual rfl (by decide) hleaf).mpr
        path_four_leaf_residual⟩
  exact fun x => (x.property.2 x.property.1).elim

-- On the four-vertex path, both original crossing edges become parallel. The leaf edge
-- lifts to a perfect matching, while the middle edge leaves vertex 0 without a partner.
-- The edge from 2 to 3 becomes a loop and is deleted. The shore {0, 1} is not tight
-- because the matching lifted across {1} uses no edge crossing {0, 1}. The surviving
-- middle edge prevents edge coverage across the singleton cut.
private example :
    let S : Set (Fin 4) := {1}
    let x : {x : Fin 4 // x ∉ Sᶜ} := ⟨1, not_not.mpr rfl⟩
    (contractShore (pathGraph 4) Sᶜ).IsLink s(1, 0) none (some x) ∧
    (contractShore (pathGraph 4) Sᶜ).IsLink s(1, 2) none (some x) ∧
    s((1 : Fin 4), 0) ≠ s(1, 2) ∧
    s(2, 3) ∉ (contractShore (pathGraph 4) Sᶜ).edgeSet ∧
    (∃ M : (pathGraph 4).Subgraph, M.IsPerfectMatching ∧ M.Adj 1 0) ∧
    (¬ ∃ M : (pathGraph 4).Subgraph, M.IsPerfectMatching ∧ M.Adj 1 2) ∧
    (¬ IsTightCut (pathGraph 4) {0, 1}) ∧
    ¬ (∀ e ∈ (pathGraph 4).edgeSet,
      ∃ M : (pathGraph 4).Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet) := by
  dsimp only
  let S : Set (Fin 4) := {1}
  have hleaf : (pathGraph 4).Adj 1 0 := pathGraph_adj.mpr (Or.inr rfl)
  have hmiddle : (pathGraph 4).Adj 1 2 := pathGraph_adj.mpr (Or.inl rfl)
  have htight : IsTightCut (pathGraph 4) S := singleton_isTightCut _ 1
  have hlift := path_four_leaf_matching
  refine ⟨?_, ?_, by decide, ?_, hlift, ?_, ?_, ?_⟩
  · rw [Sym2.eq_swap]
    exact contractShore_crossing_link (S := Sᶜ) (by decide) (not_not.mpr rfl) hleaf.symm
  · rw [Sym2.eq_swap]
    exact contractShore_crossing_link (S := Sᶜ) (by decide) (not_not.mpr rfl) hmiddle.symm
  · intro he
    have h2 : (2 : Fin 4) ∈ Sᶜ := by decide
    have h3 : (3 : Fin 4) ∈ Sᶜ := by decide
    exact ((contractShore_mem_edgeSet_iff 2 3).mp he).2.elim (fun h => h h2) (fun h => h h3)
  · intro h
    exact path_four_internal_residual
      ((exists_edgePerfectMatching_contractShore_iff_residual (S := S) rfl
        (by decide) hmiddle).mp
          ((exists_perfectMatching_adj_iff_of_isTightCut htight rfl (by decide)).mp h).2)
  · intro h
    obtain ⟨M, hM, hm10⟩ := hlift
    obtain ⟨_, ⟨a, ha, b, hb, hab, _⟩, _⟩ := h M hM
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · have hb1 : b = 1 := hM.1.eq_of_adj_left hab hm10.symm
      subst b
      exact hb (by decide)
    · have hb0 : b = 0 := hM.1.eq_of_adj_left hab hm10
      subst b
      exact hb (by decide)
  · intro hcover
    have h2 : (2 : Fin 4) ∈ Sᶜ := by decide
    have he := (contractShore_mem_edgeSet_iff (S := S) 1 2).mpr ⟨hmiddle, Or.inr h2⟩
    have hcontract := (edge_coverage_iff_of_isTightCut htight ⟨1, rfl⟩ ⟨2, h2⟩).mp hcover
    exact path_four_internal_residual
      ((exists_edgePerfectMatching_contractShore_iff_residual rfl h2 hmiddle).mp
        (hcontract.1 _ he))

-- The two outer edges form a disconnected graph. Contracting its leaf shore
-- preserves the matching edge between 2 and 3 inside the uncontracted shore.
private example :
    ∃ M : (pathGraph 4).Subgraph, M.IsPerfectMatching ∧ M.Adj 1 0 ∧
      ∃ F, IsContractedPerfectMatching M.spanningCoe ({0} : Set (Fin 4)) F ∧ s(2, 3) ∈ F := by
  obtain ⟨M, hM, hm10⟩ := path_four_leaf_matching
  let S : Set (Fin 4) := {0}
  have htop : (⊤ : M.spanningCoe.Subgraph).IsPerfectMatching := by
    simpa only [Subgraph.isPerfectMatching_iff, Subgraph.top_adj, Subgraph.spanningCoe_adj] using hM
  have h2 : (2 : Fin 4) ∈ Sᶜ := by decide
  have h23 : M.Adj 2 3 := by
    obtain ⟨y, hy, _⟩ := Subgraph.isPerfectMatching_iff.mp hM (3 : Fin 4)
    rcases pathGraph_adj.mp (M.adj_sub hy) with h | h
    · have hylt := y.isLt
      change 3 + 1 = y.val at h
      omega
    · have hy2 : y = 2 := Fin.ext (by
        change y.val + 1 = 3 at h
        change y.val = 2
        omega)
      exact hy2 ▸ hy.symm
  have he := (contractShore_mem_edgeSet_iff (G := M.spanningCoe) (S := S) 2 3).mpr
    ⟨h23, Or.inl h2⟩
  have hcover := (edge_coverage_iff_of_isTightCut (singleton_isTightCut M.spanningCoe 0)
    ⟨0, rfl⟩ ⟨2, h2⟩).mp (fun e he => ⟨⊤, htop, Subgraph.edgeSet_top.symm ▸ he⟩)
  exact ⟨M, hM, hm10, hcover.1 _ he⟩

-- A single edge on Bool. Deleting its endpoints leaves both residual shores empty.
private example :
    ∃ M : (⊤ : SimpleGraph Bool).Subgraph, M.IsPerfectMatching ∧ M.Adj false true := by
  let S : Set Bool := {false}
  have htight : IsTightCut (⊤ : SimpleGraph Bool) S := singleton_isTightCut _ false
  have huv : (⊤ : SimpleGraph Bool).Adj false true := by decide
  have hleft := exists_edgePerfectMatching_contractShore_iff_residual
    (S := Sᶜ) (u := true) (v := false) (by decide) (not_not.mpr rfl) huv.symm
  rw [compl_compl, (Sym2.eq_swap : s(true, false) = s(false, true))] at hleft
  apply (exists_perfectMatching_adj_iff_of_isTightCut htight rfl (by decide)).mpr
  refine ⟨hleft.mpr ⟨⊥, Subgraph.isPerfectMatching_iff.mpr ?_⟩,
    (exists_edgePerfectMatching_contractShore_iff_residual (S := S) rfl (by decide) huv).mpr
      ⟨⊥, Subgraph.isPerfectMatching_iff.mpr ?_⟩⟩
  · exact fun x => (x.property.2 x.property.1).elim
  · rintro ⟨x, hx, hx'⟩
    cases x
    · exact (hx rfl).elim
    · exact (hx' rfl).elim

end Cslib.ForMathlib.SimpleGraph
