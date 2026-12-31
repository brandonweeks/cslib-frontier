/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Perfect matchings across a cut

A specified crossing edge can be the unique crossing edge of a perfect matching precisely when
each shore, with its endpoint of that edge removed, has a perfect matching. This is an
independently derived simple-graph result in the setting of tight cuts discussed in
[A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003],
Vol. A (Springer, 2003), Chapter 37.

## Main results

* `exists_perfectMatching_crossing_iff` splits and glues perfect matchings at a fixed crossing edge.
* `exists_perfectMatching_adj_iff_of_tight` tests edge membership in a perfect matching across a
  tight cut.
-/

public section

open SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}

private theorem restrict_perfectMatching {M : G.Subgraph} (hM : M.IsPerfectMatching)
    {T : Set V} (hT : ∀ ⦃x y⦄, x ∈ T → M.Adj x y → y ∈ T) :
    ∃ N : (G.induce T).Subgraph, N.IsPerfectMatching := by
  let f : G.induce T →g G := Hom.comap Subtype.val G
  refine ⟨M.comap f, Subgraph.isPerfectMatching_iff.mpr fun x => ?_⟩
  obtain ⟨y, hxy, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM x.val
  exact ⟨⟨y, hT x.property hxy⟩, ⟨M.adj_sub hxy, hxy⟩,
    fun z hxz => Subtype.ext (huniq z.val hxz.2)⟩

private theorem split_shore {M : G.Subgraph} (hM : M.IsPerfectMatching) (huv : M.Adj u v)
    (hu : u ∈ S) (hv : v ∉ S)
    (hcross : ∀ ⦃x y⦄, x ∈ S → y ∉ S → M.Adj x y → s(x, y) = s(u, v)) :
    ∃ N : (G.induce (S \ {u})).Subgraph, N.IsPerfectMatching := by
  apply restrict_perfectMatching hM
  intro x y hx hxy
  have hxu : x ≠ u := hx.2
  refine ⟨?_, ?_⟩
  · by_contra hy
    rcases Sym2.eq_iff.mp (hcross hx.1 hy hxy) with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hxu rfl
    · exact hy hu
  · intro hy
    subst y
    exact hv (hM.1.eq_of_adj_left hxy.symm huv ▸ hx.1)

private theorem map_verts_eq {T : Set V} {N : (G.induce T).Subgraph}
    (hN : N.IsSpanning) : (N.map (Hom.comap Subtype.val G)).verts = T := by
  change Set.image Subtype.val N.verts = T
  rw [hN.verts_eq_univ, Set.image_univ, Subtype.range_coe]

/-- A perfect matching with sole crossing edge `s(u, v)` exists exactly when both shores admit
perfect matchings after deleting their respective endpoints of that edge. -/
theorem exists_perfectMatching_crossing_iff (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v) :
    (∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.Adj u v ∧
      ∀ ⦃x y⦄, x ∈ S → y ∉ S → M.Adj x y → s(x, y) = s(u, v)) ↔
    (∃ L : (G.induce (S \ {u})).Subgraph, L.IsPerfectMatching) ∧
    (∃ R : (G.induce (Sᶜ \ {v})).Subgraph, R.IsPerfectMatching) := by
  classical
  constructor
  · rintro ⟨M, hM, hmuv, hcross⟩
    refine ⟨split_shore hM hmuv hu hv hcross, split_shore hM hmuv.symm hv (not_not.mpr hu) ?_⟩
    intro x y hx hy hxy
    rw [Sym2.eq_swap, hcross (not_not.mp hy) hx hxy.symm, Sym2.eq_swap]
  · rintro ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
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
    refine ⟨(L' ⊔ R') ⊔ E, ⟨hmatch, ?_⟩,
      Subgraph.sup_adj.mpr (.inr (subgraphOfAdj_adj_self huv)), ?_⟩
    · intro x
      rw [Subgraph.verts_sup, Subgraph.verts_sup, hLverts, hRverts, hEverts]
      by_cases hxu : x = u
      · exact Or.inr (Set.mem_insert_iff.mpr (Or.inl hxu))
      by_cases hxv : x = v
      · exact Or.inr (Set.mem_insert_iff.mpr (Or.inr hxv))
      by_cases hx : x ∈ S
      · exact Or.inl (Or.inl ⟨hx, hxu⟩)
      · exact Or.inl (Or.inr ⟨hx, hxv⟩)
    · intro x y hx hy hxy
      rcases Subgraph.sup_adj.mp hxy with hxy | hxy
      · rcases Subgraph.sup_adj.mp hxy with hxy | hxy
        · have hyL := hxy.snd_mem
          rw [hLverts] at hyL
          exact (hy hyL.1).elim
        · have hxR := hxy.fst_mem
          rw [hRverts] at hxR
          exact (hxR.1 hx).elim
      · have he : s(x, y) ∈ E.edgeSet := Subgraph.mem_edgeSet.mpr hxy
        rw [edgeSet_subgraphOfAdj] at he
        exact he

/-- If every perfect matching has exactly one crossing edge, the two residual perfect matchings
test whether the specified crossing edge belongs to any perfect matching. -/
theorem exists_perfectMatching_adj_iff_of_tight (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v)
    (htight : ∀ M : G.Subgraph, M.IsPerfectMatching →
      ∃! e, e ∈ M.edgeSet ∧ ∃ x ∈ S, ∃ y ∉ S, e = s(x, y)) :
    (∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.Adj u v) ↔
    (∃ L : (G.induce (S \ {u})).Subgraph, L.IsPerfectMatching) ∧
    (∃ R : (G.induce (Sᶜ \ {v})).Subgraph, R.IsPerfectMatching) := by
  have h := exists_perfectMatching_crossing_iff hu hv huv
  constructor
  · rintro ⟨M, hM, hmuv⟩
    refine h.mp ⟨M, hM, hmuv, fun x y hx hy hxy => ?_⟩
    exact (htight M hM).unique
      ⟨Subgraph.mem_edgeSet.mpr hxy, x, hx, y, hy, rfl⟩
      ⟨Subgraph.mem_edgeSet.mpr hmuv, u, hu, v, hv, rfl⟩
  · intro hres
    obtain ⟨M, hM, hmuv, _⟩ := h.mpr hres
    exact ⟨M, hM, hmuv⟩

-- The middle edge crosses the tight singleton cut, but the residual leaves are isolated.
private example : ¬ ∃ M : (pathGraph 4).Subgraph, M.IsPerfectMatching ∧ M.Adj 1 2 := by
  let S : Set (Fin 4) := {1}
  have htight (M : (pathGraph 4).Subgraph) (hM : M.IsPerfectMatching) :
      ∃! e, e ∈ M.edgeSet ∧ ∃ x ∈ S, ∃ y ∉ S, e = s(x, y) := by
    obtain ⟨y, hy, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM 1
    refine ⟨s(1, y), ⟨Subgraph.mem_edgeSet.mpr hy, 1, rfl, y, hy.ne.symm, rfl⟩, ?_⟩
    rintro e ⟨he, x, hx, z, _, rfl⟩
    have : x = 1 := hx
    subst x
    rw [huniq z (Subgraph.mem_edgeSet.mp he)]
  intro h
  obtain ⟨R, hR⟩ := ((exists_perfectMatching_adj_iff_of_tight (S := S) rfl (by decide)
    (pathGraph_adj.mpr (Or.inl rfl)) htight).mp h).2
  let x : (({1} : Set (Fin 4))ᶜ \ {2} : Set (Fin 4)) :=
    ⟨0, by decide, by decide⟩
  obtain ⟨y, hxy, _⟩ := Subgraph.isPerfectMatching_iff.mp hR x
  have h := pathGraph_adj.mp (show (pathGraph 4).Adj x.val y.val from R.adj_sub hxy)
  have hy : y.val.val = 1 := by
    change 0 + 1 = y.val.val ∨ y.val.val + 1 = 0 at h
    omega
  exact y.property.1 (Fin.ext hy)

-- A single edge on Bool, with both residual shores empty.
private example :
    ∃ M : (⊤ : SimpleGraph Bool).Subgraph, M.IsPerfectMatching ∧ M.Adj false true ∧
      ∀ ⦃x y⦄, x ∈ ({false} : Set Bool) → y ∉ ({false} : Set Bool) →
        M.Adj x y → s(x, y) = s(false, true) := by
  have huv : (⊤ : SimpleGraph Bool).Adj false true := by decide
  apply (exists_perfectMatching_crossing_iff (S := {false}) rfl (by decide) huv).mpr
  refine ⟨⟨⊥, Subgraph.isPerfectMatching_iff.mpr fun x => (x.property.2 x.property.1).elim⟩,
    ⟨⊥, Subgraph.isPerfectMatching_iff.mpr ?_⟩⟩
  rintro ⟨x, hx, hx'⟩
  cases x
  · exact (hx rfl).elim
  · exact (hx' rfl).elim

end Cslib.ForMathlib.SimpleGraph
