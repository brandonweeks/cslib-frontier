/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TightCutMatching
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Set.Card
import all CslibFrontier.Foundations.Combinatorics.SimpleGraph.TightCutMatching

/-!
# Affine dimension across a tight cut

The perfect matching incidence vectors are indexed by edge IDs. The two shore contractions
retain their common crossing edges with their original IDs, even when contraction creates
parallel edges.

## Main definitions

* `matchingCutEdges` is the set of edge IDs common to the two shore contractions.
* `perfectMatchingVectors` and `contractedPerfectMatchingVectors` are the corresponding
  sets of perfect matching incidence vectors.

## Main results

* `mem_matchingCutEdges_iff` characterizes crossing IDs by their endpoints.
* `finrank_perfectMatching_of_isTightCut` gives the two-contraction dimension formula.

## References

[A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003],
Vol. A (Springer, 2003), §37.1, Theorem 37.1, equation (37.2), printed p. 610.
The source uses the dimension of the convex hull, which has the same affine span as its
incidence-vector generators. The input here is simple, and the contractions are multigraphs.
-/

public section

open SimpleGraph AffineSubspace Module

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {S : Set V}

/-- The edge IDs crossing the cut, equivalently those surviving in both contractions. -/
noncomputable def matchingCutEdges (G : SimpleGraph V) (S : Set V) : Set (Sym2 V) :=
  (contractShore G S).edgeSet ∩ (contractShore G Sᶜ).edgeSet

open Classical in
/-- The real incidence vectors of the perfect matchings, indexed by original edges. -/
noncomputable def perfectMatchingVectors (G : SimpleGraph V) : Set (G.edgeSet → ℝ) :=
  Set.range fun M : {M : G.Subgraph // M.IsPerfectMatching} =>
    fun e => if e.val ∈ M.val.edgeSet then 1 else 0

open Classical in
/-- The real incidence vectors of perfect matchings of the shore contraction, indexed by
surviving original edge IDs. -/
noncomputable def contractedPerfectMatchingVectors (G : SimpleGraph V) (S : Set V) :
    Set ((contractShore G S).edgeSet → ℝ) :=
  Set.range fun F : {F // IsContractedPerfectMatching G S F} =>
    fun e => if e.val ∈ F.val then 1 else 0

/-- The shared surviving edge IDs are exactly the edges crossing the shore. -/
theorem mem_matchingCutEdges_iff {e : Sym2 V} :
    e ∈ matchingCutEdges G S ↔ ∃ a ∈ S, ∃ b ∉ S, G.Adj a b ∧ e = s(a, b) := by
  constructor
  · intro he
    rcases he with ⟨h₁, h₂⟩
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hab, hout⟩ := (contractShore_mem_edgeSet_iff a b).mp h₁
      have hin : a ∈ S ∨ b ∈ S := by
        simpa only [Set.mem_compl_iff, not_not] using
          ((contractShore_mem_edgeSet_iff a b).mp h₂).2
      by_cases ha : a ∈ S
      · exact ⟨a, ha, b, hout.resolve_left (not_not.mpr ha), hab, rfl⟩
      · exact ⟨b, hin.resolve_left ha, a, ha, hab.symm, Sym2.eq_swap⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨(contractShore_crossing_link ha hb hab).edge_mem,
      Sym2.eq_swap ▸
        (contractShore_crossing_link (S := Sᶜ) hb (not_not.mpr ha) hab.symm).edge_mem⟩

private theorem survives_either (e : G.edgeSet) :
    e.val ∈ (contractShore G S).edgeSet ∨ e.val ∈ (contractShore G Sᶜ).edgeSet := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    by_cases ha : a ∈ S
    · exact Or.inr ((contractShore_mem_edgeSet_iff a b).mpr ⟨he, Or.inl (not_not.mpr ha)⟩)
    · exact Or.inl ((contractShore_mem_edgeSet_iff a b).mpr ⟨he, Or.inl ha⟩)

private noncomputable abbrev edgeRestriction {E : Type*} {A B : Set E} (h : A ⊆ B) :
    (B → ℝ) →ₗ[ℝ] A → ℝ :=
  LinearMap.funLeft ℝ ℝ (Set.inclusion h)

private noncomputable abbrev restrictPair (G : SimpleGraph V) (S : Set V) :=
  (edgeRestriction (contractShore_edgeSet_subset (G := G) (S := S))).prod
    (edgeRestriction (contractShore_edgeSet_subset (G := G) (S := Sᶜ)))

private noncomputable abbrev cutLeft (G : SimpleGraph V) (S : Set V) :=
  edgeRestriction (A := matchingCutEdges G S) Set.inter_subset_left

private noncomputable abbrev cutRight (G : SimpleGraph V) (S : Set V) :=
  edgeRestriction (A := matchingCutEdges G S) Set.inter_subset_right

private theorem restrictPair_injective : Function.Injective (restrictPair G S) := by
  intro x y h
  funext e
  rcases survives_either (S := S) e with he | he
  · exact congrFun (congrArg Prod.fst h) ⟨e.val, he⟩
  · exact congrFun (congrArg Prod.snd h) ⟨e.val, he⟩

private theorem contracted_cut_unique (hS : S.Nonempty) {F : Set (Sym2 V)}
    (hF : IsContractedPerfectMatching G S F) :
    ∃! e : matchingCutEdges G S, e.val ∈ F := by
  obtain ⟨x, hx⟩ := hS
  have hn : none ∈ (contractShore G S).vertexSet := by
    change none ∈ collapse S '' Set.univ
    exact ⟨x, Set.mem_univ _, by simp [collapse, hx]⟩
  obtain ⟨e, ⟨heF, he⟩, hu⟩ := hF.2 none hn
  refine ⟨⟨e, mem_matchingCutEdges_iff.mpr ((contractShore_inc_none e).mp he)⟩,
    heF, fun p hp => Subtype.ext (hu _ ⟨hp, ?_⟩)⟩
  exact (contractShore_inc_none p.val).mpr (mem_matchingCutEdges_iff.mp p.property)

private abbrev cutDifference {X Y Z : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (f : X →ₗ[ℝ] Z) (g : Y →ₗ[ℝ] Z) : X × Y →ₗ[ℝ] Z :=
  f.comp (LinearMap.fst ℝ X Y) - g.comp (LinearMap.snd ℝ X Y)

private noncomputable abbrev coordinateUnit {ι : Type*} (i : ι) : ι → ℝ := by
  classical
  exact fun j => if j = i then 1 else 0

private theorem basisFun_eq_coordinateUnit {ι : Type*} [Finite ι] :
    ⇑(Pi.basisFun ℝ ι) = coordinateUnit := by
  classical
  funext i j
  rw [Pi.basisFun_apply]
  by_cases h : j = i
  · subst j
    simp [coordinateUnit]
  · rw [Pi.single_eq_of_ne h]
    simp [coordinateUnit, h]

section Affine

variable {X Y ι : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {f : X →ₗ[ℝ] (ι → ℝ)} {g : Y →ₗ[ℝ] (ι → ℝ)} {A : Set X} {B : Set Y}

private theorem map_mem_span {W : Type*} [AddCommGroup W] [Module ℝ W]
    {P : AffineSubspace ℝ (X × Y)} (l : W →ₗ[ℝ] X × Y)
    {T : Set W} (hl : ∀ t ∈ T, l t ∈ P) {t} (ht : t ∈ affineSpan ℝ T) : l t ∈ P := by
  have hle : (affineSpan ℝ T).map l.toAffineMap ≤ P := by
    rw [map_span, affineSpan_le]
    rintro _ ⟨w, hw, rfl⟩
    exact hl w hw
  exact hle ⟨t, ht, rfl⟩

private theorem affineSpan_compatible [Finite ι]
    (hA : f '' A = Set.range (coordinateUnit (ι := ι)))
    (hB : g '' B = Set.range (coordinateUnit (ι := ι))) :
    affineSpan ℝ {p : X × Y | p.1 ∈ A ∧ p.2 ∈ B ∧ f p.1 = g p.2} =
      ((affineSpan ℝ A).prod (affineSpan ℝ B)) ⊓
        (LinearMap.ker (cutDifference f g)).toAffineSubspace := by
  rw [← basisFun_eq_coordinateUnit] at hA hB
  let basis := Pi.basisFun ℝ ι
  let P : AffineSubspace ℝ (X × Y) :=
    affineSpan ℝ {p : X × Y | p.1 ∈ A ∧ p.2 ∈ B ∧ f p.1 = g p.2}
  change P = _
  have hker (p : X × Y) :
      p ∈ (LinearMap.ker (cutDifference f g)).toAffineSubspace ↔ f p.1 = g p.2 :=
    sub_eq_zero
  refine le_antisymm (affineSpan_le.mpr ?_) ?_
  · rintro p ⟨hx, hy, hp⟩
    exact ⟨⟨subset_affineSpan ℝ A hx, subset_affineSpan ℝ B hy⟩, (hker p).mpr hp⟩
  have ha' (i : ι) : ∃ a ∈ A, f a = basis i := by
    change basis i ∈ f '' A
    rw [hA]
    exact Set.mem_range_self i
  have hb' (i : ι) : ∃ b ∈ B, g b = basis i := by
    change basis i ∈ g '' B
    rw [hB]
    exact Set.mem_range_self i
  choose a ha hfa using ha'
  choose b hb hgb using hb'
  -- Extend one chosen generator on each side per crossing label to linear sections.
  let σA : (ι → ℝ) →ₗ[ℝ] X := basis.constr ℝ a
  let σB : (ι → ℝ) →ₗ[ℝ] Y := basis.constr ℝ b
  have hσA (i) : σA (basis i) = a i := basis.constr_basis ℝ a i
  have hσB (i) : σB (basis i) = b i := basis.constr_basis ℝ b i
  let liftA : X →ₗ[ℝ] X × Y := LinearMap.id.prod (σB.comp f)
  let liftB : Y →ₗ[ℝ] X × Y := (σA.comp g).prod LinearMap.id
  let liftC : (ι → ℝ) →ₗ[ℝ] X × Y := σA.prod σB
  rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hp⟩
  have hxy : f x = g y := (hker (x, y)).mp hp
  have hx' : liftA x ∈ P := map_mem_span liftA (T := A) (fun w hw => by
    have hw' : f w ∈ Set.range basis := by
      rw [← hA]
      exact Set.mem_image_of_mem f hw
    obtain ⟨i, hi⟩ := hw'
    apply subset_affineSpan ℝ
    change w ∈ A ∧ σB (f w) ∈ B ∧ f w = g (σB (f w))
    rw [← hi, hσB, hgb]
    exact ⟨hw, hb i, rfl⟩) hx
  have hy' : liftB y ∈ P := map_mem_span liftB (T := B) (fun w hw => by
    have hw' : g w ∈ Set.range basis := by
      rw [← hB]
      exact Set.mem_image_of_mem g hw
    obtain ⟨i, hi⟩ := hw'
    apply subset_affineSpan ℝ
    change σA (g w) ∈ A ∧ w ∈ B ∧ f (σA (g w)) = g w
    rw [← hi, hσA, hfa]
    exact ⟨ha i, hw, rfl⟩) hy
  have hfx : f x ∈ affineSpan ℝ (Set.range basis) := by
    have hm : f x ∈ (affineSpan ℝ A).map f.toAffineMap := ⟨x, hx, rfl⟩
    rw [map_span] at hm
    change f x ∈ affineSpan ℝ (f '' A) at hm
    rwa [hA] at hm
  have hc : liftC (f x) ∈ P := map_mem_span liftC (T := Set.range basis) (by
    rintro _ ⟨i, rfl⟩
    apply subset_affineSpan ℝ
    change σA (basis i) ∈ A ∧ σB (basis i) ∈ B ∧ f (σA (basis i)) = g (σB (basis i))
    rw [hσA, hσB, hfa, hgb]
    exact ⟨ha i, hb i, rfl⟩) hfx
  -- Subtract the lift of the common coordinates, counted in both side lifts.
  have h := P.smul_vsub_vadd_mem 1 hx' hc hy'
  have heq : (1 : ℝ) • (liftA x -ᵥ liftC (f x)) +ᵥ liftB y = (x, y) := by
    rw [one_smul]
    apply Prod.ext
    · change x - σA (f x) + σA (g y) = x
      rw [hxy, sub_add_cancel]
    · change σB (f x) - σB (f x) + y = y
      rw [sub_self, zero_add]
  exact heq ▸ h

private theorem map_span_direction {P Q : Type*}
    [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
    {l : P →ₗ[ℝ] Q} {E : Set P} {F : Set Q} (h : l '' E = F) :
    (affineSpan ℝ E).direction.map l = (affineSpan ℝ F).direction := by
  rw [← show ((affineSpan ℝ E).map l.toAffineMap).direction =
    (affineSpan ℝ E).direction.map l from map_direction _ _, map_span]
  change (affineSpan ℝ (l '' E)).direction = _
  rw [h]

private theorem finrank_compatible [Module.Finite ℝ X] [Module.Finite ℝ Y]
    [Fintype ι] [Nonempty ι]
    (hA : f '' A = Set.range (coordinateUnit (ι := ι)))
    (hB : g '' B = Set.range (coordinateUnit (ι := ι))) :
    let Q := ((affineSpan ℝ A).prod (affineSpan ℝ B)) ⊓
      (LinearMap.ker (cutDifference f g)).toAffineSubspace
    finrank ℝ Q.direction + Fintype.card ι =
      finrank ℝ (affineSpan ℝ A).direction + finrank ℝ (affineSpan ℝ B).direction + 1 := by
  rw [← basisFun_eq_coordinateUnit] at hA hB
  let basis := Pi.basisFun ℝ ι
  let U := affineSpan ℝ A
  let W := affineSpan ℝ B
  let C := affineSpan ℝ (Set.range basis)
  let d := cutDifference f g
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi : basis i ∈ Set.range basis := Set.mem_range_self i
  obtain ⟨a, ha, hfa⟩ := (show basis i ∈ f '' A by rw [hA]; exact hi)
  obtain ⟨b, hb, hgb⟩ := (show basis i ∈ g '' B by rw [hB]; exact hi)
  have haU : a ∈ U := subset_affineSpan ℝ A ha
  have hbW : b ∈ W := subset_affineSpan ℝ B hb
  have hpt : (a, b) ∈ U.prod W ⊓ (LinearMap.ker d).toAffineSubspace :=
    ⟨⟨haU, hbW⟩, show f a - g b = 0 from sub_eq_zero.mpr (hfa.trans hgb.symm)⟩
  have hprod : (U.prod W).direction = U.direction.prod W.direction :=
    direction_prod_eq ((nonempty_iff_ne_bot U).mp ⟨a, haU⟩)
      ((nonempty_iff_ne_bot W).mp ⟨b, hbW⟩)
  have hfd : U.direction.map f = C.direction := map_span_direction hA
  have hgd : W.direction.map g = C.direction := map_span_direction hB
  let D := U.direction.prod W.direction
  let L := d.domRestrict D
  -- The two directions have the same image, which is already attained on the left.
  have hrange : LinearMap.range L = C.direction := by
    ext z
    constructor
    · rintro ⟨⟨⟨x, y⟩, hx, hy⟩, rfl⟩
      change f x - g y ∈ C.direction
      exact C.direction.sub_mem
        (hfd ▸ Submodule.mem_map_of_mem hx) (hgd ▸ Submodule.mem_map_of_mem hy)
    · intro hz
      rw [← hfd] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      refine ⟨⟨(x, 0), hx, W.direction.zero_mem⟩, ?_⟩
      change f x - g 0 = f x
      rw [map_zero, sub_zero]
  have hker : LinearMap.ker L = (D ⊓ LinearMap.ker d).comap D.subtype := by
    ext z
    exact ⟨fun hz => ⟨z.property, hz⟩, fun hz => hz.2⟩
  have hk := (Submodule.comapSubtypeEquivOfLe
    (inf_le_left : D ⊓ LinearMap.ker d ≤ D)).finrank_eq
  have hD : finrank ℝ D = finrank ℝ U.direction + finrank ℝ W.direction := by
    rw [(Submodule.prodEquiv U.direction W.direction).finrank_eq, Module.finrank_prod]
  have h := L.finrank_range_add_finrank_ker
  rw [hrange, hker, hk, hD] at h
  have hc : finrank ℝ C.direction + 1 = Fintype.card ι := by
    rw [direction_affineSpan]
    exact basis.linearIndependent.affineIndependent.finrank_vectorSpan_add_one
  change finrank ℝ (U.prod W ⊓ (LinearMap.ker d).toAffineSubspace).direction + _ = _
  rw [direction_inf_of_mem_inf hpt, hprod, Submodule.toAffineSubspace_direction]
  change finrank ℝ ↥(D ⊓ LinearMap.ker d) + _ =
    finrank ℝ U.direction + finrank ℝ W.direction + 1
  omega

end Affine

private theorem cut_shores_nonempty (hcut : (matchingCutEdges G S).Nonempty) :
    S.Nonempty ∧ Sᶜ.Nonempty := by
  obtain ⟨e, he⟩ := hcut
  obtain ⟨x, hx, y, hy, _, _⟩ := mem_matchingCutEdges_iff.mp he
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩

private theorem matchingCutEdges_compl :
    matchingCutEdges G Sᶜ = matchingCutEdges G S := by
  unfold matchingCutEdges
  rw [compl_compl, Set.inter_comm]

private theorem restrictPair_image (ht : IsTightCut G S) (hcut : (matchingCutEdges G S).Nonempty) :
    restrictPair G S '' perfectMatchingVectors G =
      {p | p.1 ∈ contractedPerfectMatchingVectors G S ∧
        p.2 ∈ contractedPerfectMatchingVectors G Sᶜ ∧
        cutLeft G S p.1 = cutRight G S p.2} := by
  classical
  ext z
  constructor
  · rintro ⟨_, ⟨⟨M, hM⟩, rfl⟩, rfl⟩
    have hproj {T : Set V} (hT : IsTightCut G T) :
        (edgeRestriction (contractShore_edgeSet_subset (G := G) (S := T)))
            (fun e => if e.val ∈ M.edgeSet then 1 else 0) ∈
          contractedPerfectMatchingVectors G T := by
      refine ⟨⟨_, isContractedPerfectMatching_inter_edgeSet hM (fun _ => hT M hM)⟩, ?_⟩
      funext e
      simp only [edgeRestriction, LinearMap.funLeft_apply, Set.mem_inter_iff,
        e.property, and_true]
    exact ⟨hproj ht, hproj (isTightCut_compl ht), rfl⟩
  · obtain ⟨x, y⟩ := z
    rintro ⟨⟨⟨F, hF⟩, rfl⟩, ⟨⟨H, hH⟩, rfl⟩, hcompat⟩
    obtain ⟨e, heF, _⟩ := contracted_cut_unique (cut_shores_nonempty hcut).1 hF
    have heq := congrFun hcompat e
    change (if e.val ∈ F then (1 : ℝ) else 0) = (if e.val ∈ H then 1 else 0) at heq
    have heH : e.val ∈ H := by
      by_contra hn
      simp [heF, hn] at heq
    obtain ⟨M, hM, hE⟩ := exists_perfectMatching_edgeSet_union_of_contractShore hH hF heH heF
    have hleft := union_inter_contractShore_edgeSet hF hH heF heH
    have hF' : IsContractedPerfectMatching G Sᶜᶜ F := by rwa [compl_compl]
    have hright := union_inter_contractShore_edgeSet hH hF' heH heF
    refine ⟨_, ⟨⟨M, hM⟩, rfl⟩, Prod.ext ?_ ?_⟩
    · funext p
      change (if p.val ∈ M.edgeSet then (1 : ℝ) else 0) = (if p.val ∈ F then 1 else 0)
      rw [hE, Set.union_comm]
      have hp : p.val ∈ F ∪ H ↔ p.val ∈ F := by
        calc
          p.val ∈ F ∪ H ↔ p.val ∈ (F ∪ H) ∩ (contractShore G S).edgeSet :=
            ⟨fun h => ⟨h, p.property⟩, fun h => h.1⟩
          _ ↔ p.val ∈ F := by rw [hleft]
      simp [hp]
    · funext p
      change (if p.val ∈ M.edgeSet then (1 : ℝ) else 0) = (if p.val ∈ H then 1 else 0)
      rw [hE]
      have hp : p.val ∈ H ∪ F ↔ p.val ∈ H := by
        calc
          p.val ∈ H ∪ F ↔ p.val ∈ (H ∪ F) ∩ (contractShore G Sᶜ).edgeSet :=
            ⟨fun h => ⟨h, p.property⟩, fun h => h.1⟩
          _ ↔ p.val ∈ H := by rw [hright]
      simp [hp]

private theorem cut_image {T : Set V}
    (hsub : matchingCutEdges G S ⊆ (contractShore G T).edgeSet)
    (hcut : ∀ F, IsContractedPerfectMatching G T F → ∃! e : matchingCutEdges G S, e.val ∈ F)
    (hcover : ∀ e ∈ (contractShore G T).edgeSet,
      ∃ F, IsContractedPerfectMatching G T F ∧ e ∈ F) :
    edgeRestriction hsub '' contractedPerfectMatchingVectors G T =
      Set.range (coordinateUnit (ι := matchingCutEdges G S)) := by
  classical
  have hi {F : Set (Sym2 V)} {i : matchingCutEdges G S}
      (hunique : ∀ j : matchingCutEdges G S, j.val ∈ F ↔ j = i) :
      (fun j : matchingCutEdges G S => if j.val ∈ F then (1 : ℝ) else 0) =
        coordinateUnit i := by
    funext j
    dsimp only [coordinateUnit]
    by_cases h : j = i
    · subst j
      simp [(hunique i).mpr rfl]
    · simp [(hunique j).not.mpr h, h]
  ext z
  constructor
  · rintro ⟨_, ⟨⟨F, hF⟩, rfl⟩, rfl⟩
    obtain ⟨i, hiF, hu⟩ := hcut F hF
    exact ⟨i, (hi (fun j => ⟨hu j, fun h => h.symm ▸ hiF⟩)).symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨F, hF, hiF⟩ := hcover i.val (hsub i.property)
    obtain ⟨j, _, hu⟩ := hcut F hF
    refine ⟨_, ⟨⟨F, hF⟩, rfl⟩,
      hi (fun k => ⟨fun hk => ?_, fun e => e.symm ▸ hiF⟩)⟩
    exact (hu k hk).trans (hu i hiF).symm

private theorem cut_images (ht : IsTightCut G S)
    (hcut : (matchingCutEdges G S).Nonempty)
    (hcover : ∀ e ∈ G.edgeSet, ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet) :
    cutLeft G S '' contractedPerfectMatchingVectors G S =
        Set.range (coordinateUnit (ι := matchingCutEdges G S)) ∧
      cutRight G S '' contractedPerfectMatchingVectors G Sᶜ =
        Set.range (coordinateUnit (ι := matchingCutEdges G S)) := by
  obtain ⟨hS, hSc⟩ := cut_shores_nonempty hcut
  obtain ⟨hleft, hright⟩ := (edge_coverage_iff_of_isTightCut ht).mp hcover
  refine ⟨cut_image Set.inter_subset_left (fun _ => contracted_cut_unique hS) hleft,
    cut_image Set.inter_subset_right (fun F hF => ?_) hright⟩
  rw [← matchingCutEdges_compl (G := G) (S := S)]
  exact contracted_cut_unique hSc hF

private theorem map_perfectMatchingSpan [Finite (matchingCutEdges G S)] (ht : IsTightCut G S)
    (hcut : (matchingCutEdges G S).Nonempty)
    (hA : cutLeft G S '' contractedPerfectMatchingVectors G S =
      Set.range (coordinateUnit (ι := matchingCutEdges G S)))
    (hB : cutRight G S '' contractedPerfectMatchingVectors G Sᶜ =
      Set.range (coordinateUnit (ι := matchingCutEdges G S))) :
    (affineSpan ℝ (perfectMatchingVectors G)).map (restrictPair G S).toAffineMap =
      ((affineSpan ℝ (contractedPerfectMatchingVectors G S)).prod
        (affineSpan ℝ (contractedPerfectMatchingVectors G Sᶜ))) ⊓
        (LinearMap.ker (cutDifference (cutLeft G S) (cutRight G S))).toAffineSubspace := by
  rw [map_span, show (restrictPair G S).toAffineMap '' perfectMatchingVectors G =
    _ from restrictPair_image ht hcut]
  exact affineSpan_compatible hA hB

/-- Schrijver's two-contraction affine dimension formula (Theorem 37.1, equation (37.2))
for finite simple input. Each original edge belongs to a perfect matching. Tightness requires
exactly one crossing edge in each perfect matching. The nonempty cut hypothesis rules out
vacuous edge coverage and tightness: under these assumptions it is equivalent to the existence
of a perfect matching, and forces both shores to be nonempty. The shore sizes are then odd
since the crossing matched edge leaves the other vertices on each shore paired internally.
Singleton shores are allowed. The equation is balanced in natural numbers. -/
theorem finrank_perfectMatching_of_isTightCut [Finite V] (ht : IsTightCut G S)
    (hcover : ∀ e ∈ G.edgeSet, ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet)
    (hcut : (matchingCutEdges G S).Nonempty) :
    finrank ℝ (affineSpan ℝ (perfectMatchingVectors G)).direction +
        Nat.card (matchingCutEdges G S) =
      finrank ℝ (affineSpan ℝ (contractedPerfectMatchingVectors G S)).direction +
        finrank ℝ (affineSpan ℝ (contractedPerfectMatchingVectors G Sᶜ)).direction + 1 := by
  classical
  let : Fintype (matchingCutEdges G S) := Fintype.ofFinite _
  let : Fintype (contractShore G S).edgeSet := Fintype.ofFinite _
  let : Fintype (contractShore G Sᶜ).edgeSet := Fintype.ofFinite _
  let : Nonempty (matchingCutEdges G S) := hcut.to_subtype
  obtain ⟨hA, hB⟩ := cut_images ht hcut hcover
  have hd := finrank_compatible hA hB
  have hinj := (Submodule.equivMapOfInjective (restrictPair G S)
    (restrictPair_injective (G := G) (S := S))
    (affineSpan ℝ (perfectMatchingVectors G)).direction).finrank_eq
  rw [← show ((affineSpan ℝ (perfectMatchingVectors G)).map
    (restrictPair G S).toAffineMap).direction =
      (affineSpan ℝ (perfectMatchingVectors G)).direction.map (restrictPair G S) from
        map_direction _ _,
    map_perfectMatchingSpan ht hcut hA hB] at hinj
  rw [Nat.card_eq_fintype_card, hinj]
  exact hd

-- A degenerate shore has no crossing coordinates.
private example : matchingCutEdges G (∅ : Set V) = ∅ ∧ matchingCutEdges G Set.univ = ∅ := by
  constructor <;> ext e <;> simp [mem_matchingCutEdges_iff]

-- A singleton shore with exactly one crossing edge.
private example :
    let G := (⊤ : SimpleGraph Bool)
    let S : Set Bool := {false}
    Nat.card (matchingCutEdges G S) = 1 ∧
      finrank ℝ (affineSpan ℝ (perfectMatchingVectors G)).direction = 0 ∧
      finrank ℝ (affineSpan ℝ (contractedPerfectMatchingVectors G S)).direction = 0 ∧
      finrank ℝ (affineSpan ℝ (contractedPerfectMatchingVectors G Sᶜ)).direction = 0 := by
  classical
  intro G S
  have hm : (⊤ : G.Subgraph).IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    simp only [Subgraph.top_adj]
    change ∀ x : Bool, ∃ y, x ≠ y ∧ ∀ z, x ≠ z → z = y
    decide
  have he : matchingCutEdges G S = {s(false, true)} := by
    ext e
    rw [mem_matchingCutEdges_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, v, hv, _, rfl⟩
      have hu' : u = false := hu
      have hv' : v = true := by cases v <;> first | rfl | exact (hv rfl).elim
      rw [hu', hv']
    · rintro rfl
      exact ⟨false, rfl, true, Bool.noConfusion, by decide, rfl⟩
  have hc : Nat.card (matchingCutEdges G S) = 1 := by
    rw [he, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hd := finrank_perfectMatching_of_isTightCut (S := S) (singleton_isTightCut G false)
    (fun e h => ⟨⊤, hm, Subgraph.edgeSet_top.symm ▸ h⟩)
    (show (matchingCutEdges G S).Nonempty by rw [he]; exact Set.singleton_nonempty _)
  rw [hc] at hd
  have hsub : perfectMatchingVectors G ⊆ {fun _ => (1 : ℝ)} := by
    rintro _ ⟨⟨M, hM⟩, rfl⟩
    obtain ⟨b, hb, _⟩ := Subgraph.isPerfectMatching_iff.mp hM false
    have hb' : b = true := by
      cases b
      · exact ((M.adj_sub hb).ne rfl).elim
      · rfl
    subst b
    have hEdge : ∀ e : G.edgeSet, e.val = s(false, true) := by
      rintro ⟨e, heG⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := ((SimpleGraph.mem_edgeSet (G := G)).mp heG).ne
        cases x <;> cases y <;> first | rfl | exact Sym2.eq_swap | exact (hxy rfl).elim
    rw [Set.mem_singleton_iff]
    funext e
    simp only [hEdge e, M.mem_edgeSet.mpr hb, ite_true]
  have hu := Submodule.finrank_mono (direction_le (affineSpan_mono ℝ hsub))
  rw [affineSpan_singleton, direction_singleton, finrank_bot] at hu
  exact ⟨hc, by omega, by omega, by omega⟩

private def cycleSixShore : Set (Fin 6) := {x | x.val < 3}

private theorem cycleSix_crossing (x y : Fin 6) (hx : x ∈ cycleSixShore)
    (hy : y ∉ cycleSixShore) (hxy : (cycleGraph 6).Adj x y) :
    (x = 0 ∧ y = 5) ∨ (x = 2 ∧ y = 3) :=
  (show ∀ a b : Fin 6, a.val < 3 → ¬ b.val < 3 → (cycleGraph 6).Adj a b →
    (a = 0 ∧ b = 5) ∨ (a = 2 ∧ b = 3) by decide) x y hx hy hxy

private theorem cycleSix_cut :
    matchingCutEdges (cycleGraph 6) cycleSixShore = {s(0, 5), s(2, 3)} := by
  ext e
  rw [mem_matchingCutEdges_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    rcases cycleSix_crossing u v hu hv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by change (0 : Fin 6).val < 3; decide, 5,
        by change ¬ (5 : Fin 6).val < 3; decide, by decide, rfl⟩
    · exact ⟨2, by change (2 : Fin 6).val < 3; decide, 3,
        by change ¬ (3 : Fin 6).val < 3; decide, by decide, rfl⟩

private def cycleSixFirst : Finset (Sym2 (Fin 6)) := {s(0, 1), s(2, 3), s(4, 5)}
private def cycleSixSecond : Finset (Sym2 (Fin 6)) := {s(0, 5), s(1, 2), s(3, 4)}

private theorem cycleSix_matchings (M : (cycleGraph 6).Subgraph) (hM : M.IsPerfectMatching) :
    M.edgeSet = ↑cycleSixFirst ∨ M.edgeSet = ↑cycleSixSecond := by
  have partner := Subgraph.isPerfectMatching_iff.mp hM
  have eq_of_subset (F : Finset (Sym2 (Fin 6))) (hF : (↑F : Set _) ⊆ M.edgeSet)
      (hcover : ∀ a, ∃ b, s(a, b) ∈ F) : M.edgeSet = ↑F := by
    refine Set.Subset.antisymm (fun e he => ?_) hF
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨c, hc⟩ := hcover a
      have hbc := hM.1.eq_of_adj_left (M.mem_edgeSet.mp he) (M.mem_edgeSet.mp (hF hc))
      subst c
      exact hc
  obtain ⟨a, h₁a, _⟩ := partner 1
  obtain ⟨b, h₂b, _⟩ := partner 2
  obtain ⟨c, h₀c, _⟩ := partner 0
  obtain ⟨d, h₄d, _⟩ := partner 4
  have choices : ∀ a : Fin 6, (cycleGraph 6).Adj 1 a → a = 0 ∨ a = 2 := by decide
  have choices₂ : ∀ b : Fin 6, (cycleGraph 6).Adj 2 b → b = 1 ∨ b = 3 := by decide
  have choices₀ : ∀ c : Fin 6, (cycleGraph 6).Adj 0 c → c = 1 ∨ c = 5 := by decide
  have choices₄ : ∀ d : Fin 6, (cycleGraph 6).Adj 4 d → d = 3 ∨ d = 5 := by decide
  rcases choices a (M.adj_sub h₁a) with rfl | rfl
  · have hb : b = 3 := (choices₂ b (M.adj_sub h₂b)).resolve_left fun h =>
      (by decide : (2 : Fin 6) ≠ 0) (hM.1.eq_of_adj_right (h ▸ h₂b) h₁a.symm)
    subst b
    have hd : d = 5 := (choices₄ d (M.adj_sub h₄d)).resolve_left fun h =>
      (by decide : (4 : Fin 6) ≠ 2) (hM.1.eq_of_adj_right (h ▸ h₄d) h₂b)
    subst d
    refine Or.inl (eq_of_subset _ ?_ (by decide))
    intro e he
    change e ∈ ({s(0, 1), s(2, 3), s(4, 5)} : Finset (Sym2 (Fin 6))) at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact M.mem_edgeSet.mpr h₁a.symm
    · exact M.mem_edgeSet.mpr h₂b
    · exact M.mem_edgeSet.mpr h₄d
  · have hc : c = 5 := (choices₀ c (M.adj_sub h₀c)).resolve_left fun h =>
      (by decide : (0 : Fin 6) ≠ 2) (hM.1.eq_of_adj_right (h ▸ h₀c) h₁a.symm)
    subst c
    have hd : d = 3 := (choices₄ d (M.adj_sub h₄d)).resolve_right fun h =>
      (by decide : (4 : Fin 6) ≠ 0) (hM.1.eq_of_adj_right (h ▸ h₄d) h₀c)
    subst d
    refine Or.inr (eq_of_subset _ ?_ (by decide))
    intro e he
    change e ∈ ({s(0, 5), s(1, 2), s(3, 4)} : Finset (Sym2 (Fin 6))) at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact M.mem_edgeSet.mpr h₀c
    · exact M.mem_edgeSet.mpr h₁a
    · exact M.mem_edgeSet.mpr h₄d.symm

private theorem cycleSix_tight : IsTightCut (cycleGraph 6) cycleSixShore := by
  intro M hM
  change ∃! e, ∃ a ∈ cycleSixShore, ∃ b ∉ cycleSixShore, M.Adj a b ∧ e = s(a, b)
  simp only [← Subgraph.mem_edgeSet]
  change ∃! e, ∃ a : Fin 6, a.val < 3 ∧
    ∃ b : Fin 6, ¬ b.val < 3 ∧ s(a, b) ∈ M.edgeSet ∧ e = s(a, b)
  rcases cycleSix_matchings M hM with h | h <;> rw [h] <;> unfold ExistsUnique <;> decide

private theorem cycleSix_coverage :
    ∀ e ∈ (cycleGraph 6).edgeSet, ∃ M : (cycleGraph 6).Subgraph, M.IsPerfectMatching ∧
      e ∈ M.edgeSet := by
  let F₀ := cycleSixFirst
  let F₁ := cycleSixSecond
  obtain ⟨M₀, hM₀, hE₀⟩ := exists_perfectMatching_of_finset (G := cycleGraph 6) F₀
    (by decide) (by decide)
  obtain ⟨M₁, hM₁, hE₁⟩ := exists_perfectMatching_of_finset (G := cycleGraph 6) F₁
    (by decide) (by decide)
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have h : ∀ a b, (cycleGraph 6).Adj a b → s(a, b) ∈ F₀ ∨ s(a, b) ∈ F₁ := by decide
    rcases h a b ((SimpleGraph.mem_edgeSet (G := cycleGraph 6)).mp he) with h₀ | h₁
    · exact ⟨M₀, hM₀, hE₀.symm ▸ h₀⟩
    · exact ⟨M₁, hM₁, hE₁.symm ▸ h₁⟩

-- Each shore induces a three-vertex path. The two crossing edges have different IDs,
-- and each of the three polytopes is one-dimensional.
private example :
    let G := cycleGraph 6
    let S := cycleSixShore
    Nat.card (matchingCutEdges G S) = 2 ∧
      finrank ℝ (affineSpan ℝ (perfectMatchingVectors G)).direction = 1 ∧
      finrank ℝ (affineSpan ℝ (contractedPerfectMatchingVectors G S)).direction = 1 ∧
      finrank ℝ (affineSpan ℝ (contractedPerfectMatchingVectors G Sᶜ)).direction = 1 := by
  classical
  intro G S
  have hc : Nat.card (matchingCutEdges G S) = 2 := by
    rw [cycleSix_cut, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  have hcut : (matchingCutEdges G S).Nonempty := by
    rw [cycleSix_cut]
    exact Set.insert_nonempty _ _
  have hd := finrank_perfectMatching_of_isTightCut cycleSix_tight cycleSix_coverage hcut
  rw [hc] at hd
  change finrank ℝ (affineSpan ℝ (perfectMatchingVectors G)).direction + 2 =
    finrank ℝ (affineSpan ℝ (contractedPerfectMatchingVectors G S)).direction +
      finrank ℝ (affineSpan ℝ (contractedPerfectMatchingVectors G Sᶜ)).direction + 1 at hd
  let : Fintype (matchingCutEdges G S) := Fintype.ofFinite _
  let : Nonempty (matchingCutEdges G S) := hcut.to_subtype
  let : Fintype (contractShore G S).edgeSet := Fintype.ofFinite _
  let : Fintype (contractShore G Sᶜ).edgeSet := Fintype.ofFinite _
  let common := (affineSpan ℝ (Set.range (coordinateUnit (ι := matchingCutEdges G S)))).direction
  have hcommon : finrank ℝ common = 1 := by
    have hi := (Pi.basisFun ℝ (matchingCutEdges G S)).linearIndependent.affineIndependent
    have hr := hi.finrank_vectorSpan_add_one
    rw [basisFun_eq_coordinateUnit, ← direction_affineSpan, ← Nat.card_eq_fintype_card, hc] at hr
    change finrank ℝ common + 1 = 2 at hr
    omega
  obtain ⟨hA, hB⟩ := cut_images cycleSix_tight hcut cycleSix_coverage
  have hl := Submodule.finrank_map_le (f := cutLeft G S)
    (affineSpan ℝ (contractedPerfectMatchingVectors G S)).direction
  have hr := Submodule.finrank_map_le (f := cutRight G S)
    (affineSpan ℝ (contractedPerfectMatchingVectors G Sᶜ)).direction
  rw [show _ = common from map_span_direction hA, hcommon] at hl
  rw [show _ = common from map_span_direction hB, hcommon] at hr
  let p (F : Finset (Sym2 (Fin 6))) (e : G.edgeSet) : ℝ := if e.val ∈ F then 1 else 0
  have hsub : perfectMatchingVectors G ⊆ {p cycleSixFirst, p cycleSixSecond} := by
    rintro _ ⟨⟨M, hM⟩, rfl⟩
    rcases cycleSix_matchings M hM with h | h <;> simp [h, p]
  have hu := Submodule.finrank_mono (direction_le (affineSpan_mono ℝ hsub))
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair] at hu
  have hle := finrank_span_le_ncard (R := ℝ) _ (Set.finite_singleton
    (p cycleSixFirst -ᵥ p cycleSixSecond))
  rw [Set.ncard_singleton] at hle
  rw [← direction_affineSpan ℝ (perfectMatchingVectors G)] at hu
  refine ⟨hc, ?_, ?_, ?_⟩ <;> omega

end Cslib.ForMathlib.SimpleGraph
