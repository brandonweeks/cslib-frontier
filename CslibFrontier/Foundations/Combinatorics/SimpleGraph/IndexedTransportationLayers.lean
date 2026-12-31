/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init

import CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegralTransportation
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Matrix.Basic

/-!
# A rectangular application of bounded transportation layers

The integral transportation layers of the endpoint-pair count matrix give a partition
of the edge IDs. The matrix is indexed by the finite endpoint images of the edge set.
The endpoint maps can send distinct IDs to the same pair.

The checked example splits a two-by-four array of parallel edge IDs into two layers
with prescribed degrees, a pair minimum, a pair capacity, and a forbidden entry.

## References

* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003], Vol. A,
  §20.1a (p. 322), discusses edge coloring of regular bipartite graphs and provides background
  for this formulation.
-/

-- This module checks an application of the matrix theorem and exports no declarations.
set_option linter.privateModule false

namespace Cslib.Combinatorics

open Finset
open scoped BigOperators

private theorem exists_assignment_of_fiber_quotas {α P K : Type*}
    [Fintype α] [Fintype K] [DecidableEq P] [DecidableEq K]
    (pair : α → P) (quota : P → K → ℕ)
    (hquota : ∀ p, ∑ k, quota p k = Fintype.card {e // pair e = p}) :
    ∃ assign : α → K, ∀ p k,
      ((univ.filter fun e => assign e = k).filter fun e => pair e = p).card = quota p k := by
  let place (p : P) : {e // pair e = p} ≃ Σ k, Fin (quota p k) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin, hquota])
  let assign (e : α) := (place (pair e) ⟨e, rfl⟩).1
  refine ⟨assign, fun p k => ?_⟩
  have fiber (e : {e // pair e = p}) : assign e = (place p e).1 := by
    obtain ⟨e, rfl⟩ := e
    rfl
  let equiv : {e : {e // pair e = p} // assign e = k} ≃ Fin (quota p k) :=
    (Equiv.subtypeEquiv (place p) fun e => by rw [fiber]).trans (Equiv.sigmaSubtype k)
  calc
    _ = Fintype.card {e // pair e = p ∧ assign e = k} :=
      (Fintype.card_of_subtype _ (by simp [and_comm])).symm
    _ = Fintype.card {e : {e // pair e = p} // assign e = k} :=
      (Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _)).symm
    _ = quota p k := (Fintype.card_congr equiv).trans (Fintype.card_fin _)

private theorem degrees_iff {ι L R : Type*} [DecidableEq L] [DecidableEq R]
    {E : Finset ι} (s : Finset E) (left : ι → L) (right : ι → R) (d : L → ℕ)
    (x : Matrix ↥(E.image left) ↥(E.image right) ℤ)
    (hx : ∀ (i : E.image left) (j : E.image right),
      ((s.filter fun (e : E) => left e = i ∧ right e = j).card : ℤ) = x i j) :
    (∀ i, (s.filter fun (e : E) => left e = i).card = d i) ↔
      (∀ i, ∑ j, x i j = (d i : ℤ)) ∧ ∀ i ∉ E.image left, d i = 0 := by
  have active (i : E.image left) :
      ∑ j, x i j = ((s.filter fun (e : E) => left e = i).card : ℤ) := by
    simp only [← hx, ← Nat.cast_sum, Int.ofNat_inj]
    rw [sum_coe_sort (E.image right)
      (fun j => (s.filter fun (e : E) => left e = i ∧ right e = j).card)]
    have hm (e : E) : right e ∈ E.image right := mem_image_of_mem right e.property
    simpa only [filter_filter, hm, true_and, and_comm] using
      sum_card_fiberwise_eq_card_filter (s.filter fun (e : E) => left e = i)
        (E.image right) (fun e => right e)
  have inactive (i : L) (hi : i ∉ E.image left) :
      (s.filter fun (e : E) => left e = i).card = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e _ he =>
      hi (he ▸ mem_image_of_mem left e.property))
  refine ⟨fun h => ⟨fun i => by rw [active, h], fun i hi => (h i).symm.trans (inactive i hi)⟩,
    fun ⟨ha, hi⟩ i => ?_⟩
  by_cases h : i ∈ E.image left
  · exact Int.ofNat_inj.mp ((active ⟨i, h⟩).symm.trans (ha ⟨i, h⟩))
  · exact (inactive i h).trans (hi i h).symm

/-- Assign each member of a finite set of bipartite edge IDs to one of `n` layers.
The input pair counts and endpoint degrees must satisfy the scaled bounds and margins.
Each layer meets the original bounds and margins, counting parallel IDs individually.
On the endpoint images, the scaled degrees are the row and column sums of the count matrix.
A negative lower bound is vacuous for a count. -/
private theorem exists_indexed_transportation_layers {ι L R : Type*}
    [DecidableEq L] [DecidableEq R]
    (E : Finset ι) (left : ι → L) (right : ι → R) (n : ℕ)
    (lower upper : Matrix L R ℤ) (a : L → ℕ) (b : R → ℕ)
    (hpairs : ∀ i j,
      (n : ℤ) * lower i j ≤ ((E.filter fun e => left e = i ∧ right e = j).card : ℤ) ∧
        ((E.filter fun e => left e = i ∧ right e = j).card : ℤ) ≤ (n : ℤ) * upper i j)
    (hleft : ∀ i, (E.filter fun e => left e = i).card = n * a i)
    (hright : ∀ j, (E.filter fun e => right e = j).card = n * b j) :
    ∃ assign : E → Fin n, ∀ k,
      let layer := E.attach.filter fun e => assign e = k
      (∀ i j,
        lower i j ≤ ((layer.filter fun (e : E) => left e = i ∧ right e = j).card : ℤ) ∧
          ((layer.filter fun (e : E) => left e = i ∧ right e = j).card : ℤ) ≤ upper i j) ∧
      (∀ i, (layer.filter fun (e : E) => left e = i).card = a i) ∧
      (∀ j, (layer.filter fun (e : E) => right e = j).card = b j) := by
  let L₀ := E.image left
  let R₀ := E.image right
  let l (e : E) : L₀ := ⟨left e, mem_image_of_mem left e.property⟩
  let r (e : E) : R₀ := ⟨right e, mem_image_of_mem right e.property⟩
  let x : Matrix L₀ R₀ ℤ := fun i j =>
    (E.attach.filter fun (e : E) => left e = i ∧ right e = j).card
  have card_attach_filter (p : ι → Prop) [DecidablePred p] :
      (E.attach.filter fun (e : E) => p e).card = (E.filter p).card := by
    rw [filter_attach, card_map, card_attach]
  have row := (degrees_iff E.attach left right (fun i => n * a i) x (fun _ _ => rfl)).mp
    (fun i => (card_attach_filter (fun e => left e = i)).trans (hleft i))
  have col := (degrees_iff E.attach right left (fun j => n * b j) (fun j i => x i j)
    (fun _ _ => by simp only [x, @and_comm (right _ = _) (left _ = _)])).mp
    (fun j => (card_attach_filter (fun e => right e = j)).trans (hright j))
  obtain ⟨y, hy, hlayer⟩ := Cslib.Matrix.exists_integral_transportation_layers (L := L₀) (R := R₀) n
    (fun i j => max 0 (lower i j)) (fun i j => upper i j) x (fun i => a i) (fun j => b j)
    (fun i j => by
      simp only [x, card_attach_filter (fun e => left e = i ∧ right e = j),
        mul_max_of_nonneg _ _ (Int.natCast_nonneg n), mul_zero]
      exact ⟨max_le (Int.natCast_nonneg _) (hpairs i j).1, (hpairs i j).2⟩)
    (fun i => by simpa only [Nat.cast_mul] using row.1 i)
    (fun j => by simpa only [Nat.cast_mul] using col.1 j)
  let pair (e : E) := (l e, r e)
  have hcast (k : Fin n) (i : L₀) (j : R₀) : ((y k i j).toNat : ℤ) = y k i j :=
    Int.toNat_of_nonneg (le_trans (le_max_left _ _) ((hlayer k).1 i j).1)
  obtain ⟨assign, hassign⟩ := exists_assignment_of_fiber_quotas pair
    (fun p k => (y k p.1 p.2).toNat) (fun (i, j) => by
      have hsum : ∑ k, y k i j = x i j := by
        simpa only [Matrix.sum_apply] using congrFun (congrFun hy i) j
      rw [Fintype.card_of_subtype (E.attach.filter fun (e : E) => left e = i ∧ right e = j)
        (by simp [pair, l, r, Subtype.ext_iff])]
      apply Int.ofNat_inj.mp
      simpa only [Nat.cast_sum, hcast] using hsum)
  let layer (k : Fin n) := E.attach.filter fun e => assign e = k
  have hcount (k : Fin n) (i : L₀) (j : R₀) :
      (((layer k).filter fun (e : E) => left e = i ∧ right e = j).card : ℤ) = y k i j := by
    simpa only [pair, l, r, Prod.mk.injEq, Subtype.ext_iff, univ_eq_attach, layer, hcast] using
      congrArg (fun m : ℕ => (m : ℤ)) (hassign (i, j) k)
  refine ⟨assign, fun k => ⟨fun i j => ?_, ?_, ?_⟩⟩
  · by_cases h : i ∈ L₀ ∧ j ∈ R₀
    · rw [hcount k ⟨i, h.1⟩ ⟨j, h.2⟩]
      have hb := (hlayer k).1 ⟨i, h.1⟩ ⟨j, h.2⟩
      exact ⟨(le_max_right _ _).trans hb.1, hb.2⟩
    · have absent (e : E) (hpair : left e = i ∧ right e = j) : False :=
        h ⟨hpair.1 ▸ mem_image_of_mem left e.property, hpair.2 ▸ mem_image_of_mem right e.property⟩
      have hE := card_attach_filter (fun e => left e = i ∧ right e = j)
      have hn : (0 : ℤ) < n := by exact_mod_cast k.isLt.pos
      have hp := hpairs i j
      rw [← hE, filter_eq_empty_iff.mpr (fun e _ => absent e), card_empty, Nat.cast_zero] at hp
      rw [filter_eq_empty_iff.mpr (fun e _ => absent e), card_empty, Nat.cast_zero]
      exact ⟨nonpos_of_mul_nonpos_right hp.1 hn, nonneg_of_mul_nonneg_right hp.2 hn⟩
  · exact (degrees_iff (layer k) left right a (y k) (hcount k)).mpr
      ⟨(hlayer k).2.1, fun i hi => (mul_eq_zero.mp (row.2 i hi)).resolve_left k.isLt.pos.ne'⟩
  · exact (degrees_iff (layer k) right left b (fun j i => y k i j)
      (fun j i => by simpa only [@and_comm (right _ = _) (left _ = _)] using hcount k i j)).mpr
      ⟨(hlayer k).2.2, fun j hj => (mul_eq_zero.mp (col.2 j hj)).resolve_left k.isLt.pos.ne'⟩

/-- Two IDs per allowed pair, with `(1, 3)` forbidden. The minimum at `(0, 0)` and the
capacity at `(0, 1)` constrain how the IDs are split, in addition to the margins. -/
private theorem rectangular_transportation_layers :
    let E := (univ : Finset (Fin 2 × Fin 4 × Bool)).filter fun e => ¬(e.1 = 1 ∧ e.2.1 = 3)
    let leftDegree (i : Fin 2) : ℕ := if i = 0 then 4 else 3
    let rightDegree (j : Fin 4) : ℕ := if j = 3 then 1 else 2
    ∃ assign : E → Fin 2,
      assign ⟨(0, 1, false), by decide⟩ ≠ assign ⟨(0, 1, true), by decide⟩ ∧
      ∀ k,
        let layer := E.attach.filter fun e => assign e = k
        let pairCount (i : Fin 2) (j : Fin 4) :=
          (layer.filter fun e => e.val.1 = i ∧ e.val.2.1 = j).card
        1 ≤ pairCount 0 0 ∧ pairCount 0 1 ≤ 1 ∧ pairCount 1 3 = 0 ∧
          (∀ i, (layer.filter fun e => e.val.1 = i).card = leftDegree i) ∧
          (∀ j, (layer.filter fun e => e.val.2.1 = j).card = rightDegree j) := by
  intro E leftDegree rightDegree
  let lower (i : Fin 2) (j : Fin 4) : ℤ := if i = 0 ∧ j = 0 then 1 else -1
  let upper (i : Fin 2) (j : Fin 4) : ℤ :=
    if i = 1 ∧ j = 3 then 0 else if i = 0 ∧ j = 1 then 1 else 2
  obtain ⟨assign, h⟩ := exists_indexed_transportation_layers E Prod.fst (fun e => e.2.1) 2
    lower upper leftDegree rightDegree (by decide) (by decide) (by decide)
  have hcapacity (k : Fin 2) :
      ((E.attach.filter fun e => assign e = k).filter
        fun e => e.val.1 = 0 ∧ e.val.2.1 = 1).card ≤ 1 := by
    have hu := (h k).1 0 1 |>.2
    change _ ≤ (1 : ℤ) at hu
    exact_mod_cast hu
  refine ⟨assign, ?_, fun k => ⟨?_, hcapacity k, ?_, (h k).2⟩⟩
  · let e₀ : E := ⟨(0, 1, false), by decide⟩
    let e₁ : E := ⟨(0, 1, true), by decide⟩
    intro heq
    have hsame := card_le_one_iff.mp (hcapacity (assign e₀))
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ e₀, rfl⟩, rfl, rfl⟩)
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ e₁, heq.symm⟩, rfl, rfl⟩)
    exact Bool.noConfusion (congrArg (fun e : E => e.val.2.2) hsame)
  · have hl := (h k).1 0 0 |>.1
    change (1 : ℤ) ≤ _ at hl
    exact_mod_cast hl
  · apply Nat.le_zero.mp
    have hu := (h k).1 1 3 |>.2
    change _ ≤ (0 : ℤ) at hu
    exact_mod_cast hu

-- Both parallel IDs can occupy one layer of degree two, with isolated endpoints on both sides.
private example :
    ∃ assign : ↥(univ : Finset Bool) → Fin 1,
      ((univ : Finset Bool).attach.filter fun e => assign e = 0).card = 2 := by
  let degree (i : Fin 2) : ℕ := if i = 0 then 2 else 0
  obtain ⟨assign, h⟩ := exists_indexed_transportation_layers (univ : Finset Bool)
    (fun _ => (0 : Fin 2)) (fun _ => (0 : Fin 2)) 1 (fun _ _ => 0) (fun _ _ => 2)
    degree degree (by decide) (by decide) (by decide)
  exact ⟨assign, by simpa only [filter_true, degree, ↓reduceIte] using (h 0).2.1 0⟩

-- Zero layers admit the empty edge set, even with positive requested degrees and reversed bounds.
private example : Nonempty (↥(∅ : Finset Bool) → Fin 0) := by
  obtain ⟨assign, _⟩ := exists_indexed_transportation_layers (∅ : Finset Bool)
    (fun _ => ()) (fun _ => ()) 0 (fun _ _ => 1) (fun _ _ => -1)
    (fun _ => 2) (fun _ => 3) (by decide) (by decide) (by decide)
  exact ⟨assign⟩

-- Zero layers force every endpoint fiber to be empty, hence leave no edge ID.
private example {ι L : Type*} [DecidableEq L] (E : Finset ι) (left : ι → L) (a : L → ℕ)
    (hleft : ∀ i, (E.filter fun e => left e = i).card = 0 * a i) : E = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have hpos : 0 < (E.filter fun f => left f = left e).card :=
    card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
  simp only [hleft, zero_mul, lt_irrefl] at hpos

-- An isolated endpoint cannot have positive degree in two layers.
private example :
    ¬ (∀ i : Fin 2, ((univ : Finset Bool).filter fun _ => (0 : Fin 2) = i).card = 2 * 1) :=
  fun h => (by decide : ¬ (0 : ℕ) = 2) (by simpa using h 1)

-- Two parallel IDs split into layers on infinite endpoint types, with zero degree off the images.
private example :
    let E := (univ : Finset Bool)
    ∃ assign : E → Fin 2, ∀ k,
      let layer := E.attach.filter fun e => assign e = k
      layer.card = 1 ∧
        (layer.filter fun _ => (0 : ℕ) = 1).card = 0 := by
  let degree (i : ℕ) : ℕ := if 0 = i then 1 else 0
  obtain ⟨assign, h⟩ := exists_indexed_transportation_layers (univ : Finset Bool)
    (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) 2 (fun _ _ => 0) (fun _ _ => 1) degree degree
    (fun i j => by
      simp only [mul_zero, mul_one]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have hc := card_le_card (filter_subset (fun _ => (0 : ℕ) = i ∧ 0 = j) (univ : Finset Bool))
      exact_mod_cast hc)
    (fun i => by by_cases hi : 0 = i <;> simp [degree, hi])
    (fun j => by by_cases hj : 0 = j <;> simp [degree, hj])
  exact ⟨assign, fun k => ⟨by simpa [degree] using (h k).2.1 0,
    (h k).2.2 1⟩⟩

end Cslib.Combinatorics
