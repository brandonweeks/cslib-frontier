/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegralTransportation
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Matrix.Basic

/-!
# Bounded transportation layers of indexed bipartite edges

The integral transportation layers of the endpoint-pair count matrix give a partition
of the edge IDs. The matrix is indexed by the finite endpoint images of the edge set.
The endpoint maps can send distinct IDs to the same pair.

## Main results

* `Cslib.Combinatorics.exists_indexed_transportation_layers` assigns each edge ID to
  a layer with prescribed pair bounds and vertex degrees.

## References

* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003], Vol. A,
  §20.1a (p. 322), discusses edge coloring of regular bipartite graphs and provides background
  for this formulation.
-/

public section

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

private theorem sum_card_pair_fibers {α L R : Type*}
    [DecidableEq L] [DecidableEq R] [Fintype R]
    (s : Finset α) (left : α → L) (right : α → R) (i : L) :
    ∑ j, (s.filter fun e => left e = i ∧ right e = j).card =
      (s.filter fun e => left e = i).card := by
  simpa only [filter_filter, mem_univ, true_and, and_comm] using
    sum_card_fiberwise_eq_card_filter (s.filter fun e => left e = i) univ right

/-- Assign each member of a finite set of bipartite edge IDs to one of `n` layers.
The input pair counts and endpoint degrees must satisfy the scaled bounds and margins.
Each layer meets the original bounds and margins, counting parallel IDs individually.
On the endpoint images, the scaled degrees are the row and column sums of the count matrix.
A negative lower bound is vacuous for a count. -/
theorem exists_indexed_transportation_layers {ι L R : Type*}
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
  have row (i : L₀) : ∑ j, x i j = (n : ℤ) * a i := by
    simp only [x, ← Nat.cast_sum, ← Nat.cast_mul, Int.ofNat_inj]
    rw [← hleft, ← card_attach_filter (fun e => left e = i)]
    simpa only [l, r, Subtype.ext_iff] using sum_card_pair_fibers E.attach l r i
  have col (j : R₀) : ∑ i, x i j = (n : ℤ) * b j := by
    simp only [x, ← Nat.cast_sum, ← Nat.cast_mul, Int.ofNat_inj]
    rw [← hright, ← card_attach_filter (fun e => right e = j)]
    simpa only [l, r, Subtype.ext_iff, @and_comm (right _ = _) (left _ = _)]
      using sum_card_pair_fibers E.attach r l j
  obtain ⟨y, hy, hlayer⟩ := Cslib.Matrix.exists_integral_transportation_layers (L := L₀) (R := R₀) n
    (fun i j => max 0 (lower i j)) (fun i j => upper i j) x (fun i => a i) (fun j => b j)
    (fun i j => by
      simp only [x, card_attach_filter (fun e => left e = i ∧ right e = j),
        mul_max_of_nonneg _ _ (Int.natCast_nonneg n), mul_zero]
      exact ⟨max_le (Int.natCast_nonneg _) (hpairs i j).1, (hpairs i j).2⟩) row col
  let pair (e : E) := (l e, r e)
  have hcast (k : Fin n) (i : L₀) (j : R₀) : ((y k i j).toNat : ℤ) = y k i j :=
    Int.toNat_of_nonneg (le_trans (le_max_left _ _) ((hlayer k).1 i j).1)
  obtain ⟨assign, hassign⟩ := exists_assignment_of_fiber_quotas pair
    (fun p k => (y k p.1 p.2).toNat) (fun (i, j) => by
      have hsum : ∑ k, y k i j = x i j := by
        simpa only [Matrix.sum_apply] using congrFun (congrFun hy i) j
      have hcard : Fintype.card {e // pair e = (i, j)} =
          (E.attach.filter fun (e : E) => left e = i ∧ right e = j).card := by
        rw [Fintype.card_of_subtype (E.attach.filter fun (e : E) => left e = i ∧ right e = j)
          (by simp [pair, l, r, Subtype.ext_iff])]
      rw [hcard]
      apply Int.ofNat_inj.mp
      simpa only [Nat.cast_sum, hcast] using hsum)
  let layer (k : Fin n) := E.attach.filter fun e => assign e = k
  have hcount (k : Fin n) (i : L₀) (j : R₀) :
      (((layer k).filter fun (e : E) => left e = i ∧ right e = j).card : ℤ) = y k i j := by
    simpa only [pair, l, r, Prod.mk.injEq, Subtype.ext_iff, univ_eq_attach, layer, hcast] using
      congrArg (fun m : ℕ => (m : ℤ)) (hassign (i, j) k)
  -- Outside the images, the input fiber and every layer fiber are empty.
  have emptyFiber (p : ι → Prop) [DecidablePred p] (hp : ∀ e ∈ E, ¬p e) :
      (E.filter p).card = 0 ∧ ∀ k, ((layer k).filter fun (e : E) => p e).card = 0 :=
    ⟨card_eq_zero.mpr (filter_eq_empty_iff.mpr hp),
      fun _ => card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e _ => hp e e.property)⟩
  refine ⟨assign, fun k => ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩⟩
  · by_cases h : i ∈ L₀ ∧ j ∈ R₀
    · rw [hcount k ⟨i, h.1⟩ ⟨j, h.2⟩]
      have hb := (hlayer k).1 ⟨i, h.1⟩ ⟨j, h.2⟩
      exact ⟨(le_max_right _ _).trans hb.1, hb.2⟩
    · obtain ⟨hE, hk⟩ := emptyFiber (fun e => left e = i ∧ right e = j) fun e he hpair =>
        h ⟨hpair.1 ▸ mem_image_of_mem left he, hpair.2 ▸ mem_image_of_mem right he⟩
      have hn : (0 : ℤ) < n := by exact_mod_cast k.isLt.pos
      have hp := hpairs i j
      rw [hE, Nat.cast_zero] at hp
      rw [hk k, Nat.cast_zero]
      exact ⟨nonpos_of_mul_nonpos_right hp.1 hn, nonneg_of_mul_nonneg_right hp.2 hn⟩
  · by_cases hi : i ∈ L₀
    · apply Int.ofNat_inj.mp
      have hrow := sum_card_pair_fibers (layer k) l r ⟨i, hi⟩
      simp only [l, r, Subtype.ext_iff] at hrow
      rw [← hrow, Nat.cast_sum]
      exact (sum_congr rfl fun j _ => hcount k ⟨i, hi⟩ j).trans ((hlayer k).2.1 ⟨i, hi⟩)
    · obtain ⟨hE, hk⟩ := emptyFiber (fun e => left e = i) fun e he hei =>
        hi (hei ▸ mem_image_of_mem left he)
      rw [hk k]
      exact (mul_eq_zero.mp ((hleft i).symm.trans hE)).resolve_left k.isLt.pos.ne' |>.symm
  · by_cases hj : j ∈ R₀
    · apply Int.ofNat_inj.mp
      have hcol := sum_card_pair_fibers (layer k) r l ⟨j, hj⟩
      simp only [l, r, Subtype.ext_iff, @and_comm (right _ = _) (left _ = _)] at hcol
      rw [← hcol, Nat.cast_sum]
      exact (sum_congr rfl fun i _ => hcount k i ⟨j, hj⟩).trans ((hlayer k).2.2 ⟨j, hj⟩)
    · obtain ⟨hE, hk⟩ := emptyFiber (fun e => right e = j) fun e he hej =>
        hj (hej ▸ mem_image_of_mem right he)
      rw [hk k]
      exact (mul_eq_zero.mp ((hright j).symm.trans hE)).resolve_left k.isLt.pos.ne' |>.symm

-- Two distinct IDs with the same endpoints must go to different layers.
private example :
    ∃ assign : ↥(univ : Finset Bool) → Fin 2,
      assign ⟨false, mem_univ _⟩ ≠ assign ⟨true, mem_univ _⟩ := by
  obtain ⟨assign, h⟩ := exists_indexed_transportation_layers (univ : Finset Bool)
    (fun _ => ()) (fun _ => ()) 2 (fun _ _ => 1) (fun _ _ => 1)
    (fun _ => 1) (fun _ => 1) (by decide) (by decide) (by decide)
  let e₀ : (univ : Finset Bool) := ⟨false, mem_univ _⟩
  let e₁ : (univ : Finset Bool) := ⟨true, mem_univ _⟩
  refine ⟨assign, fun heq => ?_⟩
  have hone : (((univ : Finset Bool).attach).filter fun e => assign e = assign e₀).card = 1 := by
    simpa only [filter_true] using (h (assign e₀)).2.1 ()
  have hsame := card_le_one_iff.mp hone.le
    (mem_filter.mpr ⟨mem_attach _ e₀, rfl⟩) (mem_filter.mpr ⟨mem_attach _ e₁, heq.symm⟩)
  exact Bool.noConfusion (congrArg Subtype.val hsame)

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
