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
of the edge IDs. The endpoint maps can send distinct IDs to the same pair.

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
The scaled degrees are the row and column sums of the endpoint-pair count matrix.
A negative lower bound is vacuous for a count. -/
theorem exists_indexed_transportation_layers {ι L R : Type*} [Finite L] [Finite R]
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
  let := Fintype.ofFinite L
  let := Fintype.ofFinite R
  let x : Matrix L R ℤ := fun i j => (E.filter fun e => left e = i ∧ right e = j).card
  have row (i : L) : ∑ j, x i j = (n : ℤ) * a i := by
    simp only [x, ← Nat.cast_sum, sum_card_pair_fibers, hleft, Nat.cast_mul]
  have col (j : R) : ∑ i, x i j = (n : ℤ) * b j := by
    simp only [x, @and_comm (left _ = _) (right _ = _), ← Nat.cast_sum,
      sum_card_pair_fibers, hright, Nat.cast_mul]
  obtain ⟨y, hy, hlayer⟩ := Cslib.Matrix.exists_integral_transportation_layers n
    (fun i j => max 0 (lower i j)) upper x (fun i => a i) (fun j => b j)
    (fun i j => ⟨by rw [mul_max_of_nonneg _ _ (Int.natCast_nonneg n), mul_zero]
                    exact max_le (Int.natCast_nonneg _) (hpairs i j).1,
      (hpairs i j).2⟩) row col
  let pair (e : E) := (left e, right e)
  have hcast (k : Fin n) (i : L) (j : R) : ((y k i j).toNat : ℤ) = y k i j :=
    Int.toNat_of_nonneg (le_trans (le_max_left _ _) ((hlayer k).1 i j).1)
  obtain ⟨assign, hassign⟩ := exists_assignment_of_fiber_quotas pair
    (fun p k => (y k p.1 p.2).toNat) (fun (i, j) => by
      have hsum : ∑ k, y k i j = x i j := by
        simpa only [Matrix.sum_apply] using congrFun (congrFun hy i) j
      have hcard : Fintype.card {e // pair e = (i, j)} =
          (E.filter fun e => left e = i ∧ right e = j).card := by
        rw [Fintype.card_of_subtype (E.attach.filter fun (e : E) => left e = i ∧ right e = j)
          (by simp [pair]), filter_attach (fun e => left e = i ∧ right e = j),
          card_map, card_attach]
      rw [hcard]
      apply Int.ofNat_inj.mp
      simpa only [Nat.cast_sum, hcast] using hsum)
  let layer (k : Fin n) := E.attach.filter fun e => assign e = k
  have hcount (k : Fin n) (i : L) (j : R) :
      (((layer k).filter fun (e : E) => left e = i ∧ right e = j).card : ℤ) = y k i j := by
    simpa only [pair, Prod.mk.injEq, univ_eq_attach, layer, hcast] using
      congrArg (fun m : ℕ => (m : ℤ)) (hassign (i, j) k)
  refine ⟨assign, fun k => ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩⟩
  · change lower i j ≤ (((layer k).filter _).card : ℤ) ∧
      (((layer k).filter _).card : ℤ) ≤ upper i j
    rw [hcount]
    exact ⟨(le_max_right _ _).trans ((hlayer k).1 i j).1, ((hlayer k).1 i j).2⟩
  · apply Int.ofNat_inj.mp
    rw [← sum_card_pair_fibers (layer k) (fun e => left e) (fun e => right e),
      Nat.cast_sum]
    simpa only [hcount] using (hlayer k).2.1 i
  · apply Int.ofNat_inj.mp
    rw [← sum_card_pair_fibers (layer k) (fun e => right e) (fun e => left e),
      Nat.cast_sum]
    simpa only [@and_comm (right _ = _) (left _ = _), hcount] using (hlayer k).2.2 j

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

end Cslib.Combinatorics
