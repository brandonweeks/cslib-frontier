/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Pivot vectors for row permutations

[GolubVanLoan2013], §3.4.1, p. 126 and Algorithm 3.4.1, p. 128.
A gather permutation sends each output index to its input index. Encode one
swap per column except the last. Reversing the swaps applies the transpose.
-/

public section

namespace Cslib.LinearAlgebra

open Equiv

variable {α : Type*} {m n : ℕ}

private def targets : {k : ℕ} → Perm (Fin k) → Fin (k - 1) → Fin k
  | 0, _ => Fin.elim0
  | 1, _ => Fin.elim0
  | _ + 2, σ =>
    let (p, τ) := Perm.decomposeFin σ
    Fin.cons p (fun i => (targets τ i).succ)

/-- Encode the row swaps of a gather permutation in increasing step order. -/
def pivotVector (σ : Perm (Fin n)) : Vector (Fin n) (n - 1) :=
  Vector.ofFn (targets σ)

/-- The chosen row lies in the active suffix. -/
theorem pivotVector_active (σ : Perm (Fin n)) (i : Fin (n - 1)) :
    i.val ≤ (pivotVector σ)[i.val].val := by
  simp only [pivotVector, Vector.getElem_ofFn]
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases n with
    | zero => exact i.elim0
    | succ n =>
      change i.val ≤ (targets σ i).val
      obtain ⟨⟨p, τ⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
      rw [targets, Equiv.apply_symm_apply]
      cases i using Fin.cases with
      | zero => exact Nat.zero_le _
      | succ j =>
        dsimp only
        rw [Fin.cons_succ]
        exact Nat.succ_le_succ (ih τ j)

private def runSwaps : {k : ℕ} → (Fin k → Fin m) → (Fin k → Fin m) →
    Vector α m → Vector α m
  | 0, _, _, x => x
  | _ + 1, a, b, x => runSwaps (Fin.tail a) (Fin.tail b) (x.swap (a 0) (b 0))

private def reverseSwaps : {k : ℕ} → (Fin k → Fin m) → (Fin k → Fin m) →
    Vector α m → Vector α m
  | 0, _, _, x => x
  | _ + 1, a, b, x => (reverseSwaps (Fin.tail a) (Fin.tail b) x).swap (a 0) (b 0)

private def stepIndex (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩

/-- Apply the swaps in increasing order, overwriting the vector. -/
def replayPivots (v : Vector (Fin n) (n - 1)) (x : Vector α n) : Vector α n :=
  runSwaps stepIndex v.get x

/-- Apply the swaps in decreasing order. -/
def undoPivots (v : Vector (Fin n) (n - 1)) (x : Vector α n) : Vector α n :=
  reverseSwaps stepIndex v.get x

private theorem swap_get (x : Vector α m) (a b i : Fin m) :
    (x.swap a b).get i = x.get (swap a b i) := by
  change (x.swap a b)[i.val] = x[(swap a b i).val]
  simp only [Vector.getElem_swap, swap_apply_def]
  grind [Fin.ext_iff]

private theorem outside (a b : Fin n → Fin m) (x : Vector α m) (i : Fin m)
    (ha : ∀ j, i ≠ a j) (hb : ∀ j, i ≠ b j) : (runSwaps a b x).get i = x.get i := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [runSwaps, ih (Fin.tail a) (Fin.tail b) _ (fun j => ha j.succ) (fun j => hb j.succ),
      swap_get, swap_apply_of_ne_of_ne (ha 0) (hb 0)]

private theorem gather (σ : Perm (Fin n)) (f : Fin n → Fin m) (hf : Function.Injective f)
    (x : Vector α m) (i : Fin n) :
    (runSwaps (f ∘ stepIndex) (f ∘ targets σ) x).get (f i) = x.get (f (σ i)) := by
  induction n generalizing x with
  | zero => exact i.elim0
  | succ n ih =>
    cases n with
    | zero =>
      rw [show σ i = i by omega]
      rfl
    | succ n =>
      obtain ⟨⟨p, τ⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
      rw [targets, Equiv.apply_symm_apply, runSwaps]
      let g := f ∘ Fin.succ
      let y := x.swap (f 0) (f p)
      change (runSwaps (g ∘ stepIndex) (g ∘ targets τ) y).get (f i) = _
      cases i using Fin.cases with
      | zero =>
        have hn (j : Fin (n + 1)) : f 0 ≠ g j :=
          fun h => (Fin.succ_ne_zero j) (hf h.symm)
        rw [outside (g ∘ stepIndex) (g ∘ targets τ) y (f 0) (fun j => hn _) (fun j => hn _),
          Perm.decomposeFin_symm_apply_zero]
        exact (swap_get x _ _ _).trans (by rw [swap_apply_left])
      | succ j =>
        rw [Perm.decomposeFin_symm_apply_succ, hf.map_swap]
        exact (ih τ g (hf.comp (Fin.succ_injective _)) y j).trans (swap_get x _ _ _)

/-- Forward replay gathers the original entries in the requested order. -/
theorem replayPivots_pivotVector (σ : Perm (Fin n)) (x : Vector α n) :
    replayPivots (pivotVector σ) x = Vector.ofFn fun i => x.get (σ i) := by
  have h : (pivotVector σ).get = targets σ := by
    funext i
    change (pivotVector σ)[i.val] = _
    simp [pivotVector]
  rw [replayPivots, h]
  ext i hi
  rw [Vector.getElem_ofFn]
  exact gather σ id Function.injective_id x ⟨i, hi⟩

private theorem cancel (a b : Fin n → Fin m) (x : Vector α m) :
    runSwaps a b (reverseSwaps a b x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runSwaps, reverseSwaps, Vector.swap_swap, ih]

/-- Backward replay gathers by the inverse permutation. -/
theorem undoPivots_pivotVector (σ : Perm (Fin n)) (x : Vector α n) :
    undoPivots (pivotVector σ) x = Vector.ofFn fun i => x.get (σ.symm i) := by
  have h : replayPivots (pivotVector σ) (undoPivots (pivotVector σ) x) = x :=
    cancel _ _ _
  rw [replayPivots_pivotVector] at h
  ext i hi
  have he := congrArg (fun v => v.get (σ.symm ⟨i, hi⟩)) h
  change (Vector.ofFn _)[(σ.symm ⟨i, hi⟩).val] = _ at he
  rw [Vector.getElem_ofFn, Equiv.apply_symm_apply] at he
  rw [Vector.getElem_ofFn]
  exact he

private example :
    let v := pivotVector (swap (0 : Fin 3) 1 * swap 1 2)
    v = #v[1, 2] ∧ replayPivots v #v[10, 20, 30] = #v[20, 30, 10] ∧
      undoPivots v #v[10, 20, 30] = #v[30, 10, 20] := by
  decide +kernel

private example : replayPivots (pivotVector (1 : Perm (Fin 0))) (#v[] : Vector ℕ 0) = #v[] := by
  decide

private example : undoPivots (pivotVector (1 : Perm (Fin 1))) #v[7] = #v[7] := by
  decide

end Cslib.LinearAlgebra
