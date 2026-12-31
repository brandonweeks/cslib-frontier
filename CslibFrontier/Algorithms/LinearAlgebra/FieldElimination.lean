/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

/-!
# Solving rectangular systems by substitution over a field

Eliminate the first variable using a row where its coefficient is nonzero. When that
column is zero the supplied free value is used. The recursive system retains the zeroed
row. A final check detects inconsistency. This gives the solution set in Exercise 2.7
of [GuruswamiRudraSudan2025] without a machine-time bound.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}

private def tailRows (A : Matrix (Fin m) (Fin (n + 1)) F) : Matrix (Fin m) (Fin n) F :=
  A.submatrix id Fin.succ

private def pivotRow (A : Matrix (Fin m) (Fin (n + 1)) F) :=
  (List.finRange m).find? fun i => decide (A i 0 ≠ 0)

/-- Back-substitute pivot variables, assigning the supplied values to free variables.
On inconsistent systems the result is an unchecked candidate. -/
def eliminationCandidate : {n : ℕ} → Matrix (Fin m) (Fin n) F → (Fin m → F) →
    (Fin n → F) → (Fin n → F)
  | 0, _, _, _ => Fin.elim0
  | _ + 1, A, b, free =>
    let B := tailRows A
    match pivotRow A with
    | none => Fin.cons (free 0) (eliminationCandidate B b (Fin.tail free))
    | some p =>
      let c := (A p 0)⁻¹ • B p
      let d := (A p 0)⁻¹ * b p
      let x := eliminationCandidate (Matrix.of fun i => B i - A i 0 • c)
        (fun i => b i - A i 0 * d) (Fin.tail free)
      Fin.cons (d - c ⬝ᵥ x) x

omit [DecidableEq F] in
private theorem row_cons (A : Matrix (Fin m) (Fin (n + 1)) F) (x : Fin n → F) (a : F)
    (i : Fin m) : (A *ᵥ Fin.cons a x) i = A i 0 * a + tailRows A i ⬝ᵥ x := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, tailRows]

omit [DecidableEq F] in
private theorem reduced_iff (A : Matrix (Fin m) (Fin (n + 1)) F) (b : Fin m → F)
    (c x : Fin n → F) (d : F) :
    (Matrix.of fun i => tailRows A i - A i 0 • c) *ᵥ x = (fun i => b i - A i 0 * d) ↔
      A *ᵥ Fin.cons (d - c ⬝ᵥ x) x = b := by
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro i
  change (tailRows A i - A i 0 • c) ⬝ᵥ x = _ ↔ _
  rw [row_cons, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  constructor <;> intro h <;> linear_combination h

/-- Every consistent system yields a solution for every free assignment. Supplying
a solution itself as the free assignment recovers it exactly. -/
theorem eliminationCandidate_spec (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F)
    (free x : Fin n → F) (hx : A *ᵥ x = b) :
    A *ᵥ eliminationCandidate A b free = b ∧ eliminationCandidate A b x = x := by
  induction n generalizing b with
  | zero =>
    have he : ∀ z, eliminationCandidate A b z = x := fun _ => Subsingleton.elim _ _
    simp [he, hx]
  | succ n ih =>
    let B := tailRows A
    have he (i : Fin m) : A i 0 * x 0 + B i ⬝ᵥ Fin.tail x = b i := by
      rw [← show (A *ᵥ Fin.cons (x 0) (Fin.tail x)) i = _ from row_cons A _ _ i,
        Fin.cons_self_tail, hx]
    rw [eliminationCandidate, eliminationCandidate]
    dsimp only
    cases hp : pivotRow A with
    | none =>
      have hz (i : Fin m) : A i 0 = 0 := by
        simpa using List.find?_eq_none.mp hp i (List.mem_finRange i)
      have ht : B *ᵥ Fin.tail x = b := funext fun i => by simpa [hz, mulVec] using he i
      obtain ⟨hs, hr⟩ := ih B b (Fin.tail free) (Fin.tail x) ht
      constructor
      · funext i
        rw [row_cons, hz, zero_mul, zero_add]
        exact congrFun hs i
      · change Fin.cons (x 0) (eliminationCandidate B b (Fin.tail x)) = x
        rw [hr, Fin.cons_self_tail]
    | some p =>
      have hn : A p 0 ≠ 0 := by simpa using List.find?_some hp
      let c := (A p 0)⁻¹ • B p
      let d := (A p 0)⁻¹ * b p
      have h0 : d - c ⬝ᵥ Fin.tail x = x 0 := by
        dsimp only [d, c]
        rw [smul_dotProduct, smul_eq_mul, ← mul_sub, ← he p, add_sub_cancel_right,
          inv_mul_cancel_left₀ hn]
      have ht := (reduced_iff A b c (Fin.tail x) d).mpr (by rw [h0, Fin.cons_self_tail, hx])
      obtain ⟨hs, hr⟩ := ih _ _ (Fin.tail free) (Fin.tail x) ht
      constructor
      · exact (reduced_iff A b c _ d).mp hs
      · dsimp only
        rw [hr, h0, Fin.cons_self_tail]

/-- Solve, returning failure exactly for inconsistent systems. -/
def solveField (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) : Option (Fin n → F) :=
  let x := eliminationCandidate A b 0
  if A *ᵥ x = b then some x else none

theorem solveField_eq_none_iff (A : Matrix (Fin m) (Fin n) F) (b : Fin m → F) :
    solveField A b = none ↔ ∀ x, A *ᵥ x ≠ b := by
  simp only [solveField]
  split
  · rename_i h
    exact iff_of_false (by simp) (fun hn => hn _ h)
  · rename_i h
    exact iff_of_true rfl (fun x hx => h (eliminationCandidate_spec A b 0 x hx).1)

theorem solveField_sound {A : Matrix (Fin m) (Fin n) F} {b : Fin m → F} {x : Fin n → F}
    (h : solveField A b = some x) : A *ᵥ x = b := by
  simp only [solveField] at h
  split at h
  · rwa [← Option.some.inj h]
  · contradiction

/-- An injective system recovers its input. -/
theorem solveField_mulVec {A : Matrix (Fin m) (Fin n) F} (ha : Function.Injective A.mulVec)
    (x : Fin n → F) : solveField A (A *ᵥ x) = some x := by
  have he := ha (eliminationCandidate_spec A (A *ᵥ x) 0 x rfl).1
  simp [solveField, he]

end Cslib.LinearAlgebra
