/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.ForwardSubstitution
public import CslibFrontier.Algorithms.LinearAlgebra.Gaxpy
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic of blocked forward elimination

[GolubVanLoan2013], §§3.1.4–5, (3.1.4), p. 109 and P3.1.3, p. 110.
Count a successful schedule with one forward substitution per right-hand side
on each diagonal block. Each trailing matrix update charges a multiplication
and a subtraction per term, the same cost as multiply-add in `ijkUpdate`.
The fraction describes scalar arithmetic, excluding memory traffic and timing.
-/

public section

namespace Cslib.LinearAlgebra

/-- Arithmetic in the trailing matrix updates for q right-hand sides. -/
def level3Work : List ℕ → ℕ → ℕ
  | [], _ => 0
  | r :: rs, q => 2 * r * rs.sum * q + level3Work rs q

/-- The leading charge agrees with the counted rectangular update. -/
theorem level3Work_cons_ijkUpdate {F : Type} (o : {ι : Type} → Query.FlopQuery F ι → ι)
    {r q : ℕ} (rs : List ℕ)
    (A : Matrix (Fin rs.sum) (Fin r) F) (X : Matrix (Fin r) (Fin q) F)
    (B : Matrix (Fin rs.sum) (Fin q) F) :
    let t := ijkUpdate A X B rs.sum le_rfl
    level3Work (r :: rs) q = t.cost o (Query.FlopQuery.weight 1 1 1) + level3Work rs q := by
  simp only [ijkUpdate_cost, level3Work]
  ring

/-- On a nonsingular diagonal block the q counted column solves cost r²q. -/
theorem blockDiagonal_work {F : Type} [Field F] [DecidableEq F] {r q : ℕ}
    (L : Matrix (Fin r) (Fin r) F) (B : Matrix (Fin r) (Fin q) F)
    (hl : L.IsLowerTriangular) (hd : L.det ≠ 0) :
    ∃ t : Fin q → Fin r → F,
      (∀ j, (forwardSubstituteCounted L (B.col j) r le_rfl).eval Query.FlopQuery.honest =
        some (t j)) ∧
      (∑ j, (forwardSubstituteCounted L (B.col j) r le_rfl).cost Query.FlopQuery.honest
        (Query.FlopQuery.weight 1 1 1)) = r ^ 2 * q := by
  choose t ht using fun j => forwardSubstituteCounted_flops L (B.col j) hl hd
  refine ⟨t, fun j => (ht j).1, ?_⟩
  simp [fun j => (ht j).2.2, Nat.mul_comm]

/-- Arbitrary lists of block sizes give the same total work, even with empty blocks. -/
theorem level3Work_add_diagonal (sizes : List ℕ) (q : ℕ) :
    level3Work sizes q + (sizes.map (fun r => r ^ 2 * q)).sum = sizes.sum ^ 2 * q := by
  induction sizes with
  | nil => simp [level3Work]
  | cons r rs ih =>
    simp only [level3Work, List.map_cons, List.sum_cons]
    rw [add_add_add_comm, ih]
    ring

/-- Fraction of work spent in matrix updates. Assign zero when no work occurs. -/
noncomputable def level3Fraction (sizes : List ℕ) (q : ℕ) : ℝ :=
  (level3Work sizes q : ℝ) / ((sizes.sum : ℝ) ^ 2 * q)

/-- There is no fraction to measure for a zero order or no right-hand sides. -/
theorem level3Fraction_zero (sizes : List ℕ) (q : ℕ) (h : sizes.sum = 0 ∨ q = 0) :
    level3Fraction sizes q = 0 := by
  rcases h with h | h <;> simp [level3Fraction, h]

private theorem level3Work_cast (sizes : List ℕ) (q : ℕ) :
    (level3Work sizes q : ℝ) + ((sizes.map (fun r => r ^ 2 * q)).sum : ℕ) =
      (sizes.sum : ℝ) ^ 2 * q := by
  exact_mod_cast level3Work_add_diagonal sizes q

/-- At positive width, block count and number of columns, the book's fraction
is exact in the stated arithmetic convention. -/
theorem level3Fraction_replicate {N r q : ℕ} (hN : 0 < N) (hr : 0 < r) (hq : 0 < q) :
    level3Fraction (List.replicate N r) q = 1 - 1 / (N : ℝ) := by
  have h := level3Work_cast (List.replicate N r) q
  simp only [level3Fraction, List.map_replicate, List.sum_replicate, smul_eq_mul,
    Nat.cast_mul] at h ⊢
  rw [eq_sub_of_add_eq h]
  push_cast
  field_simp

/-- If no block exceeds b, at most b/n of the work is outside the updates.
This includes partitions with a shorter last block. -/
theorem level3Fraction_lower_bound (sizes : List ℕ) {b q : ℕ} (hn : 0 < sizes.sum)
    (hq : 0 < q) (hb : ∀ r ∈ sizes, r ≤ b) :
    1 - (b : ℝ) / sizes.sum ≤ level3Fraction sizes q := by
  have hd : (sizes.map (fun r => r ^ 2 * q)).sum ≤ b * sizes.sum * q := by
    clear hn
    induction sizes with
    | nil => simp
    | cons r rs ih =>
      rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.mul_add, Nat.add_mul, sq]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hb r (by simp))))
        (ih fun i hi => hb i (List.mem_cons_of_mem _ hi))
  have hc : (((sizes.map (fun r => r ^ 2 * q)).sum : ℕ) : ℝ) ≤ b * (sizes.sum : ℝ) * q := by
    exact_mod_cast hd
  rw [level3Fraction, le_div_iff₀ (by positivity)]
  rw [show (1 - (b : ℝ) / sizes.sum) * ((sizes.sum : ℝ) ^ 2 * q) =
      (sizes.sum : ℝ) ^ 2 * q - b * sizes.sum * q by field_simp]
  linarith [level3Work_cast sizes q]

end Cslib.LinearAlgebra
