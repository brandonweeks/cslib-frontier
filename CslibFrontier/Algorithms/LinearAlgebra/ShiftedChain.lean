/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.ShiftedPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Shifted triangular chains

[GolubVanLoan2013], P3.1.6, p. 110. The image of an unknown first component
through each suffix is affine. Cache its slope and intercept until the pivot is solved.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {F : Type*} [Field F] {n : ℕ}

private def images (x : Fin n → F) :
    List (Matrix (Fin n) (Fin n) F) → List (Fin n → F)
  | [] => [x]
  | A :: As => ((A :: As).prod *ᵥ x) :: images x As

private theorem images_head (x : Fin n → F) (As : List (Matrix (Fin n) (Fin n) F)) :
    (images x As).headD 0 = As.prod *ᵥ x := by
  cases As <;> simp [images]

private structure RowStage (F : Type*) (n : ℕ) where
  slope : F
  offset : F
  extend : F → List (Fin (n + 1) → F)

private def buildStage : List (Matrix (Fin (n + 1)) (Fin (n + 1)) F) →
    List (Fin n → F) → FlopCount (RowStage F n)
  | [], xs => ⟨⟨1, 0, fun g => [Fin.cons g (xs.headD 0)]⟩, 0, 0, 0⟩
  | A :: As, xs =>
    let t := buildStage As xs.tail
    let d := dotProductCounted (Fin.tail (A 0)) (xs.tail.headD 0)
    let a := A 0 0 * t.value.slope
    let c := A 0 0 * t.value.offset + d.value
    let e := fun g => Fin.cons (a * g + c) (xs.headD 0) :: t.value.extend g
    ⟨⟨a, c, e⟩, t.muls + d.muls + 3, t.adds + d.adds + 2, 0⟩

private def trailing (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :=
  A.submatrix Fin.succ Fin.succ

private theorem buildStage_spec (As : List (Matrix (Fin (n + 1)) (Fin (n + 1)) F))
    (ha : ∀ A ∈ As, A.IsUpperTriangular) (x : Fin n → F) (g : F) :
    let t := buildStage As (images x (As.map trailing))
    As.prod *ᵥ Fin.cons g x =
      Fin.cons (t.value.slope * g + t.value.offset) ((As.map trailing).prod *ᵥ x) ∧
    t.value.extend g = images (Fin.cons g x) As := by
  induction As with
  | nil => simp [images, buildStage]
  | cons A As ih =>
    obtain ⟨hv, he⟩ := ih (fun B hb => ha B (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, images, buildStage, List.tail_cons, List.headD_cons,
      dotProductCounted_eq, images_head, List.prod_cons, ← mulVec_mulVec, hv,
      upperCons A (ha A List.mem_cons_self), he, trailing]
    constructor
    · congr 1
      ring
    · congr 2
      ring

private theorem upperProd (As : List (Matrix (Fin n) (Fin n) F))
    (ha : ∀ A ∈ As, A.IsUpperTriangular) : As.prod.IsUpperTriangular := by
  induction As with
  | nil =>
    intro i j hij
    simp [(show j < i from hij).ne']
  | cons A As ih =>
    rw [List.prod_cons]
    exact (ha A List.mem_cons_self).mul (ih fun B hb => ha B (List.mem_cons_of_mem _ hb))

private theorem stageData (As : List (Matrix (Fin (n + 1)) (Fin (n + 1)) F))
    (ha : ∀ A ∈ As, A.IsUpperTriangular) (xs : List (Fin n → F)) :
    let t := buildStage As xs
    t.value.slope = As.prod 0 0 ∧ t.muls + t.adds = As.length * (2 * n + 5) ∧
      ∀ i : Fin n, (As.map trailing).prod i i = As.prod i.succ i.succ := by
  induction As generalizing xs with
  | nil => simp [buildStage]
  | cons A As ih =>
    have hu := ha A List.mem_cons_self
    have hr : ∀ B ∈ As, B.IsUpperTriangular := fun B hb => ha B (List.mem_cons_of_mem _ hb)
    obtain ⟨hs, hc, hd⟩ := ih hr xs.tail
    have hm : ∀ B ∈ (A :: As).map trailing, B.IsUpperTriangular := by
      intro B hb i j hij
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hb
      exact ha C hC (i := i.succ) (j := j.succ) (Fin.succ_lt_succ_iff.mpr hij)
    have hl := BlockTriangular.diag_mul Function.injective_id hu (upperProd As hr)
    have ht := BlockTriangular.diag_mul Function.injective_id
      (hm (trailing A) List.mem_cons_self)
      (upperProd (As.map trailing) fun B hb => hm B (List.mem_cons_of_mem _ hb))
    simp only [buildStage, dotProductCounted_eq, List.prod_cons, List.map_cons, List.length_cons]
    refine ⟨?_, ?_, fun i => ?_⟩
    · rw [hs]
      exact (congrFun hl 0).symm
    · rw [Nat.add_mul, one_mul, ← hc]
      omega
    · exact (congrFun ht i).trans ((congrArg (fun t => A i.succ i.succ * t) (hd i)).trans
        (congrFun hl i.succ).symm)

variable [DecidableEq F]

private def chainCore (z : F) : {m : ℕ} → List (Matrix (Fin m) (Fin m) F) →
    (Fin m → F) → Option (FlopCount (List (Fin m → F)))
  | 0, As, _ => some ⟨List.replicate (As.length + 1) Fin.elim0, 0, 0, 0⟩
  | _ + 1, As, b => do
    let t ← chainCore z (As.map trailing) (Fin.tail b)
    let r := buildStage As t.value
    let d := r.value.slope - z
    if d = 0 then none else
      let g := (b 0 - r.value.offset) / d
      return ⟨r.value.extend g, t.muls + r.muls, t.adds + r.adds + 2, t.divs + 1⟩

variable (z : F) (As : List (Matrix (Fin n) (Fin n) F)) (b : Fin n → F)

/-- Solve a shifted ordered product with a right-to-left pass per row.
The final cached vector corresponds to the empty suffix, hence is the solution. -/
def solveShiftedChain : Option (FlopCount (Fin n → F)) :=
  (chainCore z As b).map fun t => { t with value := t.value.getLastD 0 }

private theorem chainCore_spec (ha : ∀ A ∈ As, A.IsUpperTriangular) :
    match chainCore z As b with
    | none => ∃ i, As.prod i i - z = 0
    | some t => (∀ i, As.prod i i - z ≠ 0) ∧
      (∃ x, t.value = images x As ∧ As.prod *ᵥ x - z • x = b) ∧
      t.muls + t.adds + t.divs = As.length * (n ^ 2 + 4 * n) + 3 * n := by
  induction n with
  | zero =>
    rw [chainCore]
    have h0 (Bs : List (Matrix (Fin 0) (Fin 0) F)) :
        List.replicate (Bs.length + 1) (Fin.elim0 : Fin 0 → F) = images Fin.elim0 Bs := by
      induction Bs with
      | nil => rfl
      | cons B Bs ih =>
        rw [List.length_cons, List.replicate_succ, ih, images]
        exact congrArg (fun v => v :: images Fin.elim0 Bs) (Subsingleton.elim _ _)
    exact ⟨fun i => i.elim0, ⟨Fin.elim0, h0 _, Subsingleton.elim _ _⟩, by simp⟩
  | succ n ih =>
    have ht : ∀ B ∈ As.map trailing, B.IsUpperTriangular := by
      intro B hb i j hij
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hb
      exact ha C hC (i := i.succ) (j := j.succ) (Fin.succ_lt_succ_iff.mpr hij)
    specialize ih (As.map trailing) (Fin.tail b) ht
    rw [chainCore]
    cases he : chainCore z (As.map trailing) (Fin.tail b) with
    | none =>
      rw [he] at ih
      obtain ⟨i, hi⟩ := ih
      exact ⟨i.succ, by rw [← (stageData As ha []).2.2 i]; exact hi⟩
    | some t =>
      rw [he] at ih
      obtain ⟨hd, ⟨x, hx, hv⟩, hc⟩ := ih
      rw [List.length_map] at hc
      obtain ⟨hs, hw, heq⟩ := stageData As ha t.value
      let r := (buildStage As t.value).value
      by_cases hz : r.slope - z = 0
      · simp only [Option.bind_eq_bind, Option.bind_some, show (buildStage As t.value).value.slope
          - z = 0 from hz, ite_true]
        exact ⟨0, by rw [← hs]; exact hz⟩
      · simp only [Option.bind_eq_bind, Option.bind_some, show ¬(buildStage As t.value).value.slope
          - z = 0 from hz, ite_false, pure]
        let g := (b 0 - r.offset) / (r.slope - z)
        have h := buildStage_spec As ha x g
        rw [← hx] at h
        refine ⟨?_, ⟨Fin.cons g x, h.2, ?_⟩, ?_⟩
        · rw [Fin.forall_fin_succ]
          exact ⟨by rw [← hs]; exact hz, fun i => by rw [← heq]; exact hd i⟩
        · rw [h.1]
          funext i
          cases i using Fin.cases with
          | zero =>
            change r.slope * g + r.offset - z * g = b 0
            unfold g
            field_simp
            ring
          | succ i => exact congrFun hv i
        · ring_nf at hc hw ⊢
          omega

/-- Rejection certifies singularity. Success gives the solution and exact arithmetic work,
including the two scalar subtractions and the division at every row. -/
theorem solveShiftedChain_spec (ha : ∀ A ∈ As, A.IsUpperTriangular) :
    let M := As.prod - z • (1 : Matrix (Fin n) (Fin n) F)
    match solveShiftedChain z As b with
    | none => M.det = 0
    | some t => M.det ≠ 0 ∧ M *ᵥ t.value = b ∧
        t.muls + t.adds + t.divs = As.length * (n ^ 2 + 4 * n) + 3 * n := by
  have hdiag : (As.prod - z • (1 : Matrix (Fin n) (Fin n) F)).det ≠ 0 ↔
      ∀ i, As.prod i i - z ≠ 0 := by
    have hu : (z • (1 : Matrix (Fin n) (Fin n) F)).IsUpperTriangular := by
      intro i j h
      simp [(show j < i from h).ne']
    rw [IsUpperTriangular.det_ne_zero_iff ((upperProd As ha).sub hu)]
    simp
  have h := chainCore_spec z As b ha
  unfold solveShiftedChain
  cases he : chainCore z As b with
  | none =>
    rw [he] at h
    obtain ⟨i, hi⟩ := h
    exact Classical.byContradiction fun hd => hdiag.mp hd i hi
  | some t =>
    rw [he] at h
    obtain ⟨hd, ⟨x, hx, hv⟩, hc⟩ := h
    have hl (Bs : List (Matrix (Fin n) (Fin n) F)) (v : Fin n → F) :
        (images x Bs).getLastD v = x := by
      induction Bs generalizing v with
      | nil => rfl
      | cons B Bs ih => rw [images, List.getLastD_cons, ih]
    refine ⟨hdiag.mpr hd, ?_, hc⟩
    change (As.prod - z • (1 : Matrix (Fin n) (Fin n) F)) *ᵥ t.value.getLastD 0 = b
    rw [hx, hl, sub_mulVec, smul_mulVec, one_mulVec]
    exact hv

/-- For a nonempty chain the successful schedule uses at most 8 p n² operations. -/
theorem solveShiftedChain_work_le (ha : ∀ A ∈ As, A.IsUpperTriangular) (hp : As ≠ [])
    (t : FlopCount (Fin n → F)) (h : solveShiftedChain z As b = some t) :
    t.muls + t.adds + t.divs ≤ 8 * As.length * n ^ 2 := by
  have he := solveShiftedChain_spec z As b ha
  rw [h] at he
  rw [he.2.2]
  have hn : n ≤ n ^ 2 := by
    cases n with
    | zero => simp
    | succ n => exact Nat.le_self_pow (by decide) _
  have hl := Nat.mul_le_mul_left As.length hn
  have hm : n ≤ As.length * n := Nat.le_mul_of_pos_left n (List.length_pos_iff.mpr hp)
  ring_nf at hl hm ⊢
  omega

end Cslib.LinearAlgebra
