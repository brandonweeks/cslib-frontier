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

open Matrix Query FlopQuery

variable {F : Type} [Field F] {n : ℕ}

private def images (x : Fin n → F) :
    List (Matrix (Fin n) (Fin n) F) → List (Fin n → F)
  | [] => [x]
  | A :: As => ((A :: As).prod *ᵥ x) :: images x As

private theorem images_head (x : Fin n → F) (As : List (Matrix (Fin n) (Fin n) F)) :
    (images x As).headD 0 = As.prod *ᵥ x := by
  cases As <;> simp [images]

private inductive Cache (F : Type) (n : ℕ)
  | last (x : Fin n → F)
  | next (a c : F) (x : Fin n → F) (tail : Cache F n)

private def extend {F : Type} (g : F) : Cache F n →
    FreeM (FlopQuery F) (List (Fin (n + 1) → F))
  | .last x => pure [Fin.cons g x]
  | .next a c x tail => do
    let v ← FreeM.lift (FlopQuery.arith (.mul a g))
    let w ← FreeM.lift (FlopQuery.arith (.add v c))
    return Fin.cons w x :: (← extend g tail)

private structure RowStage (F : Type) (n : ℕ) where
  slope : F
  offset : F
  cache : Cache F n

private def buildStage {F : Type} [Zero F] [One F] :
    List (Matrix (Fin (n + 1)) (Fin (n + 1)) F) →
    List (Fin n → F) → FreeM (FlopQuery F) (RowStage F n)
  | [], xs => pure ⟨1, 0, .last (xs.headD 0)⟩
  | A :: As, xs => do
    let t ← buildStage As xs.tail
    let d ← dotProductCounted (Fin.tail (A 0)) (xs.tail.headD 0)
    let a ← FreeM.lift (FlopQuery.arith (.mul (A 0 0) t.slope))
    let u ← FreeM.lift (FlopQuery.arith (.mul (A 0 0) t.offset))
    let c ← FreeM.lift (FlopQuery.arith (.add u d))
    return ⟨a, c, .next a c (xs.headD 0) t.cache⟩

private def trailing (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :=
  A.submatrix Fin.succ Fin.succ

private theorem buildStage_spec (As : List (Matrix (Fin (n + 1)) (Fin (n + 1)) F))
    (ha : ∀ A ∈ As, A.IsUpperTriangular) (x : Fin n → F) (g : F) :
    let t := (buildStage As (images x (As.map trailing))).eval honest
    As.prod *ᵥ Fin.cons g x =
      Fin.cons (t.slope * g + t.offset) ((As.map trailing).prod *ᵥ x) ∧
    (extend g t.cache).eval honest = images (Fin.cons g x) As := by
  induction As with
  | nil => simp [images, buildStage, extend]
  | cons A As ih =>
    obtain ⟨hv, he⟩ := ih (fun B hb => ha B (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, images, buildStage, extend, List.tail_cons, List.headD_cons,
      FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, honest, ArithQuery.honest,
      dotProductCounted_eq (F := F) honest (fun _ _ => rfl) (fun _ _ => rfl),
      images_head, List.prod_cons, ← mulVec_mulVec, hv,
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
    let t := (buildStage As xs).eval honest
    t.slope = As.prod 0 0 ∧
      ∀ i : Fin n, (As.map trailing).prod i i = As.prod i.succ i.succ := by
  induction As generalizing xs with
  | nil => simp [buildStage]
  | cons A As ih =>
    have hu := ha A List.mem_cons_self
    have hr : ∀ B ∈ As, B.IsUpperTriangular := fun B hb => ha B (List.mem_cons_of_mem _ hb)
    obtain ⟨hs, hd⟩ := ih hr xs.tail
    have hm : ∀ B ∈ (A :: As).map trailing, B.IsUpperTriangular := by
      intro B hb i j hij
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hb
      exact ha C hC (i := i.succ) (j := j.succ) (Fin.succ_lt_succ_iff.mpr hij)
    have hl := BlockTriangular.diag_mul Function.injective_id hu (upperProd As hr)
    have ht := BlockTriangular.diag_mul Function.injective_id
      (hm (trailing A) List.mem_cons_self)
      (upperProd (As.map trailing) fun B hb => hm B (List.mem_cons_of_mem _ hb))
    simp only [buildStage, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, honest,
      ArithQuery.honest, List.prod_cons, List.map_cons]
    refine ⟨?_, fun i => ?_⟩
    · rw [hs]
      exact (congrFun hl 0).symm
    · exact (congrFun ht i).trans ((congrArg (fun t => A i.succ i.succ * t) (hd i)).trans
        (congrFun hl i.succ).symm)

section
variable {F : Type} [Zero F] [One F] [DecidableEq F]

private def chainCore (z : F) : {m : ℕ} → List (Matrix (Fin m) (Fin m) F) →
    (Fin m → F) → FreeM (FlopQuery F) (Option (List (Fin m → F)))
  | 0, As, _ => pure (some (List.replicate (As.length + 1) Fin.elim0))
  | _ + 1, As, b => do
    let some t ← chainCore z (As.map trailing) (Fin.tail b) | return none
    let r ← buildStage As t
    let d ← FreeM.lift (FlopQuery.arith (.sub r.slope z))
    if d = 0 then return none
    let y ← FreeM.lift (FlopQuery.arith (.sub (b 0) r.offset))
    let g ← FreeM.lift (FlopQuery.div y d)
    return some (← extend g r.cache)

/-- Solve a shifted ordered product with a right-to-left pass per row.
The final cached vector corresponds to the empty suffix, hence is the solution. -/
def solveShiftedChain (z : F) (As : List (Matrix (Fin n) (Fin n) F)) (b : Fin n → F) :
    FreeM (FlopQuery F) (Option (Fin n → F)) := do
  let t ← chainCore z As b
  return t.map fun xs => xs.getLastD 0

end

variable [DecidableEq F] (z : F) (As : List (Matrix (Fin n) (Fin n) F)) (b : Fin n → F)

private theorem chainCore_spec (ha : ∀ A ∈ As, A.IsUpperTriangular) :
    match (chainCore z As b).eval honest with
    | none => ∃ i, As.prod i i - z = 0
    | some t => (∀ i, As.prod i i - z ≠ 0) ∧
      (∃ x, t = images x As ∧ As.prod *ᵥ x - z • x = b) := by
  induction n with
  | zero =>
    rw [chainCore, FreeM.eval_pure]
    have h0 (Bs : List (Matrix (Fin 0) (Fin 0) F)) :
        List.replicate (Bs.length + 1) (Fin.elim0 : Fin 0 → F) = images Fin.elim0 Bs := by
      induction Bs with
      | nil => rfl
      | cons B Bs ih =>
        rw [List.length_cons, List.replicate_succ, ih, images]
        exact congrArg (fun v => v :: images Fin.elim0 Bs) (Subsingleton.elim _ _)
    exact ⟨fun i => i.elim0, ⟨Fin.elim0, h0 _, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    have ht : ∀ B ∈ As.map trailing, B.IsUpperTriangular := by
      intro B hb i j hij
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hb
      exact ha C hC (i := i.succ) (j := j.succ) (Fin.succ_lt_succ_iff.mpr hij)
    specialize ih (As.map trailing) (Fin.tail b) ht
    rw [chainCore, FreeM.eval_bind]
    cases he : (chainCore z (As.map trailing) (Fin.tail b)).eval honest with
    | none =>
      rw [he] at ih
      obtain ⟨i, hi⟩ := ih
      exact ⟨i.succ, by rw [← (stageData As ha []).2 i]; exact hi⟩
    | some t =>
      rw [he] at ih
      obtain ⟨hd, ⟨x, hx, hv⟩⟩ := ih
      obtain ⟨hs, heq⟩ := stageData As ha t
      let r := (buildStage As t).eval honest
      by_cases hz : r.slope - z = 0
      · simp only [FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, honest, ArithQuery.honest,
           show ((buildStage As t).eval honest).slope
          - z = 0 from hz, ite_true]
        exact ⟨0, by rw [← hs]; exact hz⟩
      · simp only [FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, honest, ArithQuery.honest,
           show ¬((buildStage As t).eval honest).slope
          - z = 0 from hz, ite_false]
        let g := (b 0 - r.offset) / (r.slope - z)
        have h := buildStage_spec As ha x g
        rw [← hx] at h
        refine ⟨?_, ⟨Fin.cons g x, h.2, ?_⟩⟩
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

/-- Rejection certifies singularity. Success gives the solution of the shifted system. -/
theorem solveShiftedChain_spec (ha : ∀ A ∈ As, A.IsUpperTriangular) :
    let M := As.prod - z • (1 : Matrix (Fin n) (Fin n) F)
    match (solveShiftedChain z As b).eval honest with
    | none => M.det = 0
    | some t => M.det ≠ 0 ∧ M *ᵥ t = b := by
  have hdiag : (As.prod - z • (1 : Matrix (Fin n) (Fin n) F)).det ≠ 0 ↔
      ∀ i, As.prod i i - z ≠ 0 := by
    have hu : (z • (1 : Matrix (Fin n) (Fin n) F)).IsUpperTriangular := by
      intro i j h
      simp [(show j < i from h).ne']
    rw [IsUpperTriangular.det_ne_zero_iff ((upperProd As ha).sub hu)]
    simp
  have h := chainCore_spec z As b ha
  rw [solveShiftedChain, FreeM.eval_bind]
  cases he : (chainCore z As b).eval honest with
  | none =>
    rw [he] at h
    obtain ⟨i, hi⟩ := h
    exact Classical.byContradiction fun hd => hdiag.mp hd i hi
  | some t =>
    rw [he] at h
    obtain ⟨hd, ⟨x, hx, hv⟩⟩ := h
    have hl (Bs : List (Matrix (Fin n) (Fin n) F)) (v : Fin n → F) :
        (images x Bs).getLastD v = x := by
      induction Bs generalizing v with
      | nil => rfl
      | cons B Bs ih => rw [images, List.getLastD_cons, ih]
    refine ⟨hdiag.mpr hd, ?_⟩
    change (As.prod - z • (1 : Matrix (Fin n) (Fin n) F)) *ᵥ t.getLastD 0 = b
    rw [hx, hl, sub_mulVec, smul_mulVec, one_mulVec]
    exact hv

section
variable {F : Type} [Zero F] [One F]
  (o : {ι : Type} → FlopQuery F ι → ι) (a m d : ℕ)

private theorem stage_cost (As : List (Matrix (Fin (n + 1)) (Fin (n + 1)) F))
    (xs : List (Fin n → F)) (g : F) :
    let r := buildStage As xs
    r.cost o (weight a m d) + (extend g (r.eval o).cache).cost o (weight a m d) =
      As.length * (n * (a + m) + 2 * a + 3 * m) := by
  induction As generalizing xs with
  | nil => simp [buildStage, extend]
  | cons A As ih =>
    specialize ih xs.tail
    dsimp only at ih
    simp only [buildStage, FreeM.cost_bind, FreeM.eval_bind, FreeM.eval_pure, extend,
      FreeM.cost_pure, FreeM.cost_lift, weight, ArithQuery.weight, List.length_cons,
      dotProductCounted_cost, Nat.add_mul, one_mul]
    ring_nf at ih ⊢
    omega

variable [DecidableEq F] (z : F) (As : List (Matrix (Fin n) (Fin n) F)) (b : Fin n → F)

private theorem chainCore_cost (h : ((chainCore z As b).eval o).isSome) :
    (chainCore z As b).cost o (weight a m d) =
      As.length * (n.choose 2 * (a + m) + n * (2 * a + 3 * m)) + n * (2 * a + d) := by
  induction n with
  | zero => simp [chainCore]
  | succ n ih =>
    rw [chainCore, FreeM.eval_bind] at h
    rw [chainCore, FreeM.cost_bind]
    cases he : (chainCore z (As.map trailing) (Fin.tail b)).eval o with
    | none => simp [he] at h
    | some t =>
      specialize ih (As.map trailing) (Fin.tail b) (by simp [he])
      simp only [he, FreeM.eval_bind, FreeM.eval_lift, FreeM.cost_bind, FreeM.cost_lift,
        weight, ArithQuery.weight, ih, List.length_map] at h ⊢
      let r := (buildStage As t).eval o
      let v := o (.arith (.sub r.slope z))
      by_cases hp : v = 0
      · simp [show o (.arith (.sub ((buildStage As t).eval o).slope z)) = 0 from hp] at h
      let g := o (.div (o (.arith (.sub (b 0) r.offset))) v)
      have hw := stage_cost o a m d As t g
      simp only [show o (.arith (.sub ((buildStage As t).eval o).slope z)) ≠ 0 from hp,
        ite_false, FreeM.cost_bind, FreeM.eval_lift, FreeM.cost_lift, FreeM.cost_pure,
        weight, ArithQuery.weight, Nat.choose_succ_succ, Nat.choose_one_right]
      dsimp only [g, v, r] at hw
      ring_nf at hw ⊢
      omega

/-- Each successful row incurs two subtractions and a division in addition to
the cost of forming and evaluating one affine expression for each factor. -/
theorem solveShiftedChain_cost (z : F) (As : List (Matrix (Fin n) (Fin n) F)) (b : Fin n → F)
    (o : {ι : Type} → FlopQuery F ι → ι) (a m d : ℕ)
    (h : ((solveShiftedChain z As b).eval o).isSome) :
    (solveShiftedChain z As b).cost o (weight a m d) =
      As.length * (n.choose 2 * (a + m) + n * (2 * a + 3 * m)) + n * (2 * a + d) := by
  simp only [solveShiftedChain, FreeM.eval_bind, FreeM.eval_pure, Option.isSome_map,
    FreeM.cost_bind, FreeM.cost_pure, add_zero] at h ⊢
  exact chainCore_cost o a m d z As b h

/-- Successful unit-weight query count, including the empty product. -/
theorem solveShiftedChain_flops (o : {ι : Type} → FlopQuery F ι → ι)
    (h : ((solveShiftedChain z As b).eval o).isSome) :
    (solveShiftedChain z As b).cost o (weight 1 1 1) =
      As.length * (n ^ 2 + 4 * n) + 3 * n := by
  rw [solveShiftedChain_cost z As b o 1 1 1 h]
  have he (n : ℕ) : n.choose 2 * 2 + n = n ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring_nf at ih ⊢
      omega
  rw [← he n]
  ring

/-- For a nonempty chain the successful schedule uses at most 8 p n² operations. -/
theorem solveShiftedChain_work_le (hp : As ≠ []) (o : {ι : Type} → FlopQuery F ι → ι)
    (h : ((solveShiftedChain z As b).eval o).isSome) :
    (solveShiftedChain z As b).cost o (weight 1 1 1) ≤ 8 * As.length * n ^ 2 := by
  rw [solveShiftedChain_flops z As b o h]
  have hn : n ≤ n ^ 2 := by
    cases n with
    | zero => simp
    | succ n => exact Nat.le_self_pow (by decide) _
  have hl := Nat.mul_le_mul_left As.length hn
  have hm : n ≤ As.length * n := Nat.le_mul_of_pos_left n (List.length_pos_iff.mpr hp)
  ring_nf at hl hm ⊢
  omega

end

end Cslib.LinearAlgebra
