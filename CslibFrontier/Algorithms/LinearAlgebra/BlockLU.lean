/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.PackedLU
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Algorithms.LinearAlgebra.LUUniqueness
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Recursive block LU

[GolubVanLoan2013], §3.2.11, pp. 118–119. Equation (3.2.9) and the
assembly step of Algorithm 3.2.3.
The full algorithm computes the panel, solves for the upper-right block, and
recurses on the Schur complement. A positive width ensures termination.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {F : Type*} [Field F] {r s : ℕ}
    {A L U : Matrix (Fin r) (Fin r) F} {B Y : Matrix (Fin r) (Fin s) F}
    {C X : Matrix (Fin s) (Fin r) F} {D M V : Matrix (Fin s) (Fin s) F}

/-- Equation (3.2.9). The rectangular panel and triangular solve let us
compute the Schur update without forming an inverse. -/
theorem schur_update_of_panel (D : Matrix (Fin s) (Fin s) F)
    (ha : A.det ≠ 0) (hlu : L * U = A) (hx : X * U = C) (hy : L * Y = B) :
    D - X * Y = D - C * A⁻¹ * B := by
  have hu : IsUnit U := by
    rw [← hlu, det_mul] at ha
    exact U.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul ha))
  have hi : U * A⁻¹ * L = 1 := by
    apply hu.mul_right_cancel
    rw [Matrix.mul_assoc, hlu, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),
      Matrix.mul_one, Matrix.one_mul]
  rw [← hx, ← hy, Matrix.mul_assoc X, Matrix.mul_assoc X, ← Matrix.mul_assoc _ L, hi,
    Matrix.one_mul]

open GershgorinAndMMatrix

/-- Each leading minor extending the panel factors through the corresponding
leading minor of the Schur complement. -/
theorem schur_leadingMinor (A : Matrix (Fin r) (Fin r) F) (B : Matrix (Fin r) (Fin s) F)
    (C : Matrix (Fin s) (Fin r) F) (D : Matrix (Fin s) (Fin s) F) (ha : A.det ≠ 0) (k : Fin s) :
    sylvesterLeadingMinor ((fromBlocks A B C D).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm) (k.natAdd r) = A.det * sylvesterLeadingMinor (D - C * A⁻¹ * B) k := by
  let := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr ha)
  let f : Fin (k.val + 1) → Fin s := Fin.castLE k.isLt
  let e := finSumFinEquiv (m := r) (n := k.val + 1)
  let g : Fin (r + (k.val + 1)) → Fin (r + s) := Fin.castLE (Nat.add_le_add_left k.isLt r)
  have h (i) : finSumFinEquiv.symm (g (e i)) = Sum.map id f i := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    cases i <;> rfl
  have ht : (((fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).submatrix
      g g).submatrix e e =
      fromBlocks A (B.submatrix id f) (C.submatrix f id) (D.submatrix f f) := by
    ext i j
    simp only [submatrix_apply, h]
    cases i <;> cases j <;> rfl
  change (((fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).submatrix
    g g).det = _
  rw [← det_submatrix_equiv_self e, ht, det_fromBlocks₁₁]
  rfl

/-- Nonzero proper leading minors persist in the recursive Schur solve. -/
theorem schur_proper (A : Matrix (Fin r) (Fin r) F) (B : Matrix (Fin r) (Fin s) F)
    (C : Matrix (Fin s) (Fin r) F) (D : Matrix (Fin s) (Fin s) F) (ha : A.det ≠ 0)
    (h : ∀ k : Fin (r + s), k.val + 1 < r + s → sylvesterLeadingMinor
      ((fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) k ≠ 0) :
    ∀ k : Fin s, k.val + 1 < s → sylvesterLeadingMinor (D - C * A⁻¹ * B) k ≠ 0 := by
  intro k hk
  have hm := h (k.natAdd r) (Nat.add_lt_add_left hk r)
  rw [schur_leadingMinor A B C D ha] at hm
  exact right_ne_zero_of_mul hm

private theorem lower_append (X : Matrix (Fin s) (Fin r) F)
    (hl : L.IsLowerTriangular) (hm : M.IsLowerTriangular) :
    ((fromBlocks L 0 X M).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm).IsLowerTriangular := by
  intro i j hij
  have ht : i < j := hij
  obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective j
  cases i <;> cases j <;> simp only [Fin.lt_def, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, Nat.add_lt_add_iff_left] at ht <;>
    simp only [submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂,
      fromBlocks_apply₁₂]
  · exact hl ht
  · rfl
  · omega
  · exact hm ht

/-- Assembly for Algorithm 3.2.3 from a solved panel and a factorization
of the Schur complement. The trailing block may be singular. -/
theorem blockLU_of_panel (ha : A.det ≠ 0) (hlu : L * U = A)
    (hx : X * U = C) (hy : L * Y = B) (ht : M * V = D - C * A⁻¹ * B)
    (hl : L.IsLowerTriangular) (hd : ∀ i, L i i = 1) (hu : U.IsUpperTriangular)
    (hm : M.IsLowerTriangular) (he : ∀ i, M i i = 1) (hv : V.IsUpperTriangular) :
    let lower := (fromBlocks L 0 X M).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let upper := (fromBlocks U Y 0 V).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    lower.IsLowerTriangular ∧ (∀ i, lower i i = 1) ∧ upper.IsUpperTriangular ∧
      lower * upper = (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  refine ⟨lower_append X hl hm, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective i
    cases i <;> simp [hd, he]
  · intro i j hij
    have h : j < i := hij
    obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective j
    cases i <;> cases j <;> simp only [Fin.lt_def, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, Nat.add_lt_add_iff_left] at h <;>
      simp only [submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂,
        fromBlocks_apply₂₁]
    · exact hu h
    · omega
    · rfl
    · exact hv h
  · rw [← schur_update_of_panel D ha hlu hx hy] at ht
    rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp [hlu, hx, hy, ht, Matrix.zero_mul, Matrix.mul_zero]

/-- A nonzero panel update can leave a singular trailing block. -/
example : (!![(6 : ℚ)] - !![2] * !![3] : Matrix (Fin 1) (Fin 1) ℚ) =
    !![6] - !![4] * (!![2] : Matrix (Fin 1) (Fin 1) ℚ)⁻¹ * !![3] := by
  apply schur_update_of_panel (L := !![1]) (U := !![2])
  · norm_num [det_fin_one]
  all_goals ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]

example (D : Matrix (Fin s) (Fin s) F) (X : Matrix (Fin s) (Fin 0) F)
    (Y : Matrix (Fin 0) (Fin s) F) : D - X * Y = D := by
  ext i j
  simp

/-! ## Tall panels -/

variable [DecidableEq F]

private def panelRows : {n : ℕ} → Matrix (Fin n) (Fin n) F →
    Matrix (Fin s) (Fin n) F → Option (Matrix (Fin s) (Fin n) F)
  | 0, _, C => some C
  | _ + 1, U, C => do
    if s ≠ 0 ∧ U 0 0 = 0 then none
    else
      let x := fun i => C i 0 / U 0 0
      let Z ← panelRows (U.submatrix Fin.succ Fin.succ)
        (Matrix.of fun i j => C i j.succ - x i * U 0 j.succ)
      return Matrix.of fun i => Fin.cons (x i) (Z i)

private theorem panelRows_spec (U : Matrix (Fin r) (Fin r) F)
    (C : Matrix (Fin s) (Fin r) F) (hu : U.IsUpperTriangular) :
    match panelRows U C with
    | none => s ≠ 0 ∧ ∃ i, U i i = 0
    | some X => (s ≠ 0 → ∀ i, U i i ≠ 0) ∧ X * U = C := by
  induction r with
  | zero =>
    rw [panelRows]
    exact ⟨fun _ i => i.elim0, Subsingleton.elim _ _⟩
  | succ n ih =>
    rw [panelRows]
    by_cases hp : s ≠ 0 ∧ U 0 0 = 0
    · rw [ite_eq_left hp]
      exact ⟨hp.1, 0, hp.2⟩
    · rw [ite_eq_right hp]
      let T := U.submatrix Fin.succ Fin.succ
      let R := Matrix.of fun i (j : Fin n) => C i j.succ - C i 0 / U 0 0 * U 0 j.succ
      have ht : T.IsUpperTriangular := fun _ _ hij => hu (Fin.succ_lt_succ_iff.mpr hij)
      have h := ih T R ht
      simp only [show panelRows (U.submatrix Fin.succ Fin.succ) (Matrix.of fun i j =>
        C i j.succ - C i 0 / U 0 0 * U 0 j.succ) = panelRows T R from rfl]
      cases hz : panelRows T R with
      | none =>
        rw [hz] at h
        obtain ⟨hs, j, hj⟩ := h
        exact ⟨hs, j.succ, hj⟩
      | some Z =>
        rw [hz] at h
        refine ⟨fun hs i => ?_, ?_⟩
        · cases i using Fin.cases with
          | zero => exact fun e => hp ⟨hs, e⟩
          | succ j => exact h.1 hs j
        · ext i j
          have hn : U 0 0 ≠ 0 := fun e => hp ⟨(Fin.pos i).ne', e⟩
          cases j using Fin.cases with
          | zero =>
            simp [Matrix.mul_apply, Fin.sum_univ_succ, div_mul_cancel₀ _ hn,
              show ∀ j : Fin n, U j.succ 0 = 0 from fun j => hu (Fin.succ_pos j)]
          | succ j =>
            have he := congrArg (fun M : Matrix (Fin s) (Fin n) F => M i j) h.2
            simp only [R, T, Matrix.mul_apply, submatrix_apply, of_apply] at he
            simp [Matrix.mul_apply, Fin.sum_univ_succ, he]

/-- Rectangular elimination (3.2.8) with a square top block A and extra rows C.
Schedule the top block first and use its stored upper rows to update C. -/
def panelLU (A : Matrix (Fin r) (Fin r) F) (C : Matrix (Fin s) (Fin r) F) :
    Option (Matrix (Fin r ⊕ Fin s) (Fin r) F) := do
  let P ← packedLU A
  let X ← panelRows (packedUpper P) C
  return fromRows P X

open GershgorinAndMMatrix

/-- For a nonempty lower rectangle the last pivot is also a divisor. An empty
lower rectangle recovers ordinary square LU, including a possible zero last pivot. -/
theorem panelLU_isSome_iff (A : Matrix (Fin r) (Fin r) F) (C : Matrix (Fin s) (Fin r) F) :
    (panelLU A C).isSome ↔
      (∀ k : Fin r, k.val + 1 < r → sylvesterLeadingMinor A k ≠ 0) ∧
      (s ≠ 0 → A.det ≠ 0) := by
  rw [← packedLU_isSome_iff]
  unfold panelLU
  cases h : packedLU A with
  | none => simp
  | some P =>
    obtain ⟨hl, hd, hu, he⟩ := packedLU_spec A P h
    have hd' : A.det = ∏ i, packedUpper P i i := by
      rw [← he, det_mul_of_unitLower_upper hl hd hu]
    have hs := panelRows_spec (packedUpper P) C hu
    cases hx : panelRows (packedUpper P) C with
    | none =>
      rw [hx] at hs
      obtain ⟨hn, i, hi⟩ := hs
      have hz : A.det = 0 := hd'.trans (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      simp [hn, hz, hx]
    | some X =>
      rw [hx] at hs
      suffices s ≠ 0 → A.det ≠ 0 by simpa [hx] using this
      intro hn
      rw [hd']
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hs.1 hn i)

/-- The packed square part and the bottom rows reconstruct the full panel.
Only the strict lower triangle of the square part holds multipliers. -/
theorem panelLU_spec (A : Matrix (Fin r) (Fin r) F) (C : Matrix (Fin s) (Fin r) F)
    (Q : Matrix (Fin r ⊕ Fin s) (Fin r) F) (h : panelLU A C = some Q) :
    let P := Q.submatrix Sum.inl id
    let X := Q.submatrix Sum.inr id
    packedLU A = some P ∧ X * packedUpper P = C ∧
      fromRows (packedLower P) X * packedUpper P = fromRows A C := by
  simp only [panelLU, bind, Option.bind_eq_some_iff] at h
  obtain ⟨P, hp, X, hx, hq⟩ := h
  cases hq
  obtain ⟨_, _, hu, he⟩ := packedLU_spec A P hp
  have hs := panelRows_spec (packedUpper P) C hu
  rw [hx] at hs
  refine ⟨hp, hs.2, ?_⟩
  change fromRows (packedLower P) X * packedUpper P = _
  rw [fromRows_mul, he, hs.2]

/-- The unit diagonal guarantees the upper-right solve succeeds after panel elimination. -/
theorem panelLU_upper_solve (Q : Matrix (Fin r ⊕ Fin s) (Fin r) F)
    (h : panelLU A C = some Q) (B : Matrix (Fin r) (Fin s) F) :
    let L := packedLower (Q.submatrix Sum.inl id)
    ∃ Y, forwardSubstituteMany L B = some Y ∧ L * Y = B := by
  obtain ⟨hp, _, _⟩ := panelLU_spec A C Q h
  obtain ⟨hl, hd, _, _⟩ := packedLU_spec A _ hp
  let L := packedLower (Q.submatrix Sum.inl id)
  have hs := forwardSubstituteMany_spec L B hl
  cases hy : forwardSubstituteMany L B with
  | none =>
    rw [hy] at hs
    have hn : L.det ≠ 0 := hl.det_ne_zero_iff.mpr fun i => by
      rw [diag_apply, hd]
      exact one_ne_zero
    exact (hn hs.2).elim
  | some Y =>
    rw [hy] at hs
    exact ⟨Y, hy, (hs.2 Y).mpr rfl⟩

/-- Use the computed panel and upper-right solve in Algorithm 3.2.3.
The recursive trailing factorization remains an input. -/
theorem blockLU_of_panelLU (Q : Matrix (Fin r ⊕ Fin s) (Fin r) F)
    (h : panelLU A C = some Q) (hs : s ≠ 0)
    (hy : forwardSubstituteMany (packedLower (Q.submatrix Sum.inl id)) B = some Y)
    (ht : M * V = D - Q.submatrix Sum.inr id * Y)
    (hm : M.IsLowerTriangular) (he : ∀ i, M i i = 1) (hv : V.IsUpperTriangular) :
    let P := Q.submatrix Sum.inl id
    let X := Q.submatrix Sum.inr id
    let lower := (fromBlocks (packedLower P) 0 X M).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
    let upper := (fromBlocks (packedUpper P) Y 0 V).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
    lower.IsLowerTriangular ∧ (∀ i, lower i i = 1) ∧ upper.IsUpperTriangular ∧
      lower * upper = (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  obtain ⟨hp, hx, _⟩ := panelLU_spec A C Q h
  obtain ⟨hl, hd, hu, hlu⟩ := packedLU_spec A _ hp
  have ha := ((panelLU_isSome_iff A C).mp (by simp [h])).2 hs
  obtain ⟨Z, hz, hsolve⟩ := panelLU_upper_solve Q h B
  rw [hy] at hz
  cases hz
  rw [schur_update_of_panel D ha hlu hx hsolve] at ht
  exact blockLU_of_panel ha hlu hx hsolve ht hl hd hu hm he hv

example : (panelLU (0 : Matrix (Fin 0) (Fin 0) ℚ) (0 : Matrix (Fin 3) (Fin 0) ℚ)).isSome := by
  rw [panelLU_isSome_iff]
  simp

example : (panelLU !![(0 : ℚ)] !![1]).isNone := by
  rw [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none, panelLU_isSome_iff]
  simp

/-- The two full factors returned by recursive block LU. -/
structure LUFactors (F : Type*) (n : ℕ) where
  /-- Unit lower triangular factor. -/
  lower : Matrix (Fin n) (Fin n) F
  /-- Upper triangular factor. -/
  upper : Matrix (Fin n) (Fin n) F

private def blockStep (A : Matrix (Fin r) (Fin r) F) (B : Matrix (Fin r) (Fin s) F)
    (C : Matrix (Fin s) (Fin r) F) (D : Matrix (Fin s) (Fin s) F)
    (recLU : Matrix (Fin s) (Fin s) F → Option (LUFactors F s)) :
    Option (LUFactors F (r + s)) := do
  let Q ← panelLU A C
  let P := Q.submatrix Sum.inl id
  let X := Q.submatrix Sum.inr id
  let Y ← forwardSubstituteMany (packedLower P) B
  let T ← recLU (D - X * Y)
  return ⟨(fromBlocks (packedLower P) 0 X T.lower).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm,
    (fromBlocks (packedUpper P) Y 0 T.upper).submatrix finSumFinEquiv.symm finSumFinEquiv.symm⟩

private def splitStep {n : ℕ} (hn : n = r + s) (A : Matrix (Fin n) (Fin n) F)
    (recLU : Matrix (Fin s) (Fin s) F → Option (LUFactors F s)) :
    Option (LUFactors F n) := by
  subst n
  let W := A.submatrix (finSumFinEquiv (m := r) (n := s)) finSumFinEquiv
  exact blockStep W.toBlocks₁₁ W.toBlocks₁₂ W.toBlocks₂₁ W.toBlocks₂₂ recLU

/-- Algorithm 3.2.3. At positive block width b, each recursive call
eliminates b more columns. The base case uses outer-product LU. -/
def blockLU (b : ℕ) (hb : 0 < b) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    Option (LUFactors F n) :=
  if h : n ≤ b then
    (packedLU A).map fun P => ⟨packedLower P, packedUpper P⟩
  else
    splitStep (r := b) (s := n - b) (by omega) A (fun T => blockLU b hb T)
termination_by n
decreasing_by omega

omit [DecidableEq F] in
private theorem leading_castAdd (A : Matrix (Fin r) (Fin r) F) (B : Matrix (Fin r) (Fin s) F)
    (C : Matrix (Fin s) (Fin r) F) (D : Matrix (Fin s) (Fin s) F) (k : Fin r) :
    sylvesterLeadingMinor A k = sylvesterLeadingMinor
      ((fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) (k.castAdd s) := by
  let W := (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have he (i j : Fin r) : W (Fin.castAdd s i) (Fin.castAdd s j) = A i j := by simp [W]
  unfold sylvesterLeadingMinor
  congr 1
  ext i j
  exact (he ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).symm

private theorem panel_ready (A : Matrix (Fin r) (Fin r) F) (B : Matrix (Fin r) (Fin s) F)
    (C : Matrix (Fin s) (Fin r) F) (D : Matrix (Fin s) (Fin s) F) (hs : 0 < s)
    (h : ∀ k : Fin (r + s), k.val + 1 < r + s →
      sylvesterLeadingMinor
        ((fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) k ≠ 0) :
    (panelLU A C).isSome := by
  have hall (k : Fin r) : sylvesterLeadingMinor A k ≠ 0 := by
    rw [leading_castAdd A B C D k]
    exact h (k.castAdd s) (by simp; omega)
  rw [panelLU_isSome_iff]
  refine ⟨fun k _ => hall k, fun _ => ?_⟩
  cases r with
  | zero => simp
  | succ m => exact hall (Fin.last m)

private def blockSpec {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (out : Option (LUFactors F n)) :
    Prop :=
  match out with
  | none => ¬∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0
  | some T => (∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0) ∧
      T.lower.IsLowerTriangular ∧ (∀ i, T.lower i i = 1) ∧
      T.upper.IsUpperTriangular ∧ T.lower * T.upper = A

private theorem blockStep_spec (A : Matrix (Fin r) (Fin r) F) (B : Matrix (Fin r) (Fin s) F)
    (C : Matrix (Fin s) (Fin r) F) (D : Matrix (Fin s) (Fin s) F) (hs : 0 < s)
    (recLU : Matrix (Fin s) (Fin s) F → Option (LUFactors F s))
    (ih : ∀ T, blockSpec T (recLU T)) :
    blockSpec ((fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
      (blockStep A B C D recLU) := by
  unfold blockStep
  cases hq : panelLU A C with
  | none =>
    intro h
    have hp := panel_ready A B C D hs h
    simp [hq] at hp
  | some Q =>
    obtain ⟨Y, hy, hY⟩ := panelLU_upper_solve Q hq B
    simp only [bind, Option.bind, hy]
    let X := Q.submatrix Sum.inr id
    obtain ⟨hp, hx, _⟩ := panelLU_spec A C Q hq
    have hlu := (packedLU_spec A _ hp).2.2.2
    obtain ⟨hgA, hdet⟩ := (panelLU_isSome_iff A C).mp (by simp [hq])
    have ha := hdet hs.ne'
    have eq : D - X * Y = D - C * A⁻¹ * B := schur_update_of_panel D ha hlu hx hY
    specialize ih (D - X * Y)
    cases ht : recLU (D - X * Y) with
    | none =>
      rw [ht] at ih
      intro h
      rw [eq] at ih
      exact ih (schur_proper A B C D ha h)
    | some T =>
      rw [ht] at ih
      obtain ⟨hg, hm, he, hv, hmul⟩ := ih
      refine ⟨?_, blockLU_of_panelLU Q hq hs.ne' hy hmul hm he hv⟩
      rw [eq] at hg
      intro k hk
      cases k using Fin.addCases with
      | left k =>
        rw [← leading_castAdd]
        by_cases hi : k.val + 1 < r
        · exact hgA k hi
        · have hr : r = k.val + 1 := by omega
          have e : sylvesterLeadingMinor A k = A.det :=
            det_submatrix_equiv_self (finCongr hr.symm) A
          rwa [e]
      | right k =>
        rw [schur_leadingMinor A B C D ha]
        exact mul_ne_zero ha (hg k (by simp at hk; omega))

private theorem splitStep_spec {n : ℕ} (hn : n = r + s) (A : Matrix (Fin n) (Fin n) F)
    (hs : 0 < s) (recLU : Matrix (Fin s) (Fin s) F → Option (LUFactors F s))
    (ih : ∀ T, blockSpec T (recLU T)) :
    blockSpec A (splitStep hn A recLU) := by
  subst n
  let W := A.submatrix (finSumFinEquiv (m := r) (n := s)) finSumFinEquiv
  have h := blockStep_spec W.toBlocks₁₁ W.toBlocks₁₂ W.toBlocks₂₁ W.toBlocks₂₂ hs recLU ih
  rw [fromBlocks_toBlocks] at h
  have he : W.submatrix finSumFinEquiv.symm finSumFinEquiv.symm = A := by
    ext i j
    simp [W]
  rw [he] at h
  exact h

/-- Correctness of recursive block LU at any positive width. Failure implies a
singular proper leading block. A singular last pivot need not cause failure. -/
theorem blockLU_spec (b : ℕ) (hb : 0 < b) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    match blockLU b hb A with
    | none => ¬∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0
    | some T => (∀ k : Fin n, k.val + 1 < n → sylvesterLeadingMinor A k ≠ 0) ∧
      T.lower.IsLowerTriangular ∧ (∀ i, T.lower i i = 1) ∧
      T.upper.IsUpperTriangular ∧ T.lower * T.upper = A := by
  change blockSpec A (blockLU b hb A)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [blockLU]
    split
    · cases hp : packedLU A with
      | none =>
        intro h
        have hs := (packedLU_isSome_iff A).mpr h
        simp [hp] at hs
      | some P =>
        exact ⟨(packedLU_isSome_iff A).mp (by simp [hp]), packedLU_spec A P hp⟩
    · exact splitStep_spec _ _ (by omega) _ (ih (n - b) (by omega))

end Cslib.LinearAlgebra
