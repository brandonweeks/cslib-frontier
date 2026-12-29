/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import Mathlib.Data.Matrix.Block
import CslibFrontier.Foundations.Data.Code.RandomLinear
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Minimum distance of systematic parity-check codes

For the parity-check ensemble `[A | I]`, nonzero low-weight kernel words
must have a nonzero first block. Counting the possible words removes the
ball on the second block from the whole Hamming ball. Each bad check
matrix accounts for at least `q - 1` witnesses, by nonzero scalar multiplication.
-/

public section

namespace Cslib.Code

open Finset Matrix

private theorem card_filter_hammingNorm_le_sum {F ι : Type*} [Zero F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (s : ℕ) :
    #{y : ι → F | hammingNorm y ≤ s} =
      ∑ j ∈ range (s + 1), (Fintype.card ι).choose j * (Fintype.card F - 1) ^ j := by
  have h := card_filter_hammingDist_le_eq_sum (β := fun _ : ι => F) 0 s
  rw [sum_congr rfl fun j _ => card_filter_hammingDist_eq_choose_mul_pow (fun _ => rfl) 0 j] at h
  simpa only [hammingDist_zero_left] using h

private theorem card_split_hammingBall {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (k r s : ℕ) :
    #{y : Fin k ⊕ Fin r → F | y ∘ Sum.inl ≠ 0 ∧ hammingNorm y ≤ s} =
      (∑ j ∈ range (s + 1), (k + r).choose j * (Fintype.card F - 1) ^ j) -
        ∑ j ∈ range (s + 1), r.choose j * (Fintype.card F - 1) ^ j := by
  classical
  let B : Finset (Fin k ⊕ Fin r → F) := {y | hammingNorm y ≤ s}
  have hp := card_filter_add_card_filter_not (s := B) (fun y => y ∘ Sum.inl = 0)
  have hfirst : #(B.filter fun y => y ∘ Sum.inl = 0) =
      #{v : Fin r → F | hammingNorm v ≤ s} := by
    refine card_nbij' (fun y => y ∘ Sum.inr) (Sum.elim 0) ?_ ?_ ?_ ?_
    · intro y hy
      have h := (mem_filter.mp hy).1
      have hz := (mem_filter.mp hy).2
      change y ∘ Sum.inl = 0 at hz
      simp only [B, mem_filter, mem_univ, true_and] at h
      rw [hammingNorm_sum_type] at h
      change hammingNorm (y ∘ Sum.inl) + hammingNorm (y ∘ Sum.inr) ≤ s at h
      rw [hz, hammingNorm_zero, zero_add] at h
      exact mem_filter.mpr ⟨mem_univ _, h⟩
    · intro v hv
      have h := (mem_filter.mp hv).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by
        rw [hammingNorm_sum_type]
        change hammingNorm ((0 : Fin k → F)) + hammingNorm v ≤ s
        rwa [hammingNorm_zero, zero_add]⟩, Sum.elim_comp_inl (0 : Fin k → F) v⟩
    · intro y hy
      have hz := (mem_filter.mp hy).2
      funext i
      cases i with
      | inl i => exact (congrFun hz i).symm
      | inr i => rfl
    · intro v _
      rfl
  have hsecond : #(B.filter fun y => ¬ y ∘ Sum.inl = 0) =
      #{y : Fin k ⊕ Fin r → F | y ∘ Sum.inl ≠ 0 ∧ hammingNorm y ≤ s} := by
    dsimp only [B]
    rw [filter_filter, filter_congr (fun _ _ => and_comm)]
  rw [hfirst, hsecond] at hp
  have hV := card_filter_hammingNorm_le_sum (F := F) (ι := Fin r) s
  rw [Fintype.card_fin] at hV
  have hB : #B = ∑ j ∈ range (s + 1), (k + r).choose j * (Fintype.card F - 1) ^ j := by
    change #{y : Fin k ⊕ Fin r → F | hammingNorm y ≤ s} = _
    rw [card_filter_hammingNorm_le_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  rw [hB] at hp
  rw [hV] at hp
  omega

open Classical in
/-- The systematic parity-check ensemble bound [Roth2006], Problem 4.15(2), p. 124.
Write `q` for the field size and `V(n,s)` for the volume of a radius-`s` Hamming ball.
At most a fraction `(V(k+r,s)-V(r,s))/((q-1)*q^r)` of the matrices `[A | I]`
have a nonzero kernel word of weight at most `s`. The denominators are cleared. -/
theorem card_filter_systematic_minDist_le_mul_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (k r s : ℕ) :
    #{A : Matrix (Fin r) (Fin k) F |
        minDist (parityCheckCode (Matrix.fromCols A (1 : Matrix (Fin r) (Fin r) F)) :
          Set (Fin k ⊕ Fin r → F)) ≤ (s : ℕ∞)} *
        (Fintype.card F - 1) * Fintype.card F ^ r ≤
      ((∑ j ∈ range (s + 1), (k + r).choose j * (Fintype.card F - 1) ^ j) -
        ∑ j ∈ range (s + 1), r.choose j * (Fintype.card F - 1) ^ j) *
        Fintype.card F ^ (k * r) := by
  classical
  let q := Fintype.card F
  let H (A : Matrix (Fin r) (Fin k) F) := A.fromCols (1 : Matrix (Fin r) (Fin r) F)
  let R (y : Fin k ⊕ Fin r → F) (A : Matrix (Fin r) (Fin k) F) := H A *ᵥ y = 0
  let X : Finset (Fin k ⊕ Fin r → F) := {y | y ∘ Sum.inl ≠ 0 ∧ hammingNorm y ≤ s}
  let bad : Finset (Matrix (Fin r) (Fin k) F) :=
    {A | minDist (parityCheckCode (H A) : Set (Fin k ⊕ Fin r → F)) ≤ (s : ℕ∞)}
  change #bad * (q - 1) * q ^ r ≤ _
  have hbad (A : Matrix (Fin r) (Fin k) F) (hA : A ∈ bad) :
      q - 1 ≤ #(X.bipartiteBelow R A) := by
    have nh := not_lt_of_ge (mem_filter.mp hA).2
    rw [lt_minDist_parityCheckCode_iff] at nh
    push Not at nh
    obtain ⟨y, hy, hAy, hwt⟩ := nh
    have hleft : y ∘ Sum.inl ≠ 0 := by
      intro hz
      have hr : y ∘ Sum.inr = 0 := by
        simpa only [H, fromCols_mulVec, hz, mulVec_zero, one_mulVec, zero_add] using hAy
      apply hy
      funext i
      cases i with
      | inl i => exact congrFun hz i
      | inr i => exact congrFun hr i
    let T := (univ.erase (0 : F)).image (fun a : F => a • y)
    have hsub : T ⊆ X.bipartiteBelow R A := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      have ha0 := (mem_erase.mp ha).1
      have hl : (a • y) ∘ Sum.inl ≠ 0 := by
        intro h
        exact (smul_ne_zero ha0 hleft) h
      have hz : hammingNorm (a • y) ≤ s := hammingNorm_smul_le_hammingNorm.trans hwt
      exact (mem_bipartiteBelow R).mpr ⟨mem_filter.mpr ⟨mem_univ _, hl, hz⟩, by
        change H A *ᵥ (a • y) = 0
        rw [mulVec_smul, hAy, smul_zero]⟩
    convert card_le_card hsub using 1
    rw [card_image_of_injective _ (smul_left_injective F hy), card_erase_of_mem (mem_univ _),
      card_univ]
  have hone (y : Fin k ⊕ Fin r → F) (hy : y ∈ X) :
      #(univ.bipartiteAbove R y) * q ^ r = q ^ (k * r) := by
    have hl := (mem_filter.mp hy).2.1
    change y ∘ Sum.inl ≠ 0 at hl
    have hparts : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by
      funext i
      cases i <;> rfl
    have h := card_filter_systematic_mulVec_eq_zero_mul_pow (y ∘ Sum.inl) (y ∘ Sum.inr)
      (Or.inl hl)
    simpa only [bipartiteAbove, R, H, hparts, hl, ite_false] using h
  have hcount : #bad * (q - 1) ≤ ∑ y ∈ X, #(univ.bipartiteAbove R y) := by
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, ← smul_eq_mul, ← sum_const]
    exact (sum_le_sum hbad).trans (sum_le_sum_of_subset (subset_univ _))
  calc
    _ ≤ (∑ y ∈ X, #(univ.bipartiteAbove R y)) * q ^ r := Nat.mul_le_mul_right _ hcount
    _ = #X * q ^ (k * r) := by rw [sum_mul, sum_congr rfl hone, sum_const, smul_eq_mul]
    _ = _ := by rw [card_split_hammingBall]

/-- When `s` does not exceed the block length, a parity-check code has minimum
distance at most `s` exactly when some `s` columns are linearly dependent.
A smaller dependent set can be enlarged to size `s`. -/
theorem minDist_parityCheckCode_le_iff_exists_dependent_columns {F ι κ : Type*}
    [Field F] [DecidableEq F] [Fintype ι] (H : Matrix κ ι F) {s : ℕ}
    (hs : s ≤ Fintype.card ι) :
    minDist (parityCheckCode H : Set (ι → F)) ≤ (s : ℕ∞) ↔
      ∃ S : Finset ι, S.card = s ∧ ¬ LinearIndependent F (fun i : S => H.col i) := by
  classical
  constructor
  · intro h
    have hn := not_lt_of_ge h
    rw [lt_minDist_parityCheckCode_iff] at hn
    push Not at hn
    obtain ⟨y, hy, hHy, hwt⟩ := hn
    let T : Finset ι := {i | y i ≠ 0}
    have hs' : s ≤ (univ : Finset ι).card := by rwa [card_univ]
    obtain ⟨S, hTS, _, hcard⟩ := exists_subsuperset_card_eq (subset_univ T) hwt hs'
    let emb : S ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
    let z : S → F := y ∘ Subtype.val
    have hext : extend emb z = y := by
      funext i
      by_cases hi : i ∈ S
      · exact extend_emb emb z ⟨i, hi⟩
      · have hni : ∀ j, emb j ≠ i := by
          rintro j rfl
          exact hi j.property
        have hyi : y i = 0 := by
          by_contra hn
          exact hi (hTS (mem_filter.mpr ⟨mem_univ _, hn⟩))
        exact (extend_of_notMem emb z hni).trans hyi.symm
    refine ⟨S, hcard, ?_⟩
    change ¬ LinearIndependent F (H.submatrix id emb).col
    rw [← Matrix.mulVec_injective_iff]
    intro hi
    have hz : (H.submatrix id emb) *ᵥ z = 0 := by rw [← mulVec_extend, hext, hHy]
    have hz0 : z = 0 := hi (hz.trans (mulVec_zero _).symm)
    apply hy
    rw [← hext, hz0]
    simpa only [extendLinearMap_apply] using map_zero (extendLinearMap F F emb)
  · rintro ⟨S, hcard, hS⟩
    let emb : S ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
    change ¬ LinearIndependent F (H.submatrix id emb).col at hS
    rw [← Matrix.mulVec_injective_iff, ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot] at hS
    obtain ⟨z, hz, hnz⟩ := (Submodule.ne_bot_iff _).mp hS
    have hz0 : (H.submatrix id emb) *ᵥ z = 0 := LinearMap.mem_ker.mp hz
    by_contra! hd
    have h := (lt_minDist_parityCheckCode_iff H).mp hd (extend emb z)
      (fun hz' => hnz (funext fun i => (extend_emb emb z i).symm.trans
        (congrFun hz' (emb i))))
      ((mulVec_extend H emb z).trans hz0)
    rw [hammingNorm_extend] at h
    exact not_lt_of_ge ((hammingNorm_le_card_fintype (x := z)).trans_eq
      (Fintype.card_coe S |>.trans hcard)) h

open Classical in
/-- The fraction bound of Roth's Problem 4.15(2) for the event as phrased in the
book: the systematic parity-check matrix contains a dependent set of `s` columns. -/
theorem card_filter_systematic_dependent_columns_mul_le {F : Type*} [Field F] [Fintype F]
    (k r s : ℕ) (hs : s ≤ k + r) :
    #{A : Matrix (Fin r) (Fin k) F | ∃ S : Finset (Fin k ⊕ Fin r), S.card = s ∧
        ¬ LinearIndependent F (fun i : S => (A.fromCols (1 : Matrix (Fin r) (Fin r) F)).col i)} *
        (Fintype.card F - 1) * Fintype.card F ^ r ≤
      ((∑ j ∈ range (s + 1), (k + r).choose j * (Fintype.card F - 1) ^ j) -
        ∑ j ∈ range (s + 1), r.choose j * (Fintype.card F - 1) ^ j) *
        Fintype.card F ^ (k * r) := by
  rw [filter_congr fun A _ => (minDist_parityCheckCode_le_iff_exists_dependent_columns
    (A.fromCols (1 : Matrix (Fin r) (Fin r) F)) (by simpa only [Fintype.card_sum,
      Fintype.card_fin] using hs)).symm]
  exact card_filter_systematic_minDist_le_mul_le k r s

/-- The systematic parity-check matrix `[A | I]` is uniquely determined by its
code, since the code contains precisely one word extending each first block. -/
theorem parityCheckCode_systematic_injective {F : Type*} [Field F] (k r : ℕ) :
    Function.Injective (fun A : Matrix (Fin r) (Fin k) F =>
      parityCheckCode (A.fromCols (1 : Matrix (Fin r) (Fin r) F))) := by
  classical
  intro A B hAB
  change parityCheckCode (A.fromCols (1 : Matrix (Fin r) (Fin r) F)) =
    parityCheckCode (B.fromCols (1 : Matrix (Fin r) (Fin r) F)) at hAB
  apply Matrix.ext_of_mulVec_single
  intro j
  let u : Fin k → F := Pi.single j 1
  have hm : Sum.elim u (-(A *ᵥ u)) ∈
      parityCheckCode (B.fromCols (1 : Matrix (Fin r) (Fin r) F)) := by
    rw [← hAB, mem_parityCheckCode, fromCols_mulVec_sumElim, one_mulVec, add_neg_cancel]
  rw [mem_parityCheckCode, fromCols_mulVec_sumElim, one_mulVec, add_neg_eq_zero] at hm
  exact hm.symm

/-- The code of the parity-check matrix `[A | I]` has dimension `k`. -/
theorem finrank_parityCheckCode_systematic {F : Type*} [Field F] {k r : ℕ}
    (A : Matrix (Fin r) (Fin k) F) :
    Module.finrank F (parityCheckCode (A.fromCols (1 : Matrix (Fin r) (Fin r) F))) = k := by
  let H := A.fromCols (1 : Matrix (Fin r) (Fin r) F)
  have hsurj : Function.Surjective H.mulVec := by
    intro y
    refine ⟨Sum.elim 0 y, ?_⟩
    rw [show H = A.fromCols (1 : Matrix (Fin r) (Fin r) F) from rfl,
      fromCols_mulVec_sumElim, mulVec_zero, one_mulVec, zero_add]
  have hd := finrank_parityCheckCode_add_rank H
  rw [mulVec_surjective_iff_rank_eq_card.mp hsurj, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hd
  change Module.finrank F (parityCheckCode H) = k
  omega

open Classical in
/-- The distance bound of Roth's Problem 4.15(2) for uniform systematic
`[k+r,k]` codes, obtained by their unique parity-check presentation `[A | I]`. -/
theorem card_filter_systematic_codes_minDist_le_mul_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (k r s : ℕ) :
    (((univ : Finset (Matrix (Fin r) (Fin k) F)).image
        (fun A => parityCheckCode (A.fromCols (1 : Matrix (Fin r) (Fin r) F)))).filter
        (fun C : Submodule F (Fin k ⊕ Fin r → F) =>
          minDist (C : Set (Fin k ⊕ Fin r → F)) ≤ (s : ℕ∞))).card *
        (Fintype.card F - 1) * Fintype.card F ^ r ≤
      ((∑ j ∈ range (s + 1), (k + r).choose j * (Fintype.card F - 1) ^ j) -
        ∑ j ∈ range (s + 1), r.choose j * (Fintype.card F - 1) ^ j) *
        Fintype.card F ^ (k * r) := by
  rw [filter_image, card_image_of_injective _ (parityCheckCode_systematic_injective k r)]
  exact card_filter_systematic_minDist_le_mul_le k r s

open Classical in
-- For binary length two and target distance two the bound excludes at least one
-- of the two parity checks in the ensemble.
example :
    #{A : Matrix (Fin 1) (Fin 1) (ZMod 2) |
      ∃ S : Finset (Fin 1 ⊕ Fin 1), S.card = 1 ∧
        ¬ LinearIndependent (ZMod 2) (fun i : S =>
          (A.fromCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))).col i)} ≤ 1 := by
  have h := card_filter_systematic_dependent_columns_mul_le (F := ZMod 2) 1 1 1 (by decide)
  norm_num [ZMod.card, sum_range_succ] at h
  omega

end Cslib.Code
