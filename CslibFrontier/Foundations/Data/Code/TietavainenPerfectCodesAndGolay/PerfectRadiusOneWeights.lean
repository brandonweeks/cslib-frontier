/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.PerfectWeightCounts
import CslibFrontier.Foundations.Data.Hamming

/-!
# Weight recurrences for one-perfect codes

Changing one symbol either creates a nonzero symbol, removes one, or replaces
one nonzero symbol by another. For a one-perfect code, summing these counts
over the disjoint decoding balls yields a recurrence for the weight counts.
-/

public section

namespace Cslib.Code.TietavainenGolay

open Finset

private theorem differenceSupport_update {α : Type*} [DecidableEq α]
    {n : ℕ} (c : Fin n → α) (j : Fin n) (a : α) (ha : a ≠ c j) :
    (univ.filter fun i => Function.update c j a i ≠ c i) = {j} := by
  ext i
  by_cases h : i = j
  · subst i
    simp [ha]
  · simp [h]

private theorem codeWordWeight_update {α : Type*} [DecidableEq α] [Zero α]
    {n : ℕ} (c : Fin n → α) (j : Fin n) (a : α) :
    codeWordWeight (Function.update c j a) =
      codeWordWeight c - (if c j ≠ 0 then 1 else 0) + (if a ≠ 0 then 1 else 0) := by
  have h := hammingDist_update_update c (0 : Fin n → α) j a 0
  rw [show Function.update (0 : Fin n → α) j 0 = 0 from Function.update_eq_self j 0] at h
  change codeWordWeight (Function.update c j a) + (if c j ≠ 0 then 1 else 0) =
    codeWordWeight c + (if a ≠ 0 then 1 else 0) at h
  by_cases hj : c j ≠ 0
  · have hw : codeWordWeight c ≠ 0 := fun hw => hj (congrFun (codeWordWeight_eq_zero.mp hw) j)
    simp only [ite_eq_left hj] at h ⊢
    omega
  · simp only [ite_eq_right hj, Nat.add_zero, Nat.sub_zero] at h ⊢
    exact h

private theorem card_symbols_for_update_weight {α : Type*} [DecidableEq α] [Fintype α] [Zero α]
    {n : ℕ} (c : Fin n → α) (j : Fin n) (i : ℕ) :
    (univ.filter fun a => a ≠ c j ∧ codeWordWeight (Function.update c j a) = i).card =
      if c j = 0 then
        (if i = codeWordWeight c + 1 then Fintype.card α - 1 else 0)
      else
        (if i + 1 = codeWordWeight c then 1 else 0) +
          (if i = codeWordWeight c then Fintype.card α - 2 else 0) := by
  classical
  by_cases h : c j = 0
  · have hsym : (univ.filter fun a => a ≠ c j ∧ codeWordWeight (Function.update c j a) = i) =
        if i = codeWordWeight c + 1 then univ.erase 0 else ∅ := by
      ext a
      by_cases ha : a = 0 <;> by_cases hi : i = codeWordWeight c + 1 <;>
        simp [codeWordWeight_update, h, ha, hi, eq_comm]
    rw [hsym, ite_eq_left h]
    split_ifs <;> simp [card_erase_of_mem (mem_univ _)]
  · rw [ite_eq_right h]
    have ht : 0 < codeWordWeight c := Nat.pos_iff_ne_zero.mpr fun hz =>
      h (congrFun (codeWordWeight_eq_zero.mp hz) j)
    have hw (a : α) : codeWordWeight (Function.update c j a) =
        if a = 0 then codeWordWeight c - 1 else codeWordWeight c := by
      rw [codeWordWeight_update, ite_eq_left h]
      by_cases ha : a = 0
      · simp [ha]
      · rw [ite_eq_left ha, ite_eq_right ha]
        omega
    have hsym : (univ.filter fun a => a ≠ c j ∧ codeWordWeight (Function.update c j a) = i) =
        (if i + 1 = codeWordWeight c then {0} else ∅) ∪
          (if i = codeWordWeight c then (univ.erase 0).erase (c j) else ∅) := by
      ext a
      by_cases ha : a = 0 <;> by_cases hi : i + 1 = codeWordWeight c <;>
        by_cases hj : i = codeWordWeight c <;>
        simp [hw, ha, hi, hj, Ne.symm h, eq_comm] <;> omega
    rw [hsym, card_union_of_disjoint]
    · split_ifs <;>
        simp [card_erase_of_mem (mem_erase.mpr ⟨h, mem_univ _⟩), card_erase_of_mem (mem_univ _),
          Nat.sub_sub]
    · split_ifs <;> simp [disjoint_left]

/-- The weight histogram within a ball of radius one. The three terms count
one-symbol decreases, equal weights (including the center), and one-symbol
increases, respectively. -/
theorem card_filter_weight_eq_dist_le_one {α : Type*} [DecidableEq α] [Fintype α] [Zero α]
    {n : ℕ} (c : Fin n → α) (i : ℕ) :
    (univ.filter fun y => codeWordWeight y = i ∧ codeWordDist y c ≤ 1).card =
      (if i + 1 = codeWordWeight c then codeWordWeight c else 0) +
        (if i = codeWordWeight c then codeWordWeight c * (Fintype.card α - 2) + 1 else 0) +
        (if i = codeWordWeight c + 1 then
          (n - codeWordWeight c) * (Fintype.card α - 1) else 0) := by
  classical
  let A (j : Fin n) : Finset α :=
    univ.filter fun a => a ≠ c j ∧ codeWordWeight (Function.update c j a) = i
  let L (j : Fin n) := (A j).image (Function.update c j)
  let S : Finset (Fin n) := univ.filter fun j => c j ≠ 0
  let Z := ({c} : Finset (Fin n → α)).filter fun _ => i = codeWordWeight c
  have hsupport {y} {j} (hy : y ∈ L j) :
      (univ.filter fun k => y k ≠ c k) = {j} := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    exact differenceSupport_update c j a (mem_filter.mp ha).2.1
  have hpartition : (univ.filter fun y => codeWordWeight y = i ∧ codeWordDist y c ≤ 1) =
      Z ∪ univ.biUnion L := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion]
    constructor
    · rintro ⟨hy, hd⟩
      by_cases heq : y = c
      · subst y
        exact Or.inl (by simp [Z, hy])
      · right
        have hd0 : hammingDist c y ≠ 0 := fun h => heq (hammingDist_eq_zero.mp h).symm
        have hd' : hammingDist c y ≤ 1 := by
          rw [hammingDist_comm]
          exact hd
        obtain ⟨j, hj, -⟩ := hammingDist_eq_one_iff.mp (show hammingDist c y = 1 by omega)
        have hup := update_eq_of_hammingDist_le_one hd' hj
        exact ⟨j, mem_image.mpr
          ⟨y j, mem_filter.mpr ⟨mem_univ _, hj.symm, hup.symm ▸ hy⟩, hup⟩⟩
    · rintro (hy | ⟨j, hj⟩)
      · obtain ⟨rfl, h⟩ : y = c ∧ i = codeWordWeight c := by
          simpa only [Z, mem_filter, mem_singleton] using hy
        exact ⟨h.symm, by simp [codeWordDist]⟩
      · have hdist : codeWordDist y c = 1 := by
          change (univ.filter fun k => y k ≠ c k).card = 1
          rw [hsupport hj, card_singleton]
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
        exact ⟨(mem_filter.mp ha).2.2, hdist.le⟩
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin n))) L := by
    intro j _ k _ hne
    exact disjoint_left.mpr fun _ hj hk => hne (singleton_injective ((hsupport hj).symm.trans
      (hsupport hk)))
  have hcenter : Disjoint Z (univ.biUnion L) := by
    refine disjoint_left.mpr fun y hy hz => ?_
    have heq : y = c := mem_singleton.mp (mem_filter.mp hy).1
    subst y
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hz
    have hm : j ∈ univ.filter (fun k => c k ≠ c k) :=
      (hsupport hj).symm ▸ mem_singleton_self j
    exact (mem_filter.mp hm).2 rfl
  have hcardZ : Z.card = if i = codeWordWeight c then 1 else 0 := by
    by_cases h : i = codeWordWeight c <;> simp [Z, h]
  have hcardL (j : Fin n) : (L j).card = (A j).card := by
    refine card_image_of_injective _ fun a b hab => ?_
    simpa using congrFun hab j
  rw [hpartition, card_union_of_disjoint hcenter, card_biUnion hdisj, hcardZ]
  simp only [hcardL, A, card_symbols_for_update_weight]
  rw [sum_ite]
  have heq : (univ.filter fun j => c j = 0) = univ \ S := by
    ext j
    simp [S]
  rw [heq]
  have hs : S.card = codeWordWeight c := rfl
  have hS : (univ.filter fun j => ¬ c j = 0) = S := by
    ext j
    simp [S]
  rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, card_univ_sdiff, Fintype.card_fin, hS, hs]
  split_ifs <;> simp only [mul_zero, mul_one, mul_add] <;> omega

/-- The weight histogram of words decoded to `c` by any nearest-codeword decoder of a
one-perfect code. This includes the Hamming-code case of [Roth2006], Problem 4.8(1), p. 121. -/
theorem card_filter_weight_eq_nearestDecoder_of_isPerfectCode
    {α : Type*} [Zero α] [Fintype α] [DecidableEq α] {n : ℕ}
    {C : Finset (Fin n → α)} (hC : IsPerfectCode 1 C)
    (D : (Fin n → α) → {c // c ∈ C})
    (hD : ∀ y (c : {c // c ∈ C}), codeWordDist y (D y).val ≤ codeWordDist y c.val)
    (c : {c // c ∈ C}) (i : ℕ) :
    (univ.filter fun y => codeWordWeight y = i ∧ D y = c).card =
      (if i + 1 = codeWordWeight c.val then codeWordWeight c.val else 0) +
        (if i = codeWordWeight c.val then codeWordWeight c.val * (Fintype.card α - 2) + 1 else 0) +
        (if i = codeWordWeight c.val + 1 then
          (n - codeWordWeight c.val) * (Fintype.card α - 1) else 0) := by
  rw [← card_filter_weight_eq_dist_le_one c.val i]
  congr 1
  ext y
  obtain ⟨z, hz, huniq⟩ := hC y
  have hDy : codeWordDist y (D y).val ≤ 1 := (hD y ⟨z, hz.1⟩).trans hz.2
  have hcell : D y = c ↔ codeWordDist y c.val ≤ 1 :=
    ⟨fun h => h ▸ hDy, fun h => Subtype.ext
      ((huniq (D y).val ⟨(D y).property, hDy⟩).trans (huniq c.val ⟨c.property, h⟩).symm)⟩
  simp only [mem_filter, mem_univ, true_and, hcell]

/-- The weight-distribution recurrence for a one-perfect code.
This is Roth's Chapter 4, Problem 4.8(2). -/
theorem weight_count_recurrence_of_isPerfectCode
    {α : Type*} [Zero α] [Fintype α] [DecidableEq α] {n : ℕ}
    {C : Finset (Fin n → α)} (hC : IsPerfectCode 1 C) {i : ℕ} (hi : 0 < i) (hin : i < n) :
    let W (j : ℕ) := (C.filter fun c => codeWordWeight c = j).card
    (i + 1) * W (i + 1) + (i * (Fintype.card α - 2) + 1) * W i +
      (n - i + 1) * (Fintype.card α - 1) * W (i - 1) =
      n.choose i * (Fintype.card α - 1) ^ i := by
  classical
  let W (j : ℕ) := (C.filter fun c => codeWordWeight c = j).card
  change (i + 1) * W (i + 1) + (i * (Fintype.card α - 2) + 1) * W i +
    (n - i + 1) * (Fintype.card α - 1) * W (i - 1) = _
  let B (c : Fin n → α) := univ.filter fun y => codeWordWeight y = i ∧ codeWordDist y c ≤ 1
  have hcover : C.biUnion B = univ.filter fun y => codeWordWeight y = i := by
    ext y
    constructor
    · intro hy
      obtain ⟨_, _, hm⟩ := mem_biUnion.mp hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2.1⟩
    · intro hy
      obtain ⟨c, hc, _⟩ := hC y
      exact mem_biUnion.mpr
        ⟨c, hc.1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2, hc.2⟩⟩
  have hdisj : Set.PairwiseDisjoint (C : Set (Fin n → α)) B := by
    intro c hc d hd hne
    refine disjoint_left.mpr fun y hy hz => hne ?_
    obtain ⟨z, -, huniq⟩ := hC y
    exact (huniq c ⟨hc, (mem_filter.mp hy).2.2⟩).trans
      (huniq d ⟨hd, (mem_filter.mp hz).2.2⟩).symm
  have hweight := card_filter_hammingNorm_eq_choose_mul_pow (ι := Fin n) (α := α) i
  rw [Fintype.card_fin] at hweight
  change (univ.filter fun y : Fin n → α => codeWordWeight y = i).card = _ at hweight
  rw [← hweight, ← hcover, card_biUnion hdisj,
    sum_congr rfl fun c _ => card_filter_weight_eq_dist_le_one c i,
    sum_add_distrib, sum_add_distrib]
  have hsum (j : ℕ) (f : ℕ → ℕ) :
      (∑ c ∈ C, if codeWordWeight c = j then f (codeWordWeight c) else 0) = f j * W j := by
    rw [← sum_filter, sum_congr rfl fun c hc => congrArg f (mem_filter.mp hc).2,
      sum_const, smul_eq_mul, mul_comm]
  have hind (w : ℕ) : w + 1 = i ↔ w = i - 1 := by omega
  have hdown (w : ℕ) : i + 1 = w ↔ w = i + 1 := eq_comm
  have hsame (w : ℕ) : i = w ↔ w = i := eq_comm
  simp only [hdown, hsame, hind]
  rw [hsum (i + 1) (fun w => w), hsum i (fun w => w * (Fintype.card α - 2) + 1),
    hsum (i - 1) (fun w => (n - w) * (Fintype.card α - 1))]
  have hindex : n - (i - 1) = n - i + 1 := by omega
  rw [hindex]

/-- The initial weight counts of a one-perfect code containing zero.
This gives the initial conditions for Roth's Chapter 4, Problem 4.8(2). -/
theorem weight_counts_zero_one_of_isPerfectCode
    {α : Type*} [Zero α] [DecidableEq α] {n : ℕ}
    {C : Finset (Fin n → α)} (hC : IsPerfectCode 1 C) (hzero : 0 ∈ C) :
    (C.filter fun c => codeWordWeight c = 0).card = 1 ∧
      (C.filter fun c => codeWordWeight c = 1).card = 0 := by
  constructor
  · apply card_eq_one.mpr
    refine ⟨0, ext fun c => ?_⟩
    simp only [mem_filter, mem_singleton, codeWordWeight_eq_zero]
    exact ⟨And.right, fun hc => ⟨hc.symm ▸ hzero, hc⟩⟩
  · apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro c hc hw
    have hne : c ≠ 0 := by
      rintro rfl
      simp only [codeWordWeight_zero, Nat.zero_ne_one] at hw
    have hd := minDist_of_isPerfectCode hC hc hzero hne
    rw [codeWordDist_zero] at hd
    omega

/-- A one-perfect code containing zero has one sixth of
`n(n − 1)(q − 1)^2` weight-three words. This is Roth's Chapter 4,
Problem 4.8(3), with the denominator cleared. -/
theorem six_mul_weight_three_count_of_isPerfectCode
    {α : Type*} [Zero α] [Fintype α] [DecidableEq α] {n : ℕ}
    {C : Finset (Fin n → α)} (hC : IsPerfectCode 1 C) (hzero : 0 ∈ C) :
    6 * (C.filter fun c => codeWordWeight c = 3).card =
      n * (n - 1) * (Fintype.card α - 1) ^ 2 := by
  have h := card_filter_weight_eq_minDist_of_isPerfectCode hC hzero
  norm_num at h
  have hchoose := Nat.choose_mul (n := n) (k := 2) (s := 1) (by decide)
  norm_num at hchoose
  calc
    _ = 2 * ((C.filter fun c => codeWordWeight c = 3).card * 3) := by ring
    _ = (n.choose 2 * 2) * (Fintype.card α - 1) ^ 2 := by rw [h]; ring
    _ = _ := by rw [← hchoose]

end Cslib.Code.TietavainenGolay
