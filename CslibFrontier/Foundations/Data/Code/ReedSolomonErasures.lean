/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.CyclicReedSolomon
public import CslibFrontier.Foundations.Data.Code.ErrorsAndErasures
public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# Erasure locators and mixed Reed–Solomon recovery

Multiplying the syndrome by the locator of a set of known erasures and dropping one
coefficient per erasure gives the syndromes of a scaled word. The scale at a coordinate
is the product of its differences from the erased evaluation points. It vanishes exactly
at the erasures when the points are distinct.

For a full orbit of roots of unity, Berlekamp–Massey and Forney correct this scaled word.
Division at the surviving positions and interpolation then recover the entire codeword.
-/

public section

namespace Cslib.Code

open Polynomial Finset Lagrange BerlekampMasseyBCHForney

variable {F : Type*} [Field F] {n r b t : ℕ} {loc : Fin n → F}

/-- Multiply each symbol by the evaluation of the monic polynomial whose roots are the
erased points. No supplied value at an erased position survives this operation. -/
noncomputable def scaleErasures (loc : Fin n → F) (E : Finset (Fin n)) (w : Fin n → F) :
    Fin n → F :=
  fun i => w i * (nodal E loc).eval (loc i)

/-- For an arbitrary number of available syndromes, coefficient `s + j` of the product
with the erasure locator is check `j` on the scaled word, where `s` is the erasure count. -/
theorem coeff_locator_mul_syndrome {S : F[X]} {w : Fin n → F}
    (hS : ∀ k < r, S.coeff k = ∑ i, w i * loc i ^ (b + k))
    (E : Finset (Fin n)) (j : ℕ) (hj : E.card + j < r) :
    (bchLocatorOn loc E * S).coeff (E.card + j) =
      ∑ i, scaleErasures loc E w i * loc i ^ (b + j) := by
  induction E using Finset.induction_on generalizing j with
  | empty => simpa [bchLocatorOn, scaleErasures] using hS j (by simpa using hj)
  | @insert a E ha ih =>
    rw [card_insert_of_notMem ha] at hj ⊢
    have step : bchLocatorOn loc (insert a E) =
        (1 - C (loc a) * X) * bchLocatorOn loc E := prod_insert ha
    rw [step, mul_assoc, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul,
      Nat.add_right_comm E.card 1 j, coeff_X_mul, Nat.add_assoc E.card j 1,
      ih (j + 1) (by omega), ih j (by omega), Finset.mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [scaleErasures, scaleErasures, eval_nodal, eval_nodal, prod_insert ha,
      ← Nat.add_assoc, pow_succ]
    ring

private theorem scale_ne_zero (hinj : Function.Injective loc) {E : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ E) : (nodal E loc).eval (loc i) ≠ 0 := by
  exact eval_nodal_not_at_node fun j hj => hinj.ne (ne_of_mem_of_not_mem hj hi).symm

/-- Each erasure consumes one consecutive parity check. -/
theorem isAlternantBCHWord_scaleErasures {c : Fin n → F} (E : Finset (Fin n))
    (hc : ∀ k < r, ∑ i, c i * loc i ^ (b + k) = 0) (budget : 2 * t + E.card ≤ r) :
    IsAlternantBCHWord loc b t (scaleErasures loc E c) := by
  have hS (k : ℕ) (hk : k < r) : (0 : F[X]).coeff k = ∑ i, c i * loc i ^ (b + k) := by
    rw [coeff_zero, hc k hk]
  intro j
  rw [← coeff_locator_mul_syndrome hS E j.val (by omega), mul_zero, coeff_zero]

variable [DecidableEq F]

/-- The distance of the scaled words counts precisely the disagreements outside the erasures. -/
theorem hammingDist_scaleErasures (hinj : Function.Injective loc) (E : Finset (Fin n))
    (w c : Fin n → F) :
    hammingDist (scaleErasures loc E w) (scaleErasures loc E c) =
      (disagreementsOutside E w c).card := by
  unfold hammingDist disagreementsOutside
  congr 1
  refine filter_congr fun i _ => ?_
  by_cases hi : i ∈ E
  · simp [scaleErasures, eval_nodal_at_node hi, hi]
  simp [scaleErasures, hi, mul_left_inj' (scale_ne_zero hinj hi)]

/-- Decode a code of dimension `k` and an unknown-error budget `t`. Interpolate from the
corrected surviving symbols, so erased message coordinates are recovered as well. -/
noncomputable def bmForneyWithErasures (loc : Fin n → F) (k t : ℕ) (E : Finset (Fin n))
    (rx : Fin n → F) : Fin n → F :=
  let y := bmForneyDecode loc 1 t (scaleErasures loc E rx)
  reedSolomonEncode loc k (reedSolomonErasureDecode loc k Eᶜ
    (fun i => y i / (nodal E loc).eval (loc i)))

/-- On distinct `n`th roots of unity, recover every symbol under the mixed budget
`2 * t + E.card + k ≤ n`. Erased input symbols are unrestricted. -/
theorem bmForneyWithErasures_eq {k : ℕ} (hinj : Function.Injective loc) (hx : ∀ i, loc i ^ n = 1)
    {E : Finset (Fin n)} (budget : 2 * t + E.card + k ≤ n)
    {rx c : Fin n → F} (hc : c ∈ reedSolomon loc k)
    (h : (disagreementsOutside E rx c).card ≤ t) :
    bmForneyWithErasures loc k t E rx = c := by
  have hne (i : Fin n) : loc i ≠ 0 := by
    intro he
    have hpow := hx i
    rw [he, zero_pow (by have := i.isLt; omega)] at hpow
    exact zero_ne_one hpow
  have checks := (mem_reedSolomon_iff_syndromes_of_pow_eq_one hinj hx (Nat.sub_le n k) c)
  rw [Nat.sub_sub_self (by omega : k ≤ n)] at checks
  have hbm := bmForneyDecode_eq_of_hammingDist_le hne hinj
    (isAlternantBCHWord_scaleErasures E (checks.mp hc) (by omega : 2 * t + E.card ≤ n - k))
    ((hammingDist_scaleErasures hinj E rx c).trans_le h)
  have size : k ≤ Eᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  rw [← range_reedSolomonEncode] at hc
  obtain ⟨m, rfl⟩ := hc
  unfold bmForneyWithErasures
  rw [hbm]
  have unscale (i : ↥Eᶜ) :
      scaleErasures loc E (reedSolomonEncode loc k m) i / (nodal E loc).eval (loc i) =
        reedSolomonEncode loc k m i :=
    mul_div_cancel_right₀ _ (scale_ne_zero hinj (mem_compl.mp i.property))
  simp only [unscale]
  rw [reedSolomonErasureDecode_reedSolomonEncode_eq hinj.injOn size]

/-- Restore the known zeros along `sent`, treat the coordinates outside `kept` as
punctures, and allow additional erasures in the transmitted word. The budget counts
only these additional erasures against the redundancy remaining after puncturing. -/
theorem bmForneyWithErasures_eq_of_shorten {k m l : ℕ}
    (hinj : Function.Injective loc) (hx : ∀ i, loc i ^ n = 1)
    (kept : Fin m ↪ Fin n) (sent : Fin l ↪ Fin m)
    {E : Finset (Fin l)} (budget : 2 * t + E.card + k ≤ m)
    {c : Fin n → F} (hc : c ∈ reedSolomon loc k) {x rx : Fin l → F}
    (restore : extend sent x = c ∘ kept) (h : (disagreementsOutside E rx x).card ≤ t) :
    bmForneyWithErasures loc k t ((univ.map kept)ᶜ ∪ E.map (sent.trans kept))
      (extend kept (extend sent rx)) = c := by
  apply bmForneyWithErasures_eq hinj hx _ hc
  · refine le_trans (card_le_card (t := (disagreementsOutside E rx x).map
      (sent.trans kept)) ?_) (by rwa [card_map])
    intro i hi
    obtain ⟨_, hE, hne⟩ := mem_filter.mp hi
    have hkeep := not_not.mp (fun ha => hE (mem_union_left _ (mem_compl.mpr ha)))
    obtain ⟨j, _, rfl⟩ := mem_map.mp hkeep
    rw [extend_emb, ← Function.comp_apply (f := c) (g := kept), ← restore] at hne
    by_cases hs : ∃ a, sent a = j
    · obtain ⟨a, rfl⟩ := hs
      rw [extend_emb, extend_emb] at hne
      exact mem_map.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, fun ha =>
        hE (mem_union_right _ (mem_map.mpr ⟨a, ha, rfl⟩)), hne⟩, rfl⟩
    · rw [extend_of_notMem sent rx (not_exists.mp hs), extend_of_notMem sent x
        (not_exists.mp hs)] at hne
      exact False.elim (hne rfl)
  · have bound := card_union_le (univ.map kept)ᶜ (E.map (sent.trans kept))
    rw [card_compl, card_map, card_map, card_univ, Fintype.card_fin, Fintype.card_fin] at bound
    have hmn : m ≤ n := by simpa using Fintype.card_le_of_embedding kept
    omega

end Cslib.Code
