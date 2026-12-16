/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ErasureBerlekampMassey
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

Initializing both register polynomials with the erasure locator gives
the combined locator directly. Forney correction then recovers the full word using
only consecutive checks, without interpolation.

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

/-- Scaling removes precisely the marked positions from the disagreement set. -/
theorem support_scaleErasures (hinj : Function.Injective loc) (E : Finset (Fin n))
    (w c : Fin n → F) :
    (univ.filter fun i => (scaleErasures loc E w - scaleErasures loc E c) i ≠ 0) =
      disagreementsOutside E w c := by
  refine filter_congr fun i _ => ?_
  rw [Pi.sub_apply, sub_ne_zero]
  by_cases hi : i ∈ E
  · simp [scaleErasures, eval_nodal_at_node hi, hi]
  simp [scaleErasures, hi, mul_left_inj' (scale_ne_zero hinj hi)]

/-- The distance of the scaled words counts precisely the disagreements outside the erasures. -/
theorem hammingDist_scaleErasures (hinj : Function.Injective loc) (E : Finset (Fin n))
    (w c : Fin n → F) :
    hammingDist (scaleErasures loc E w) (scaleErasures loc E c) =
      (disagreementsOutside E w c).card := by
  simpa only [hammingDist, Pi.sub_apply, sub_ne_zero] using
    congrArg Finset.card (support_scaleErasures hinj E w c)

omit [DecidableEq F] in
private theorem discrepancy_zero_of_cover {S : F[X]} {w c : Fin n → F}
    (hS : ∀ k < r, S.coeff k = ∑ i, w i * loc i ^ (b + k))
    (hc : ∀ k < r, ∑ i, c i * loc i ^ (b + k) = 0)
    (U : Finset (Fin n)) (cover : ∀ i, w i ≠ c i → i ∈ U)
    {k : ℕ} (lo : U.card ≤ k) (hi : k < r) : (bchLocatorOn loc U * S).coeff k = 0 := by
  classical
  have eq : scaleErasures loc U w = scaleErasures loc U c := by
    funext i
    by_cases he : w i = c i
    · rw [scaleErasures, scaleErasures, he]
    simp [scaleErasures, eval_nodal_at_node (cover i he)]
  have hz (j : ℕ) (hj : j < r) : (0 : F[X]).coeff j = ∑ i, c i * loc i ^ (b + j) := by
    rw [coeff_zero, hc j hj]
  rw [← Nat.add_sub_of_le lo, coeff_locator_mul_syndrome hS U _ (by omega), eq,
    ← coeff_locator_mul_syndrome hz U _ (by omega), mul_zero, coeff_zero]

/-- Starting with the known erasures and consuming every remaining check gives the
locator of their union with the unknown errors. This includes erased positions with
zero error magnitude and permits any surplus of checks, odd or even. -/
theorem erasureBM_eq_locator (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    {w c : Fin n → F} {S : F[X]} (E : Finset (Fin n))
    (hS : ∀ k < r, S.coeff k = ∑ i, w i * loc i ^ (b + k))
    (hc : ∀ k < r, ∑ i, c i * loc i ^ (b + k) = 0)
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ r) :
    let U := E ∪ disagreementsOutside E w c
    let st := ErasureBMState.run (bchLocatorOn loc E) E.card S (r - E.card)
    st.len = U.card ∧ st.locator = bchLocatorOn loc U := by
  let D := disagreementsOutside E w c
  let U := E ∪ D
  let run := ErasureBMState.run (bchLocatorOn loc E) E.card S
  have disj := disjoint_disagreementsOutside E w c
  have hcard : U.card = E.card + D.card := card_union_of_disjoint disj
  change 2 * D.card + E.card ≤ r at budget
  suffices ∀ m, 2 * D.card ≤ m → m ≤ r - E.card →
      (run m).len = U.card ∧ (run m).locator = bchLocatorOn loc U from
    this _ (by omega) le_rfl
  intro m hmin
  induction m, hmin using Nat.le_induction with
  | base =>
    intro _
    let e := scaleErasures loc E w - scaleErasures loc E c
    let syn := fun j => (bchLocatorOn loc E * S).coeff (E.card + j)
    have he : cyclicWordWeight e = D.card := congrArg Finset.card (support_scaleErasures hinj E w c)
    have hs := isAlternantBCHWord_scaleErasures E hc budget
    obtain ⟨hlen, hconn, _⟩ := berlekampMassey_eq_locator_evaluator loc hne hinj b D.card
      hs he.le (syn := syn) (fun j hj => by
        unfold e syn
        rw [add_sub_cancel, coeff_locator_mul_syndrome hS E j (by omega)])
    have hpoly : (berlekampMasseyLFSR syn (2 * D.card)).connectionPoly = bchLocatorOn loc D := by
      ext j
      rw [LFSRConfig.coeff_connectionPoly, hconn, bchErrorLocator,
        show (univ.filter fun i => e i ≠ 0) = D from support_scaleErasures hinj E w c]
    unfold run
    rw [ErasureBMState.run_eq]
    change E.card + (berlekampMasseyLFSR syn _).len = U.card ∧
      bchLocatorOn loc E * (berlekampMasseyLFSR syn _).connectionPoly = bchLocatorOn loc U
    rw [hlen, he, hcard, hpoly, bchLocatorOn, bchLocatorOn, bchLocatorOn, prod_union disj]
    exact ⟨rfl, rfl⟩
  | succ m hm ih =>
    intro h
    obtain ⟨hlen, hloc⟩ := ih (by omega)
    have hz := discrepancy_zero_of_cover hS hc U (mem_union_disagreementsOutside_of_ne E)
      (k := E.card + m) (by omega) (by omega)
    change (ErasureBMState.step _ _ _ (run m)).len = _ ∧
      (ErasureBMState.step _ _ _ (run m)).locator = _
    simp [ErasureBMState.step, hloc, hz, hlen]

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

/-- Punctures are disjoint from the lifted erasures, so every erased transmitted
coordinate contributes one additional erasure in the full word. -/
theorem card_erasures_shorten {m l : ℕ} (kept : Fin m ↪ Fin n) (sent : Fin l ↪ Fin m)
    (E : Finset (Fin l)) :
    ((univ.map kept)ᶜ ∪ E.map (sent.trans kept)).card = n - m + E.card := by
  have hd : Disjoint (univ.map kept)ᶜ (E.map (sent.trans kept)) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨j, _, rfl⟩ := mem_map.mp hj
    exact mem_compl.mp hi (mem_map.mpr ⟨sent j, mem_univ _, rfl⟩)
  rw [card_union_of_disjoint hd, card_compl, card_map, card_map, card_univ,
    Fintype.card_fin, Fintype.card_fin]

/-- Restoring shortened coordinates and marking punctures as erasures preserves
the exact positions of all non-erased errors, via the transmission embedding. -/
theorem disagreementsOutside_shorten {α : Type*} [Zero α] [DecidableEq α] {m l : ℕ}
    (kept : Fin m ↪ Fin n) (sent : Fin l ↪ Fin m) (E : Finset (Fin l))
    (rx : Fin l → α) {c : Fin n → α} {x : Fin l → α} (restore : extend sent x = c ∘ kept) :
    disagreementsOutside ((univ.map kept)ᶜ ∪ E.map (sent.trans kept))
        (extend kept (extend sent rx)) c =
      (disagreementsOutside E rx x).map (sent.trans kept) := by
  apply Subset.antisymm
  · intro i hi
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
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
    obtain ⟨_, he, hne⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [mem_union, mem_compl, mem_map' (sent.trans kept)]
      exact not_or.mpr ⟨not_not.mpr (mem_map.mpr ⟨sent a, mem_univ _, rfl⟩), he⟩
    · change extend kept _ (kept (sent a)) ≠ c (kept (sent a))
      rw [extend_emb, extend_emb, ← Function.comp_apply (f := c) (g := kept), ← restore, extend_emb]
      exact hne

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
  have hs := card_erasures_shorten kept sent E
  have hd := congrArg Finset.card (disagreementsOutside_shorten kept sent E rx restore)
  rw [card_map] at hd
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_embedding kept
  exact bmForneyWithErasures_eq hinj hx (by omega) hc (hd.trans_le h)

/-- Mixed decoding by the erasure-initialized recurrence on the original syndromes,
reciprocal root search, and Forney correction. The decoder consumes all `r` checks and
does not need an estimate of the number of unknown errors. -/
@[expose] noncomputable def erasureBMDecode (loc : Fin n → F) (b r : ℕ)
    (E : Finset (Fin n)) (w : Fin n → F) : Fin n → F :=
  let S := bchSyndromePrefix loc b r w
  let Λ := (ErasureBMState.run (bchLocatorOn loc E) E.card S (r - E.card)).locator
  let Ω := (Λ * S) %ₘ (X ^ r)
  fun i =>
    let x := (loc i)⁻¹
    if Λ.eval x = 0 then
      w i - (-loc i * (loc i ^ b)⁻¹ * Ω.eval x * (Λ.derivative.eval x)⁻¹)
    else w i

/-- Direct recovery with consecutive parity checks. The erasures need not be errors,
and every received value at an erased position is allowed. -/
theorem erasureBMDecode_eq (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    {w c : Fin n → F} {E : Finset (Fin n)}
    (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ r) :
    erasureBMDecode loc b r E w = c := by
  let U := E ∪ disagreementsOutside E w c
  have size : U.card ≤ r := (card_union_le _ _).trans (by omega)
  have hloc := (erasureBM_eq_locator hne hinj E
    (fun _ hj => bchSyndromePrefix_coeff loc b r w hj) hc budget).2
  funext i
  simp only [erasureBMDecode, hloc, bchLocatorOn_eval_inv_eq_zero_iff hne hinj]
  by_cases hi : i ∈ U
  · rw [ite_eq_left hi, ← (forney_formula_of_cover hne hinj hc U
      (mem_union_disagreementsOutside_of_ne E) size hi).2,
      sub_sub_cancel]
  rw [ite_eq_right hi]
  exact not_ne_iff.mp fun h => hi (mem_union_disagreementsOutside_of_ne E i h)

/-- Within the mixed decoding radius a zero syndrome means the entire received
word is correct, including every known erasure. -/
theorem bchSyndromePrefix_eq_zero_iff (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    {w c : Fin n → F} {E : Finset (Fin n)}
    (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ r) :
    bchSyndromePrefix loc b r w = 0 ↔ w = c := by
  constructor
  · intro hz
    rw [← erasureBMDecode_eq hne hinj hc budget]
    funext i
    simp [erasureBMDecode, hz]
  · rintro rfl
    unfold bchSyndromePrefix
    exact sum_eq_zero fun i hi => by rw [hc i (mem_range.mp hi), map_zero]

/-- Direct mixed decoding after restoring shortened zeros and designating punctured
positions as erasures. Only the redundancy remaining after puncturing is available. -/
theorem erasureBMDecode_eq_of_shorten {m l : ℕ}
    (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    (kept : Fin m ↪ Fin n) (sent : Fin l ↪ Fin m) {E : Finset (Fin l)}
    {c : Fin n → F} (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    {x rx : Fin l → F} (restore : extend sent x = c ∘ kept)
    (budget : 2 * (disagreementsOutside E rx x).card + E.card + (n - m) ≤ r) :
    erasureBMDecode loc b r ((univ.map kept)ᶜ ∪ E.map (sent.trans kept))
      (extend kept (extend sent rx)) = c := by
  apply erasureBMDecode_eq hne hinj hc
  have hs := card_erasures_shorten kept sent E
  have hd := congrArg Finset.card (disagreementsOutside_shorten kept sent E rx restore)
  rw [card_map] at hd
  omega

end Cslib.Code
