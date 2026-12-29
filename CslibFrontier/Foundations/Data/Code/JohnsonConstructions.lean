/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Johnson
import CslibFrontier.Foundations.Data.Code.Plotkin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.LinearCombination

/-!
# Codes from columns of a fixed composition

Taking every column of a fixed composition makes the code invariant under
permutation of its rows. The resulting rows have a common Hamming weight,
and pairs of distinct rows have a common Hamming distance.
-/

public section

namespace Cslib.Code

open Finset

/-- Words with a prescribed count of each symbol. As a coordinate type this
indexes the columns in the fixed-composition construction. -/
abbrev CompositionColumn (I A : Type*) [Fintype I] [DecidableEq A] (count : A → ℕ) :=
  {x : I → A // ∀ a, #{i : I | x i = a} = count a}

namespace CompositionColumn

variable {I A : Type*} [Fintype I] [DecidableEq A] {count : A → ℕ}

noncomputable instance [Fintype A] : Fintype (CompositionColumn I A count) :=
  Fintype.ofFinite _

/-- The evaluation of a column at the given row. -/
def row (i : I) (w : CompositionColumn I A count) : A := w.val i

/-- The multiplicity of a letter across all the entries of a column. -/
theorem card_filter_row (w : CompositionColumn I A count) (a : A) :
    #{i : I | row i w = a} = count a := w.property a

/-- Permuting the rows preserves the composition of each column. -/
def perm (e : Equiv.Perm I) : Equiv.Perm (CompositionColumn I A count) where
  toFun w := ⟨fun i => row (e i) w, fun a =>
    (card_equiv (t := univ.filter fun i => row i w = a) e fun i => by
      simp only [mem_filter, mem_univ, true_and]).trans (card_filter_row w a)⟩
  invFun w := ⟨fun i => row (e.symm i) w, fun a =>
    (card_equiv (t := univ.filter fun i => row i w = a) e.symm fun i => by
      simp only [mem_filter, mem_univ, true_and]).trans (card_filter_row w a)⟩
  left_inv w := Subtype.ext (funext fun i => by simp only [row, Equiv.apply_symm_apply])
  right_inv w := Subtype.ext (funext fun i => by simp only [row, Equiv.symm_apply_apply])

/-- Column permutations are induced by row permutations. -/
theorem row_perm (e : Equiv.Perm I) (i : I) (w : CompositionColumn I A count) :
    row i (perm e w) = row (e i) w := by rfl

omit [Fintype I] in
private theorem exists_perm_two {i j k l : I} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ e : Equiv.Perm I, e i = k ∧ e j = l := by
  classical
  let p := Equiv.swap i k
  have hi : p i = k := Equiv.swap_apply_left _ _
  have hj : k ≠ p j := fun h => hij (p.injective (hi.trans h))
  refine ⟨p.trans (Equiv.swap (p j) l), ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (p j) l (p i) = k
  rw [hi, Equiv.swap_apply_of_ne_of_ne hj hkl]

/-- Rows have a common Hamming weight by symmetry of the column ensemble. -/
theorem hammingNorm_row_eq [Zero A] [Fintype A] (i j : I) :
    hammingNorm (row (count := count) i) = hammingNorm (row (count := count) j) := by
  classical
  rw [hammingNorm, hammingNorm]
  refine card_equiv (perm (Equiv.swap i j)) fun w => ?_
  simp only [mem_filter, mem_univ, true_and, row_perm, Equiv.swap_apply_right]

/-- Any two pairs of distinct rows have equal Hamming distance. -/
theorem hammingDist_row_eq [Fintype A] {i j k l : I} (hij : i ≠ j) (hkl : k ≠ l) :
    hammingDist (row (count := count) i) (row (count := count) j) =
      hammingDist (row (count := count) k) (row (count := count) l) := by
  classical
  obtain ⟨e, hi, hj⟩ := exists_perm_two hkl hij
  rw [hammingDist, hammingDist]
  refine card_equiv (perm e) fun w => ?_
  simp only [mem_filter, mem_univ, true_and, row_perm, hi, hj]

/-- Every histogram with the correct total has a realizing column. -/
theorem nonempty_of_sum_eq_card [Fintype A] (h : ∑ a, count a = Fintype.card I) :
    Nonempty (CompositionColumn I A count) := by
  classical
  let e : I ≃ (a : A) × Fin (count a) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sigma]; simpa using h.symm)
  refine ⟨⟨fun i => (e i).1, fun a => ?_⟩⟩
  calc
    _ = #({x : (a : A) × Fin (count a) | x.1 = a} : Finset _) :=
      card_equiv e fun i => by simp only [mem_filter, mem_univ, true_and]
    _ = #(({a} : Finset A).sigma fun a => (univ : Finset (Fin (count a)))) := by
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_sigma, mem_singleton, and_true]
    _ = _ := by rw [card_sigma, sum_singleton, card_univ, Fintype.card_fin]

/-- If two letters occur in the prescribed composition, distinct rows are distinct
codewords. Row permutation sends the chosen pair to two coordinates showing
different symbols in a realizing column. -/
theorem row_injective [Fintype A] (h : ∑ a, count a = Fintype.card I)
    {a b : A} (hab : a ≠ b) (ha : 0 < count a) (hb : 0 < count b) :
    Function.Injective (row (I := I) (count := count)) := by
  classical
  obtain ⟨w⟩ := nonempty_of_sum_eq_card h
  obtain ⟨k, hk⟩ := card_pos.mp ((card_filter_row w a).symm ▸ ha)
  obtain ⟨l, hl⟩ := card_pos.mp ((card_filter_row w b).symm ▸ hb)
  have hkl : k ≠ l := fun e =>
    hab ((mem_filter.mp hk).2.symm.trans (e.symm ▸ (mem_filter.mp hl).2))
  intro i j hij
  by_contra! hn
  obtain ⟨e, hi, hj⟩ := exists_perm_two hn hkl
  apply hab
  have hpoint := congrFun hij (perm e w)
  rw [row_perm, row_perm, hi, hj, (mem_filter.mp hk).2, (mem_filter.mp hl).2] at hpoint
  exact hpoint

/-- Row weights count all nonzero entries in the array by columns. -/
theorem card_mul_hammingNorm_row [Fintype A] [Zero A] (i : I) :
    Fintype.card I * hammingNorm (row (count := count) i) =
      Fintype.card (CompositionColumn I A count) * ∑ a ∈ univ.erase 0, count a := by
  classical
  have hw (w : CompositionColumn I A count) :
      #{j : I | row j w ≠ 0} = ∑ a ∈ univ.erase 0, count a := by
    simpa only [card_filter_row, mem_erase, mem_univ, and_true] using
      (sum_card_fiberwise_eq_card_filter univ (univ.erase 0) (fun j => row j w)).symm
  calc
    _ = ∑ j : I, hammingNorm (row (count := count) j) := by
      rw [sum_congr rfl fun j _ => hammingNorm_row_eq j i, sum_const, card_univ, smul_eq_mul]
    _ = ∑ w : CompositionColumn I A count, #{j : I | row j w ≠ 0} := by
      simp only [hammingNorm, card_filter]
      exact sum_comm
    _ = _ := by rw [sum_congr rfl (fun w _ => hw w), sum_const, card_univ, smul_eq_mul]

/-- The common distance of distinct rows follows from counting disagreements
in every column. The equation is cleared of denominators. -/
theorem card_mul_pred_mul_hammingDist_row [Fintype A] {i j : I} (hij : i ≠ j) :
    Fintype.card I * (Fintype.card I - 1) *
      hammingDist (row (count := count) i) (row j) =
      Fintype.card (CompositionColumn I A count) * (Fintype.card I ^ 2 - ∑ a, count a ^ 2) := by
  classical
  have hrow (u : I) :
      ∑ v : I, hammingDist (row (count := count) u) (row v) =
        (Fintype.card I - 1) * hammingDist (row (count := count) i) (row j) := by
    rw [← sum_erase_add _ _ (mem_univ u), hammingDist_self, add_zero,
      sum_congr rfl (fun v hv => hammingDist_row_eq (ne_of_mem_erase hv).symm hij),
      sum_const, card_erase_of_mem (mem_univ u), card_univ, smul_eq_mul]
  have hcolumn (w : CompositionColumn I A count) :
      (∑ u : I, ∑ v : I, if row u w ≠ row v w then 1 else 0) =
        Fintype.card I ^ 2 - ∑ a, count a ^ 2 := by
    have hcomp (u : I) :
        (∑ v : I, if row u w ≠ row v w then 1 else 0) +
          (∑ v : I, if row u w = row v w then 1 else 0) = Fintype.card I := by
      rw [← sum_add_distrib, sum_congr rfl (g := fun _ => 1) (fun v _ => by
        by_cases h : row u w = row v w <;> simp [h]), sum_const, card_univ, smul_eq_mul, mul_one]
    have htotal := sum_congr rfl (fun u (_ : u ∈ (univ : Finset I)) => hcomp u)
    rw [sum_add_distrib, sum_sum_ite_eq_sum_card_filter_sq univ (fun i => row i w),
      sum_const, card_univ, smul_eq_mul, ← sq] at htotal
    simp only [card_filter_row] at htotal
    omega
  calc
    _ = ∑ u : I, ∑ v : I, hammingDist (row (count := count) u) (row v) := by
      rw [sum_congr rfl (fun u _ => hrow u), sum_const, card_univ, smul_eq_mul, mul_assoc]
    _ = ∑ w : CompositionColumn I A count, ∑ u : I, ∑ v : I,
        if row u w ≠ row v w then 1 else 0 := by
      simp only [hammingDist, card_filter]
      rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
    _ = _ := by rw [sum_congr rfl (fun w _ => hcolumn w), sum_const, card_univ, smul_eq_mul]

end CompositionColumn

open scoped BigOperators

/-- The histogram that assigns the same positive count to each nonzero
letter and fills the remaining positions with zeros. -/
def balancedComposition (A : Type*) [Fintype A] [Zero A] [DecidableEq A]
    (M r : ℕ) (a : A) : ℕ :=
  if a = 0 then M - (Fintype.card A - 1) * r else r

/-- Roth's balanced-column code attains the Johnson bound. Its coordinate
type exhausts the prescribed columns, one per word of the composition.
The two cleared double counts specialize to the usual relative distance
form of the Johnson equality. [Roth2006], Problem 4.25, pp. 128–129. -/
theorem balancedComposition_attains_johnson (A : Type*) [Fintype A] [Zero A] [DecidableEq A]
    {M r : ℕ} (hq : 2 ≤ Fintype.card A) (hr : 0 < r)
    (hm : Fintype.card A * r ≤ M) :
    let b := balancedComposition A M r
    let n := Fintype.card (CompositionColumn (Fin M) A b)
    Function.Injective (CompositionColumn.row (I := Fin M) (count := b)) ∧
      0 < n ∧ ∃ e d : ℕ,
        (∀ i : Fin M, hammingNorm (CompositionColumn.row (count := b) i) = e) ∧
        (∀ i j : Fin M, i ≠ j →
          hammingDist (CompositionColumn.row (count := b) i)
            (CompositionColumn.row (count := b) j) = d) ∧
        (e : ℝ) / n = ((Fintype.card A - 1 : ℝ) * r) / M ∧
        0 < (e : ℝ) / n ∧ (e : ℝ) / n ≤ (Fintype.card A - 1 : ℝ) / Fintype.card A ∧
        (d : ℝ) / n * (1 - 1 / M) = 2 * (e / (n : ℝ)) -
          (Fintype.card A : ℝ) / (Fintype.card A - 1) * (e / (n : ℝ)) ^ 2 := by
  classical
  let b := balancedComposition A M r
  let Z := M - (Fintype.card A - 1) * r
  let Q := Fintype.card A - 1
  let S := Q * r
  let n := Fintype.card (CompositionColumn (Fin M) A b)
  have hM : 2 ≤ M := hq.trans ((Nat.le_mul_of_pos_right _ hr).trans hm)
  have hQ : 0 < Q := by dsimp [Q]; omega
  have hRS : S + r ≤ M := by
    dsimp [S, Q]
    calc
      _ = (Fintype.card A - 1 + 1) * r := by rw [add_mul, one_mul]
      _ ≤ M := by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card A)] using hm
  have hSZ : S + Z = M := Nat.add_sub_of_le (by omega : S ≤ M)
  have hZ : 0 < Z := by omega
  have hb0 : b 0 = Z := ite_eq_left rfl
  have hbr (a : A) (ha : a ≠ 0) : b a = r := ite_eq_right ha
  have hsc : ∑ a ∈ (univ : Finset A).erase 0, b a = S := by
    rw [sum_congr rfl (g := fun _ => r) (fun a ha => hbr a (ne_of_mem_erase ha)),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]
  have htotal : ∑ a, b a = Fintype.card (Fin M) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : A)), hb0, hsc, Fintype.card_fin]
    exact (add_comm _ _).trans hSZ
  have hsq : ∑ a, b a ^ 2 = Z ^ 2 + Q * r ^ 2 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : A)), hb0,
      sum_congr rfl (g := fun _ => r ^ 2) (fun a ha => congrArg (· ^ 2)
        (hbr a (ne_of_mem_erase ha))), sum_const, card_erase_of_mem (mem_univ _),
      card_univ, smul_eq_mul]
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hq
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hrow : Function.Injective (CompositionColumn.row (I := Fin M) (count := b)) :=
    CompositionColumn.row_injective htotal ha.symm (hb0.symm ▸ hZ) ((hbr a ha).symm ▸ hr)
  have : Nonempty (CompositionColumn (Fin M) A b) :=
    CompositionColumn.nonempty_of_sum_eq_card htotal
  have hn : 0 < n := Fintype.card_pos
  let i : Fin M := ⟨0, by omega⟩
  let j : Fin M := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; cases Fin.ext_iff.mp h
  let e := hammingNorm (CompositionColumn.row (count := b) i)
  let d := hammingDist (CompositionColumn.row (count := b) i) (CompositionColumn.row j)
  have hW := CompositionColumn.card_mul_hammingNorm_row (count := b) i
  have hD := CompositionColumn.card_mul_pred_mul_hammingDist_row (count := b) hij
  rw [Fintype.card_fin, hsc] at hW
  rw [Fintype.card_fin, hsq] at hD
  change M * e = n * S at hW
  change M * (M - 1) * d = n * (M ^ 2 - (Z ^ 2 + Q * r ^ 2)) at hD
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hSc : (S : ℝ) = (Q : ℝ) * r := Nat.cast_mul _ _
  have hQc : (Q : ℝ) = (Fintype.card A : ℝ) - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ Fintype.card A))
  have hW' : (M : ℝ) * e = (n : ℝ) * S := by exact_mod_cast hW
  have hWe : (e : ℝ) / n = (S : ℝ) / M := by
    rw [div_eq_div_iff hn'.ne' hM'.ne', mul_comm (e : ℝ), mul_comm (S : ℝ)]
    exact hW'
  have hθ : (e : ℝ) / n = ((Fintype.card A - 1 : ℝ) * r) / M := by
    rwa [hSc, hQc] at hWe
  have hθ₀ : 0 < (e : ℝ) / n := by
    rw [hWe, hSc]
    exact div_pos (mul_pos hQ' (Nat.cast_pos.mpr hr)) hM'
  have hθle : (e : ℝ) / n ≤ (Fintype.card A - 1 : ℝ) / Fintype.card A := by
    have hq' : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmr : (Fintype.card A : ℝ) * r ≤ M := by exact_mod_cast hm
    rw [hθ, ← hQc, div_le_div_iff₀ hM' hq']
    nlinarith [mul_le_mul_of_nonneg_left hmr hQ'.le]
  refine ⟨hrow, hn, e, d, fun u => CompositionColumn.hammingNorm_row_eq u i,
    fun u v huv => CompositionColumn.hammingDist_row_eq huv hij, hθ, hθ₀, hθle, ?_⟩
  have hqrr : Q * r ^ 2 ≤ S ^ 2 := by
    rw [show S = Q * r from rfl, mul_pow]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hS' : Z ^ 2 + Q * r ^ 2 ≤ M ^ 2 := by nlinarith
  have hD' : (M : ℝ) * (M - 1) * d = n * (M ^ 2 - (Z ^ 2 + Q * r ^ 2)) := by
    have hh := congrArg (fun a : ℕ => (a : ℝ)) hD
    push_cast [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub hS'] at hh
    exact hh
  have hSZ' : (S : ℝ) + Z = M := by exact_mod_cast hSZ
  have hnD : (d : ℝ) / n * (1 - 1 / M) =
      ((M : ℝ) ^ 2 - ((Z : ℝ) ^ 2 + Q * r ^ 2)) / M ^ 2 := by
    field_simp [hM'.ne', hn'.ne']
    linear_combination hD'
  rw [hWe, hnD, ← hQc, hSc]
  have hqreal : (Fintype.card A : ℝ) = (Q : ℝ) + 1 := by linarith
  rw [hqreal, ← hSZ', hSc]
  have hnz : (Q : ℝ) * r + Z ≠ 0 := by simpa only [← hSc, hSZ'] using hM'.ne'
  field_simp [hnz, hQ'.ne']
  ring

end Cslib.Code
