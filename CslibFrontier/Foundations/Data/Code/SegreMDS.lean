/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.GRSThreshold
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDSSystematic
import CslibFrontier.Foundations.Data.Matrix.ExtendedCauchy

/-!
# Segre's theorem for three-dimensional MDS codes

Over a field with an odd number `q` of elements, every MDS code of length `q + 1` and dimension `3`
is an extended GRS code. In geometric terms, a set of `q + 1` points of the projective plane with no
three on a line is a conic. Such a set is a `3 × (q - 2)` matrix `A` with nonsingular square
submatrices, together with the three unit vectors.

Scale the first row of `A` to `1`, and let `(a j, b j)` be the column `j`. Then `a` and `b` each
miss one nonzero value, `a₀` and `b₀`. The lemma on ratios of enumerations finds the unique line
that meets the set only in a given point, in two affine charts. Comparing the two answers gives
`a₀ / a j + b₀ / b j = 1` for every `j`. Hence the matrix of inverses has rank two, and `A` is an
extended Cauchy matrix.

## Main results

* `Cslib.Code.isExtendedCauchy_of_odd`: the theorem for matrices.
* `Cslib.Code.isExtendedGRS_of_finrank_eq_three_of_odd`: the theorem for codes.
* `Cslib.Code.mdsMaxLength_four_of_odd`, `Cslib.Code.mdsMaxLength_card_sub_two_of_odd`: two
  further cases of the MDS conjecture.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §§11.4–11.5, pp. 345–350][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Matrix
open Cslib.Code.MacWilliamsGleason
open Cslib.ForMathlib.Matrix (IsExtendedCauchy)

variable {F : Type*} [Field F]

/-- Two enumerations `α` and `β` of a finite field give points `(α c, β c)`. Suppose that the lines
from the point `s` to the other points, without the point `none`, are distinct. Then the line
through `s` with the direction opposite to that of `none` meets no other point, and every other
line through `s` that is not parallel to an axis meets one. -/
private theorem tangent_unique [Finite F] {κ : Type*} {α β : Option κ → F} (hα : α.Bijective)
    (hβ : β.Bijective) (s : κ)
    (h : ∀ c d : κ, c ≠ s → d ≠ s → (α c - α s) * (β d - β s) = (α d - α s) * (β c - β s) →
      c = d) :
    (∀ c : κ, c ≠ s → (α c - α s) * (β none - β s) + (α none - α s) * (β c - β s) ≠ 0) ∧
      ∀ x y : F, x ≠ 0 → y ≠ 0 → x * (β none - β s) + (α none - α s) * y ≠ 0 →
        ∃ c : κ, c ≠ s ∧ (α c - α s) * y = x * (β c - β s) := by
  have hmk {γ : Option κ → F} (hγ : γ.Bijective) : Function.Bijective
      fun c : {c : Option κ // c ≠ some s} => Units.mk0 (γ c - γ s)
        (sub_ne_zero.mpr (hγ.1.ne c.property)) := by
    refine ⟨fun c d hcd => Subtype.ext (hγ.1 (sub_left_injective (congrArg Units.val hcd))),
      fun u => ?_⟩
    obtain ⟨c, hc⟩ := hγ.2 (u + γ s)
    refine ⟨⟨c, ?_⟩, Units.ext (by simp [hc])⟩
    rintro rfl
    exact u.ne_zero (by simpa using hc.symm)
  let i : {c : Option κ // c ≠ some s} := ⟨none, by simp⟩
  have hi {c : {c : Option κ // c ≠ some s}} (hc : c ∈ ({i}ᶜ : Set _)) :
      ∃ (d : κ) (hd : d ≠ s), c = ⟨some d, by simpa using hd⟩ := by
    obtain ⟨_ | d, hd⟩ := c
    · exact absurd rfl hc
    · exact ⟨d, by simpa using hd, rfl⟩
  have key := image_div_eq_compl (i := i) (hmk hα) (hmk hβ) (by
    intro c hc d hd hcd
    obtain ⟨c, hc', rfl⟩ := hi hc
    obtain ⟨d, hd', rfl⟩ := hi hd
    have hcd := congrArg Units.val hcd
    have h1 : β c - β s ≠ 0 := sub_ne_zero.mpr (hβ.1.ne (by simpa using hc'))
    have h2 : β d - β s ≠ 0 := sub_ne_zero.mpr (hβ.1.ne (by simpa using hd'))
    simp only [Units.val_div_eq_div_val, Units.val_mk0] at hcd
    have := h c d hc' hd' ((div_eq_div_iff h1 h2).mp hcd)
    subst this
    rfl)
  have h0 : β none - β s ≠ 0 := sub_ne_zero.mpr (hβ.1.ne (by simp))
  constructor
  · intro c hc h1
    have h2 : β c - β s ≠ 0 := sub_ne_zero.mpr (hβ.1.ne (by simpa using hc))
    have hmem := Set.mem_image_of_mem (fun j : {c : Option κ // c ≠ some s} =>
      Units.mk0 (α j - α s) (sub_ne_zero.mpr (hα.1.ne j.property)) /
        Units.mk0 (β j - β s) (sub_ne_zero.mpr (hβ.1.ne j.property)))
      (show (⟨some c, by simpa using hc⟩ : {c : Option κ // c ≠ some s}) ∈ ({i}ᶜ : Set _) from
        fun h => by simpa [i] using congrArg Subtype.val h)
    rw [key] at hmem
    refine hmem (Units.ext ?_)
    simp only [Units.val_div_eq_div_val, Units.val_mk0, Units.val_neg, i]
    field_simp
    linear_combination h1
  · intro x y hx hy h1
    have hmem : Units.mk0 x hx / Units.mk0 y hy ∈ ({-(Units.mk0 (α i - α s)
        (sub_ne_zero.mpr (hα.1.ne i.property)) / Units.mk0 (β i - β s)
          (sub_ne_zero.mpr (hβ.1.ne i.property)))}ᶜ : Set Fˣ) := by
      intro h2
      have h2 := congrArg Units.val (Set.mem_singleton_iff.mp h2)
      simp only [Units.val_div_eq_div_val, Units.val_mk0, Units.val_neg, i] at h2
      field_simp at h2
      exact h1 (by linear_combination h2)
    rw [← key] at hmem
    obtain ⟨c, hc, hcx⟩ := hmem
    obtain ⟨c, hc', rfl⟩ := hi hc
    have h2 : β c - β s ≠ 0 := sub_ne_zero.mpr (hβ.1.ne (by simpa using hc'))
    have hcx := congrArg Units.val hcx
    simp only [Units.val_div_eq_div_val, Units.val_mk0] at hcx
    exact ⟨c, hc', (div_eq_div_iff h2 hy).mp hcx⟩

/-- Add a missing nonzero value and the value zero to a list of nonzero elements. -/
private def extendValues {ι : Type*} (a₀ : F) (a : ι → F) : Option (Option ι) → F
  | none => a₀
  | some none => 0
  | some (some j) => a j

private theorem extendValues_bijective [Fintype F] {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι + 2 = Fintype.card F) {a₀ : F} {a : ι → F} (h0 : a₀ ≠ 0)
    (ha0 : ∀ j, a j ≠ 0) (ha : a.Injective) (hmiss : ∀ j, a j ≠ a₀) :
    (extendValues a₀ a).Bijective := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [← hι]⟩
  rintro (_ | _ | i) (_ | _ | j) h
  · rfl
  · exact absurd h h0
  · exact absurd h.symm (hmiss j)
  · exact absurd h.symm h0
  · rfl
  · exact absurd h.symm (ha0 j)
  · exact absurd h (hmiss i)
  · exact absurd h (ha0 i)
  · rw [ha h]

private theorem exists_missing [Fintype F] {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι + 2 = Fintype.card F) (a : ι → F) : ∃ a₀, a₀ ≠ 0 ∧ ∀ j, a j ≠ a₀ := by
  classical
  by_contra! h
  have h1 : (univ : Finset F) ⊆ insert 0 (univ.image a) := fun x _ => by
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨j, hj⟩ := h x hx
      simp [← hj]
  have h2 := (card_le_card h1).trans (card_insert_le _ _)
  have h3 : #(univ.image a) ≤ Fintype.card ι := card_image_le
  rw [card_univ] at h2
  omega

/-- The linear relation between the inverses. It is equation (11.6) of [Roth2006], p. 350, after
division. -/
private theorem missing_div_add_missing_div_eq_one [Fintype F] (h2 : (2 : F) ≠ 0) {ι : Type*}
    [Fintype ι] (hι : Fintype.card ι + 2 = Fintype.card F) {a b : ι → F} (ha0 : ∀ j, a j ≠ 0)
    (hb0 : ∀ j, b j ≠ 0) (ha : a.Injective) (hb : b.Injective)
    (hab : ∀ i j, a i * b j = a j * b i → i = j)
    (hdet : ∀ i j l, i ≠ l → j ≠ l →
      (a i - a l) * (b j - b l) = (a j - a l) * (b i - b l) → i = j)
    {a₀ b₀ : F} (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) (hma : ∀ j, a j ≠ a₀) (hmb : ∀ j, b j ≠ b₀) (l : ι) :
    a₀ / a l + b₀ / b l = 1 := by
  classical
  -- The ratios `a j / b j` miss the value `-a₀ / b₀`.
  have hratio (j : ι) : a j * b₀ + a₀ * b j ≠ 0 := by
    have h := (tangent_unique (extendValues_bijective hι ha₀ ha0 ha hma)
      (extendValues_bijective hι hb₀ hb0 hb hmb) none (by
        rintro (_ | c) (_ | d) hc hd h
        · rfl
        · exact absurd rfl hc
        · exact absurd rfl hd
        · simp only [extendValues, sub_zero] at h
          rw [hab c d h])).1 (some j) (by simp)
    simpa [extendValues] using h
  -- The chart `(a, b)`.
  have T1 := tangent_unique (extendValues_bijective hι ha₀ ha0 ha hma)
    (extendValues_bijective hι hb₀ hb0 hb hmb) (some l) (by
      rintro (_ | c) (_ | d) hc hd h
      · rfl
      · simp only [extendValues] at h
        exact absurd (by rw [hab d l (by linear_combination h)]) hd
      · simp only [extendValues] at h
        exact absurd (by rw [hab c l (by linear_combination -h)]) hc
      · simp only [extendValues] at h
        rw [hdet c d l (by simpa using hc) (by simpa using hd) h])
  -- The chart `(1 / b, a / b)`.
  have T2 := tangent_unique (α := extendValues b₀⁻¹ fun j => (b j)⁻¹)
    (β := extendValues (-(a₀ / b₀)) fun j => a j / b j)
    (extendValues_bijective hι (inv_ne_zero hb₀) (fun j => inv_ne_zero (hb0 j))
      (inv_injective.comp hb)
      fun j h => hmb j (inv_injective h))
    (extendValues_bijective hι (neg_ne_zero.mpr (div_ne_zero ha₀ hb₀))
      (fun j => div_ne_zero (ha0 j) (hb0 j))
      (fun i j h => hab i j (by
        have := (div_eq_div_iff (hb0 i) (hb0 j)).mp h
        linear_combination this))
      fun j h => hratio j (by
        have hj := hb0 j
        field_simp at h
        linear_combination h)) (some l) (by
      have hl := hb0 l
      rintro (_ | c) (_ | d) hc hd h
      · rfl
      · have hd' := hb0 d
        simp only [extendValues] at h
        field_simp at h
        exact absurd (by
          rw [ha (show a d = a l from mul_left_cancel₀ hl (by linear_combination -h))]) hd
      · have hc' := hb0 c
        simp only [extendValues] at h
        field_simp at h
        exact absurd (by
          rw [ha (show a c = a l from mul_left_cancel₀ hl (by linear_combination h))]) hc
      · have hc' := hb0 c
        have hd' := hb0 d
        simp only [extendValues] at h
        field_simp at h
        rw [hdet c d l (by simpa using hc) (by simpa using hd)
          (mul_left_cancel₀ hl (by linear_combination h))])
  have hal := ha0 l
  have hbl := hb0 l
  have hx : (a l - a₀) * b l - 2 * a l * b₀ ≠ 0 := by
    have h := T2.1 none (by simp)
    simp only [extendValues] at h
    intro h0
    refine h ?_
    field_simp
    linear_combination -h0
  have hy : b l * (b l - b₀) ≠ 0 := mul_ne_zero hbl (sub_ne_zero.mpr (hmb l))
  by_contra hne
  obtain ⟨c, hc, h⟩ := T1.2 _ _ hx hy (by
    simp only [extendValues]
    intro h0
    refine hne ?_
    have h3 : 2 * (b l - b₀) * (a₀ * b l + b₀ * a l - a l * b l) = 0 := by linear_combination h0
    have h4 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero h2 (sub_ne_zero.mpr (hmb l)))
    field_simp
    linear_combination h4)
  obtain _ | c := c
  · simp only [extendValues] at h
    exact hratio l (mul_left_cancel₀ hbl (by linear_combination -h))
  · have hbc := hb0 c
    have h5 := T2.1 (some c) hc
    simp only [extendValues] at h h5
    refine h5 ?_
    field_simp
    linear_combination h

/-- **Segre's theorem for matrices.** Over a field with an odd number `q ≥ 5` of elements, every
`3 × (q - 2)` matrix with nonsingular square submatrices is an extended Cauchy matrix. -/
theorem isExtendedCauchy_of_odd [Fintype F] (hq : Odd (Fintype.card F)) (hq5 : 5 ≤ Fintype.card F)
    {r : ℕ} (hr : r + 2 = Fintype.card F) {A : Matrix (Fin 3) (Fin r) F}
    (hA : A.IsTotallyRegular) : IsExtendedCauchy A := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero fun h => by
    have := FiniteField.even_card_of_char_two h
    have := Nat.odd_iff.mp hq
    omega
  have hA0 (i j) := hA.apply_ne_zero i j
  -- A vanishing minor of order two is on one column.
  have hminor {i i' : Fin 3} (hi : i ≠ i') {c d : Fin r} (h : A i c * A i' d = A i d * A i' c) :
      c = d := by
    by_contra hcd
    refine hA 2 ![i, i'] ![c, d] ?_ ?_ ?_
    · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [Ne.symm hi]
    · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [Ne.symm hcd]
    · rw [Matrix.det_fin_two]
      simpa using sub_eq_zero.mpr h
  let a (j : Fin r) : F := A 1 j / A 0 j
  let b (j : Fin r) : F := A 2 j / A 0 j
  have hι : Fintype.card (Fin r) + 2 = Fintype.card F := by simpa using hr
  obtain ⟨a₀, ha₀, hma⟩ := exists_missing hι a
  obtain ⟨b₀, hb₀, hmb⟩ := exists_missing hι b
  have hrel := missing_div_add_missing_div_eq_one h2 hι (a := a) (b := b)
    (fun j => div_ne_zero (hA0 _ _) (hA0 _ _)) (fun j => div_ne_zero (hA0 _ _) (hA0 _ _))
    (fun c d h => hminor (i := 1) (i' := 0) (by decide)
      ((div_eq_div_iff (hA0 _ _) (hA0 _ _)).mp h))
    (fun c d h => hminor (i := 2) (i' := 0) (by decide)
      ((div_eq_div_iff (hA0 _ _) (hA0 _ _)).mp h))
    (fun c d h => hminor (i := 1) (i' := 2) (by decide) (by
      have hc := hA0 0 c
      have hd := hA0 0 d
      simp only [a, b] at h
      field_simp at h
      linear_combination h))
    (fun c d l hc hd h => by
      by_contra hcd
      refine hA 3 id ![l, c, d] Function.injective_id ?_ ?_
      · intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all [Ne.symm hc, Ne.symm hd, Ne.symm hcd]
      · have hc := hA0 0 c
        have hd := hA0 0 d
        have hl := hA0 0 l
        simp only [a, b] at h
        field_simp at h
        rw [Matrix.det_fin_three]
        simp only [Matrix.submatrix_apply, id, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        refine mul_left_cancel₀ hl ?_
        linear_combination h)
    ha₀ hb₀ hma hmb
  refine .of_isTotallyRegular hA (by omega) (by omega) fun e f => ?_
  let w : Fin 3 → F := ![-1, a₀, b₀]
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨w ∘ e, fun h => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp e.injective) 0
    simpa [w, hx] using congrFun h x
  · ext j
    have hsum := Equiv.sum_comp
      (Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective))
      fun i => w i * (A i (f j))⁻¹
    have hj := hrel (f j)
    have h0 := hA0 0 (f j)
    have h1 := hA0 1 (f j)
    have h2 := hA0 2 (f j)
    simp only [a, b] at hj
    change ∑ i, w (e i) * (A (e i) (f j))⁻¹ = 0
    refine hsum.trans ?_
    simp only [w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp at hj ⊢
    linear_combination hj

/-- **Segre's theorem for codes**, [Roth2006], Proposition 11.25, p. 347. Over a field with an odd
number `q ≥ 5` of elements, every MDS code of length `q + 1` and dimension three is an extended GRS
code. Its locators are then all the elements of the field and infinity, so it is doubly extended. -/
theorem isExtendedGRS_of_finrank_eq_three_of_odd [DecidableEq F] [Fintype F]
    (hq : Odd (Fintype.card F)) (hq5 : 5 ≤ Fintype.card F) {n : ℕ} (hn : n = Fintype.card F + 1)
    {C : Submodule F (Fin n → F)} (hC : IsMDSCode C) (hk : Module.finrank F C = 3) :
    IsExtendedGRS C := by
  obtain ⟨r, rfl⟩ : ∃ r, n = 3 + (r + 1) := ⟨n - 4, by omega⟩
  obtain ⟨A, hAr, hA⟩ := hC.exists_map_funCongrLeft_eq hk finSumFinEquiv
  rw [← isExtendedGRS_map_funCongrLeft_iff finSumFinEquiv, hA, isExtendedGRS_range_fromCols_one_iff]
  exact isExtendedCauchy_of_odd hq hq5 (by omega) hAr

section MaxLength

variable [Fintype F]

local notation "q" => Fintype.card F

/-- The threshold for dimension three, [Roth2006], Example 11.2, p. 345. -/
theorem grsThreshold_three_le_of_odd (hq : Odd q) (hq5 : 5 ≤ q) : grsThreshold F 3 ≤ q + 1 := by
  classical
  exact grsThreshold_le_of_forall (by omega) (by omega)
    fun C hC hk => isExtendedGRS_of_finrank_eq_three_of_odd hq hq5 rfl hC hk

/-- [Roth2006], Proposition 11.26, p. 350, for `k = 4`. -/
theorem mdsMaxLength_four_of_odd (hq : Odd q) (hq5 : 5 ≤ q) :
    mdsMaxLength F 4 = ((q + 1 : ℕ) : ℕ∞) := by
  have h := grsThreshold_three_le_of_odd hq hq5
  exact mdsMaxLength_eq_of_mem_intervals (K := 3) (J := q - 2) le_rfl h (by omega) (by omega)
    (by omega)

/-- [Roth2006], Proposition 11.26, p. 350, for `k = q - 2`. -/
theorem mdsMaxLength_card_sub_two_of_odd (hq : Odd q) (hq5 : 5 ≤ q) :
    mdsMaxLength F (q - 2) = ((q + 1 : ℕ) : ℕ∞) := by
  have h := grsThreshold_three_le_of_odd hq hq5
  exact mdsMaxLength_eq_of_mem_intervals (K := 3) (J := q - 2) le_rfl h (by omega) (by omega)
    (by omega)

/-- The MDS conjecture holds over the fields with at most five elements and over the field with
seven. Apart from `k = 1`, the dimensions `2, 3, 4, q - 2, q - 1` and those from `q` on are all. -/
theorem mdsConjecture_of_card_le (hq : q ≤ 5 ∨ q = 7) : MDSConjecture F := by
  refine mdsConjecture_iff.mpr ⟨fun k hk hkq => ?_, fun he h5 => ?_⟩
  · have h7 : q = 7 := by omega
    have ho : Odd q := by rw [h7]; decide
    rcases (by omega : k = 4 ∨ k = q - 2) with rfl | rfl
    · exact (mdsMaxLength_four_of_odd ho (by omega)).le
    · exact (mdsMaxLength_card_sub_two_of_odd ho (by omega)).le
  · obtain ⟨m, hm⟩ := he
    omega

end MaxLength

end Cslib.Code
