/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TrellisLinearDistance
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Wyner–Ash codes

A Wyner–Ash code is a convolutional code with one check symbol in each block. Its generator matrix
is the identity with one more column of the entries `1 + X * g i`, for distinct nonzero polynomials
`g i`. The free distance is three if the constant `1` is among the `g i`.

## Main definitions

* `Cslib.Code.wynerAsh`: the generator matrix.

## Main results

* `Cslib.Code.freeDist_wynerAsh`: the free distance.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 14.22, p. 512][Roth2006]
-/

public section

open Polynomial Matrix

namespace Cslib.Code

variable {F : Type*} [Field F] {k : ℕ}

/-- The identity matrix with one more column of entries `1 + X * g i`, [Roth2006], Problem 14.22,
p. 512. -/
@[expose] noncomputable def wynerAsh (g : Fin k → F[X]) : Matrix (Fin k) (Fin (k + 1)) F[X] :=
  Matrix.of fun i => Fin.snoc (Pi.single i 1) (1 + X * g i)

section

variable (g : Fin k → F[X]) {u : ℕ → Fin k → F} {c : ℕ → Fin (k + 1) → F}
  (h : LinearStateMachine.series c =
    LinearStateMachine.series u ᵥ* (wynerAsh g).map coeToPowerSeries.ringHom)

include h

private theorem apply_castSucc (t : ℕ) (i : Fin k) : c t i.castSucc = u t i := by
  rw [← LinearStateMachine.coeff_series c, h, ← LinearStateMachine.coeff_series u]
  congr 1
  simp only [vecMul, dotProduct, map_apply, wynerAsh, of_apply, Fin.snoc_castSucc]
  rw [Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj.symm, map_zero, mul_zero],
    Pi.single_eq_same, map_one, mul_one]

private theorem apply_last (t : ℕ) : c t (Fin.last k) =
    PowerSeries.coeff t (∑ i, LinearStateMachine.series u i * ((1 + X * g i : F[X]) :
      PowerSeries F)) := by
  rw [← LinearStateMachine.coeff_series c, h]
  simp only [vecMul, dotProduct, map_apply, wynerAsh, of_apply, Fin.snoc_last,
    coeToPowerSeries.ringHom_apply]

/-- At the time `r` of the first nonzero input symbols, the check symbol is their sum. -/
private theorem last_eq_sum {r : ℕ} (hr : ∀ t < r, u t = 0) :
    c r (Fin.last k) = ∑ i, u r i := by
  rw [apply_last g h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (r, 0)]
  · simp [LinearStateMachine.coeff_series]
  · rintro ⟨a, b⟩ hab hne
    have hab := Finset.mem_antidiagonal.mp hab
    have ha : a < r := by
      refine lt_of_le_of_ne (by omega) fun ha => hne (Prod.ext ha ?_)
      change a + b = r at hab
      change b = 0
      omega
    rw [LinearStateMachine.coeff_series, hr a ha, Pi.zero_apply, zero_mul]
  · intro h0
    exact absurd (Finset.mem_antidiagonal.mpr (add_zero r)) h0

/-- If all input symbols are at time `r`, the check symbols after that time are coefficients of a
combination of the polynomials `g i`. -/
private theorem last_add {r : ℕ} (hr : ∀ t ≠ r, u t = 0) (t : ℕ) :
    c (r + 1 + t) (Fin.last k) = ∑ i, u r i * (g i).coeff t := by
  rw [apply_last g h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (r, t + 1)]
  · simp [LinearStateMachine.coeff_series]
  · rintro ⟨a, b⟩ hab hne
    have hab : a + b = r + 1 + t := Finset.mem_antidiagonal.mp hab
    have ha : a ≠ r := fun ha => hne (Prod.ext ha (by change b = t + 1; omega))
    rw [LinearStateMachine.coeff_series, hr a ha, Pi.zero_apply, zero_mul]
  · intro h0
    exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h0

private theorem three_le (hg : Function.Injective g) (hg₀ : ∀ i, g i ≠ 0) (hc : c ≠ 0) :
    3 ≤ LinearStateMachine.streamWeight c := by
  have hu : ∃ t, u t ≠ 0 := by
    by_contra! hu
    refine hc (LinearStateMachine.series_injective ?_)
    have : u = 0 := funext hu
    rw [h, this, show LinearStateMachine.series (0 : ℕ → Fin k → F) = 0 by
      funext i; exact PowerSeries.ext fun t => by simp, zero_vecMul]
    funext i
    exact PowerSeries.ext fun t => by simp
  classical
  let r := Nat.find hu
  have hr : ∀ t < r, u t = 0 := fun t ht => not_ne_iff.mp (Nat.find_min hu ht)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (Nat.find_spec hu)
  change u r i ≠ 0 at hi
  have three {p₁ p₂ p₃ : ℕ × Fin (k + 1)} (h₁ : c p₁.1 p₁.2 ≠ 0) (h₂ : c p₂.1 p₂.2 ≠ 0)
      (h₃ : c p₃.1 p₃.2 ≠ 0) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
      3 ≤ LinearStateMachine.streamWeight c := by
    rw [← Set.encard_eq_three.mpr ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, rfl⟩]
    refine Set.encard_le_encard ?_
    rintro p (rfl | rfl | rfl)
    exacts [h₁, h₂, h₃]
  have hi' : c r i.castSucc ≠ 0 := (apply_castSucc g h r i).trans_ne hi
  have hl (j : Fin k) : j.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last j).ne
  by_cases hex : ∃ s j, (s, j) ≠ (r, i) ∧ u s j ≠ 0
  · obtain ⟨s, j, hsj, hj⟩ := hex
    have hj' : c s j.castSucc ≠ 0 := (apply_castSucc g h s j).trans_ne hj
    have hne : (r, i.castSucc) ≠ (s, j.castSucc) := by
      intro e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      exact hsj (Prod.ext e₁.symm (Fin.castSucc_injective k e₂).symm)
    by_cases hlast : ∃ t, c t (Fin.last k) ≠ 0
    · obtain ⟨t, ht⟩ := hlast
      exact three (p₁ := (r, i.castSucc)) (p₂ := (s, j.castSucc)) (p₃ := (t, Fin.last k)) hi' hj' ht
        hne (fun e => hl i (Prod.mk.inj e).2) fun e => hl j (Prod.mk.inj e).2
    push Not at hlast
    by_cases hthird : ∃ t l, (t, l) ≠ (r, i) ∧ (t, l) ≠ (s, j) ∧ u t l ≠ 0
    · obtain ⟨t, l, h₁, h₂, htl⟩ := hthird
      refine three (p₁ := (r, i.castSucc)) (p₂ := (s, j.castSucc)) (p₃ := (t, l.castSucc)) hi' hj'
        ((apply_castSucc g h t l).trans_ne htl) hne ?_ ?_
      · intro e
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
        exact h₁ (Prod.ext e₁.symm (Fin.castSucc_injective k e₂).symm)
      · intro e
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
        exact h₂ (Prod.ext e₁.symm (Fin.castSucc_injective k e₂).symm)
    push Not at hthird
    exfalso
    have hsum := (last_eq_sum g h hr).symm.trans (hlast r)
    by_cases hsr : s = r
    · subst hsr
      have hji : j ≠ i := fun e => hsj (by rw [e])
      have pair (f : Fin k → F) : ∑ l, u r l * f l = u r i * f i + u r j * f j := by
        refine Fintype.sum_eq_add i j hji.symm fun l hl => ?_
        rw [hthird r l (fun e => hl.1 (Prod.mk.inj e).2) (fun e => hl.2 (Prod.mk.inj e).2),
          zero_mul]
      have h₁ : u r i + u r j = 0 := by simpa using (pair 1).symm.trans (by simpa using hsum)
      refine hji (hg (AddMonoidAlgebra.ext (Finsupp.ext fun t => ?_))).symm
      have hz : ∀ t ≠ r, u t = 0 := fun t ht => funext fun l =>
        hthird t l (fun e => ht (Prod.mk.inj e).1) (fun e => ht (Prod.mk.inj e).1)
      have h₂ := (pair fun l => (g l).coeff t).symm.trans
        ((last_add g h hz t).symm.trans (hlast _))
      rw [eq_neg_of_add_eq_zero_right h₁, neg_mul, ← sub_eq_add_neg, ← mul_sub] at h₂
      exact sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hi)
    · refine hi ?_
      rwa [Fintype.sum_eq_single i fun l hl => hthird r l (fun e => hl (Prod.mk.inj e).2)
        (fun e => hsr (Prod.mk.inj e).1.symm)] at hsum
  · push Not at hex
    have hsingle (f : Fin k → F) : ∑ l, u r l * f l = u r i * f i :=
      Fintype.sum_eq_single i fun l hl => by
        rw [hex r l fun e => hl (Prod.mk.inj e).2, zero_mul]
    have hz : ∀ t ≠ r, u t = 0 := fun t ht => funext fun l =>
      hex t l fun e => ht (Prod.mk.inj e).1
    obtain ⟨t, ht⟩ : ∃ t, (g i).coeff t ≠ 0 := by
      by_contra! h0
      exact hg₀ i (AddMonoidAlgebra.ext (Finsupp.ext h0))
    refine three (p₁ := (r, i.castSucc)) (p₂ := (r, Fin.last k)) (p₃ := (r + 1 + t, Fin.last k))
      hi' ?_ ?_ (fun e => hl i (Prod.mk.inj e).2) (fun e => hl i (Prod.mk.inj e).2)
      fun e => by have := (Prod.mk.inj e).1; omega
    · refine (last_eq_sum g h hr).trans_ne ?_
      have := hsingle 1
      simp only [Pi.one_apply, mul_one] at this
      rwa [this]
    · exact ((last_add g h hz t).trans (hsingle _)).trans_ne (mul_ne_zero hi ht)

end

/-- **Wyner–Ash codes have free distance three**, [Roth2006], Problem 14.22, p. 512. The source
takes for the `g i` all nonzero polynomials of degree less than a positive number. It is enough that
they are distinct and nonzero and include the constant `1`. The code is given by any linear state
machine with this response. -/
theorem freeDist_wynerAsh [DecidableEq F] {g : Fin k → F[X]} (hg : Function.Injective g)
    (hg₀ : ∀ i, g i ≠ 0) (h₁ : 1 ∈ Set.range g) {m : ℕ} (G : LinearStateMachine F k (k + 1) m)
    (hG : G.response = (wynerAsh g).map coeToPowerSeries.ringHom) :
    G.encoder.freeDist 0 = 3 := by
  have hout (u : ℕ → Fin k → F) : LinearStateMachine.series (G.output 0 u) =
      LinearStateMachine.series u ᵥ* (wynerAsh g).map coeToPowerSeries.ringHom := by
    rw [LinearStateMachine.series_output_zero, hG]
  rw [LinearStateMachine.freeDist_eq_iInf_streamWeight]
  refine le_antisymm ?_ (le_iInf₂ fun u hu => three_le g (hout u) hg hg₀ hu)
  obtain ⟨i, hi⟩ := h₁
  let u : ℕ → Fin k → F := fun t => if t = 0 then Pi.single i 1 else 0
  have hr : ∀ t ≠ 0, u t = 0 := fun t ht => ite_eq_right ht
  have hz : ∀ t < 0, u t = 0 := fun t ht => absurd ht (Nat.not_lt_zero t)
  have hu0 : u 0 = Pi.single i 1 := rfl
  have h0 : G.output 0 u 0 i.castSucc = 1 := by
    rw [apply_castSucc g (hout u), hu0, Pi.single_eq_same]
  refine iInf₂_le_of_le u (fun h => ?_) ?_
  · rw [h] at h0
    exact zero_ne_one h0
  refine (Set.encard_le_encard (t := {(0, i.castSucc), (0, Fin.last k), (1, Fin.last k)})
    fun p hp => ?_).trans ?_
  swap
  · rw [← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_insert,
      Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_le_three
  obtain ⟨t, j⟩ := p
  change G.output 0 u t j ≠ 0 at hp
  induction j using Fin.lastCases with
  | last =>
    match t with
    | 0 => simp
    | 1 => simp
    | t + 2 =>
      refine absurd ?_ hp
      rw [show t + 2 = 0 + 1 + (t + 1) by omega, last_add g (hout u) hr, hu0]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = i
      · rw [hl, hi, coeff_one, ite_eq_right (Nat.succ_ne_zero t), mul_zero]
      · rw [Pi.single_eq_of_ne hl, zero_mul]
  | cast j =>
    rw [apply_castSucc g (hout u)] at hp
    have ht : t = 0 := by
      by_contra ht
      exact hp (congrFun (hr t ht) j)
    subst ht
    have hj : j = i := by
      by_contra hj
      exact hp (by rw [hu0, Pi.single_eq_of_ne hj])
    simp [hj]

end Cslib.Code
