/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Span.Defs
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Algebra.Field.ZMod

/-!
# Doubly even binary codes

The span of mutually orthogonal binary rows of weight divisible by four is self-orthogonal
and doubly even. The criterion applies to arbitrary generating families, including redundant
rows and the empty family.
-/

public section

namespace Cslib.Code.TietavainenGolay

open Finset

private lemma zmod2_dotProduct_eq_zero_iff {m : ℕ} (x y : Fin m → ZMod 2) :
    dotProduct x y = 0 ↔ 2 ∣ (univ.filter fun i : Fin m => x i ≠ 0 ∧ y i ≠ 0).card := by
  have hsum : dotProduct x y =
      ((univ.filter fun i : Fin m => x i ≠ 0 ∧ y i ≠ 0).card : ZMod 2) := by
    unfold dotProduct
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases ZMod.eq_zero_or_one (x i) with hx | hx <;>
      rcases ZMod.eq_zero_or_one (y i) with hy | hy <;>
      rw [hx, hy] <;> decide
  rw [hsum, ZMod.natCast_eq_zero_iff]

/-- Adding orthogonal binary words preserves divisibility of their weights by four. -/
theorem four_dvd_codeWordWeight_add {m : ℕ} {x y : Fin m → ZMod 2}
    (hx : 4 ∣ codeWordWeight x) (hy : 4 ∣ codeWordWeight y)
    (hxy : dotProduct x y = 0) :
    4 ∣ codeWordWeight (x + y) := by
  have h2 := (zmod2_dotProduct_eq_zero_iff x y).mp hxy
  have hadd := codeWordWeight_add_zmod2 x y
  omega

/-- Checking orthogonality and divisibility by four on generators suffices for their span. -/
theorem orthogonal_and_doublyEven_span {m : ℕ} {ι : Type*} (v : ι → Fin m → ZMod 2)
    (horth : ∀ s t, dotProduct (v s) (v t) = 0)
    (hwt : ∀ s, 4 ∣ codeWordWeight (v s)) :
    (∀ x ∈ Submodule.span (ZMod 2) (Set.range v),
      ∀ y ∈ Submodule.span (ZMod 2) (Set.range v), dotProduct x y = 0) ∧
    (∀ x ∈ Submodule.span (ZMod 2) (Set.range v), 4 ∣ codeWordWeight x) := by
  have h1 : ∀ x ∈ Submodule.span (ZMod 2) (Set.range v),
      ∀ y ∈ Submodule.span (ZMod 2) (Set.range v), dotProduct x y = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ =>
      ∀ y ∈ Submodule.span (ZMod 2) (Set.range v), dotProduct x y = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨s, rfl⟩ y hy
      refine Submodule.span_induction (p := fun y _ => dotProduct (v s) y = 0) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨t, rfl⟩
        exact horth s t
      · exact dotProduct_zero _
      · intro a b _ _ ha hb
        rw [dotProduct_add, ha, hb, add_zero]
      · intro r a _ ha
        rw [dotProduct_smul, ha, smul_zero]
    · intro y _
      exact zero_dotProduct y
    · intro a b _ _ ha hb y hy
      rw [add_dotProduct, ha y hy, hb y hy, add_zero]
    · intro r a _ ha y hy
      rw [smul_dotProduct, ha y hy, smul_zero]
  refine ⟨h1, ?_⟩
  intro x hx
  refine Submodule.span_induction (p := fun x _ => 4 ∣ codeWordWeight x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, rfl⟩
    exact hwt s
  · simp [codeWordWeight]
  · intro a b ha hb hwa hwb
    exact four_dvd_codeWordWeight_add hwa hwb (h1 a ha b hb)
  · intro r a _ hwa
    rcases ZMod.eq_zero_or_one r with rfl | rfl
    · simp [codeWordWeight]
    · simpa using hwa

end Cslib.Code.TietavainenGolay
