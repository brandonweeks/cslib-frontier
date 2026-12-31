/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (chapter examples)

import CslibFrontier.Foundations.Data.Code.MDSProjection
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import Mathlib.Algebra.Field.ZMod

/-!
# Interpolation and projections from Essential Coding Theory, Chapter 5
-/

open Cslib.Code Polynomial Finset

-- Exercise 5.1. Interpolate on the entire field, including the zero function.
example {F : Type*} [Field F] [Fintype F] (f : F → F) :
    ∃! p : F[X], p.degree < Fintype.card F ∧ ∀ x, p.eval x = f x := by
  classical
  have h (p : F[X]) : (p.degree < Fintype.card F ∧ ∀ x, p.eval x = f x) ↔
      p = Lagrange.interpolate univ id f := by
    simpa using Lagrange.eq_interpolate_iff (s := univ) (v := id) (f := p) f
      Function.injective_id.injOn
  exact ⟨_, (h _).2 rfl, fun p hp => (h p).1 hp⟩

-- At dimension one over the binary field both single positions are uniform, but
-- at least one pair is absent.
example : ∃ C : Set (Fin 2 → ZMod 2),
    (∀ S : Finset (Fin 2), #S = 1 → Function.Bijective (fun x : C => S.restrict x.val)) ∧
    ¬ Function.Surjective (fun x : C => (univ : Finset (Fin 2)).restrict x.val) := by
  obtain ⟨C, hc, h⟩ := exists_code_bijective_restrict (ι := Fin 2) (k := 1) (ZMod 2)
    (by decide) (by simp)
  exact ⟨C, h, not_surjective_restrict_of_card_le hc.le (by simp)⟩

-- The empty assignment determines the sole word of a zero-dimensional code.
example : ∃ C : Set (Fin 2 → ZMod 2), Nat.card C = 1 ∧
    Function.Bijective (fun x : C => (∅ : Finset (Fin 2)).restrict x.val) := by
  obtain ⟨C, hc, h⟩ := exists_code_bijective_restrict (ι := Fin 2) (k := 0) (ZMod 2)
    (Nat.zero_le _) (by simp)
  exact ⟨C, by simpa using hc, h ∅ rfl⟩
