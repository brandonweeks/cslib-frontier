/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (chapter examples)

import CslibFrontier.Foundations.Data.Code.AsymptoticBounds
import CslibFrontier.Foundations.Data.Code.GriesmerReedMuller
import CslibFrontier.Foundations.Data.Code.SimplexEmbedding
import CslibFrontier.Foundations.Geometry.Euclidean.Angle.Cap
import Mathlib.Algebra.Field.ZMod

/-!
# Greedy packing and sharp cases of the geometric bounds in Chapter 4
-/

open Cslib.Code Cslib.ForMathlib.InnerProductGeometry
open scoped RealInnerProductSpace

-- The last word is accepted first. Reject its neighbor and ignore a duplicate.
example : gilbertGreedy (ι := Fin 2) (β := fun _ => Bool) 1
    [![false, false], ![true, true], ![false, true], ![true, true]] =
    {![false, false], ![true, true]} := by decide

-- Lemma 4.4.3(ii) is the zero-center case of the spherical cap estimate.
example {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : ι → V) (hv : ∀ i, ‖v i‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ -ε) :
    (Fintype.card ι : ℝ) ≤ 1 + 1 / ε := by
  have hb := card_mul_sq_sub_le_of_le_inner (x := (0 : V)) (by simp)
    (s := Finset.univ) (y := v) (fun i _ => hv i) (κ := 0) (γ := -ε)
    le_rfl (by linarith) (by simp) (fun i _ j _ => h i j)
  rw [← sub_le_iff_le_add', le_div_iff₀ hε]
  simp only [Finset.card_univ] at hb
  linarith

-- Exercise 4.14. First-order Reed–Muller codes attain 2n at distance n/2.
example (m : ℕ) :
    Nat.card (reedMuller (ZMod 2) (m + 1) 1) = 2 * 2 ^ (m + 1) ∧
    minDist (reedMuller (ZMod 2) (m + 1) 1 : Set ((Fin (m + 1) → ZMod 2) → ZMod 2)) =
      ↑(2 ^ m : ℕ) := by
  rw [card_linearCode_eq_pow_finrank, finrank_reedMuller_firstOrder,
    minDist_reedMuller_firstOrder _ (Nat.succ_pos m), ZMod.card]
  simp [pow_succ']

-- Exercise 4.15. The two signs of every coordinate vector attain 2N.
example (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ v : ι × Bool → EuclideanSpace ℝ ι, (∀ i, ⟪v i, v i⟫ = 1) ∧
      ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ 0 := by
  refine ⟨fun p => EuclideanSpace.single p.1 (if p.2 then 1 else -1), ?_, ?_⟩
  · rintro ⟨i, b⟩
    cases b <;> simp
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    by_cases hij : i = j
    · subst j
      cases b <;> cases c <;> simp_all [EuclideanSpace.inner_single_left]
    · simp [EuclideanSpace.inner_single_left, hij]
