/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SignedIncidence
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.TransshipmentHull
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Integral optima for bounded transshipments

This is a corollary of [Schrijver2003] Theorem 13.11 (§13.2c, (13.24)) and §5.15.
Theorem 13.11 supplies the integer polytope, in the signed-bound generalization proved
in `bounded_transshipment_eq_convexHull`. A real feasible point makes the closed,
bounded relaxation nonempty, so any real linear objective has a nonempty optimal face.
The convex hull description yields an integral point on that face, as in §5.15.

## Main results

* `exists_integral_minimizer_bounded_transshipment`: an integral feasible flow
  whose coordinatewise real cast is feasible and minimizes the real objective.
-/

public section

namespace Cslib.Matrix.TotalUnimodularity

open Cslib.ForMathlib.Matrix Set
open scoped _root_.Matrix

/-- A real feasible point for signed integral arc bounds and integral net inflows ensures an
integral feasible flow whose real cast attains the minimum of any real linear objective.
Vertices and arc indices are finite. Arc indices allow parallel arcs, and taking the head
before the tail in `signedIncidence` gives net inflow with zero contribution from loops.
This derives bounded optimal attainment from [Schrijver2003] Theorem 13.11 and §5.15. -/
theorem exists_integral_minimizer_bounded_transshipment {V E : Type*}
    [Finite V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (l u : E → ℤ) (b : V → ℤ)
    (objective : (E → ℝ) →ₗ[ℝ] ℝ)
    {x : E → ℝ} (hx : ∀ e, (l e : ℝ) ≤ x e ∧ x e ≤ (u e : ℝ))
    (hbal : signedIncidence ℝ head tail *ᵥ x = fun v => (b v : ℝ)) :
    ∃ y : E → ℤ, (∀ e, l e ≤ y e ∧ y e ≤ u e) ∧
      signedIncidence ℤ head tail *ᵥ y = b ∧
      (∀ e, (l e : ℝ) ≤ (y e : ℝ) ∧ (y e : ℝ) ≤ (u e : ℝ)) ∧
      (signedIncidence ℝ head tail *ᵥ (fun e => (y e : ℝ)) = fun v => (b v : ℝ)) ∧
      ∀ z : E → ℝ, (∀ e, (l e : ℝ) ≤ z e ∧ z e ≤ (u e : ℝ)) →
        (signedIncidence ℝ head tail *ᵥ z = fun v => (b v : ℝ)) →
        objective (fun e => (y e : ℝ)) ≤ objective z := by
  classical
  let I := {y : E → ℤ | (∀ e, l e ≤ y e ∧ y e ≤ u e) ∧
    signedIncidence ℤ head tail *ᵥ y = b}
  let P := {z : E → ℝ | (∀ e, (l e : ℝ) ≤ z e ∧ z e ≤ (u e : ℝ)) ∧
    signedIncidence ℝ head tail *ᵥ z = fun v => (b v : ℝ)}
  let toReal (y : E → ℤ) (e : E) : ℝ := y e
  have hhull : P = convexHull ℝ (toReal '' I) :=
    bounded_transshipment_eq_convexHull tail head l u b
  have hne : I.Nonempty := by
    rw [← image_nonempty (f := toReal), ← convexHull_nonempty_iff (𝕜 := ℝ), ← hhull]
    exact ⟨x, hx, hbal⟩
  have hfinite : I.Finite :=
    (finite_Icc l u).subset fun _ hy => ⟨fun e => (hy.1 e).1, fun e => (hy.1 e).2⟩
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image I (objective ∘ toReal) hfinite hne
  have hcast : toReal y ∈ P := hhull ▸ subset_convexHull ℝ _ (mem_image_of_mem toReal hy)
  refine ⟨y, hy.1, hy.2, hcast.1, hcast.2, fun z hz hzb => ?_⟩
  have hzHull : z ∈ convexHull ℝ (toReal '' I) := hhull ▸ (show z ∈ P from ⟨hz, hzb⟩)
  refine convexHull_min (t := objective ⁻¹' Ici (objective (toReal y))) ?_
    ((convex_Ici _).linear_preimage objective) hzHull
  rintro _ ⟨w, hw, rfl⟩
  exact hmin w hw

-- With costs 0 and 1, the fractional split (1/3, 2/3) costs strictly more.
private example :
    let x (e : Fin 2) : ℝ := if e = 0 then 1 / 3 else 2 / 3
    let b (v : Fin 2) : ℤ := if v = 0 then -1 else 1
    (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
    (signedIncidence ℝ (fun _ => (1 : Fin 2)) (fun _ => 0) *ᵥ x =
      fun v => (b v : ℝ)) ∧
    ∃ y : Fin 2 → ℤ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧
      signedIncidence ℤ (fun _ => (1 : Fin 2)) (fun _ => 0) *ᵥ y = b ∧
      y 1 = 0 ∧ (y 1 : ℝ) < x 1 := by
  intro x b
  have hx (e : Fin 2) : (0 : ℝ) ≤ x e ∧ x e ≤ 1 := by
    fin_cases e <;> norm_num [x]
  have hbal : signedIncidence ℝ (fun _ : Fin 2 => (1 : Fin 2)) (fun _ => 0) *ᵥ x =
      fun v => (b v : ℝ) := by
    ext v
    fin_cases v <;> norm_num [signedIncidence_mulVec, Fin.sum_univ_two, x, b]
  obtain ⟨y, hy, hyb, _, _, hmin⟩ := exists_integral_minimizer_bounded_transshipment
    (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1) b (LinearMap.proj 1)
    (x := x) (by simpa only [Int.cast_zero, Int.cast_one] using hx) hbal
  let z (e : Fin 2) : ℝ := if e = 0 then 1 else 0
  have hz (e : Fin 2) : ((0 : ℤ) : ℝ) ≤ z e ∧ z e ≤ ((1 : ℤ) : ℝ) := by
    fin_cases e <;> norm_num [z]
  have hzb : signedIncidence ℝ (fun _ : Fin 2 => (1 : Fin 2)) (fun _ => 0) *ᵥ z =
      fun v => (b v : ℝ) := by
    ext v
    fin_cases v <;> norm_num [signedIncidence_mulVec, Fin.sum_univ_two, z, b]
  have hycost : (y 1 : ℝ) ≤ 0 := hmin z hz hzb
  have hyval : y 1 = 0 := le_antisymm (by exact_mod_cast hycost) (hy 1).1
  exact ⟨hx, hbal, y, hy, hyb, hyval, hycost.trans_lt (by norm_num [x])⟩

-- A positive cost on a loop with bounds [-2, -1] attains its minimum at -2.
private example :
    ∃ y : Unit → ℤ, (∀ e, -2 ≤ y e ∧ y e ≤ -1) ∧
      signedIncidence ℤ (fun _ => ()) (fun _ => ()) *ᵥ y = (fun _ => 0) ∧ y () = -2 := by
  obtain ⟨y, hy, hyb, _, _, hmin⟩ := exists_integral_minimizer_bounded_transshipment
    (fun _ => ()) (fun _ => ()) (fun _ => -2) (fun _ => -1) (fun _ => 0) (LinearMap.proj ())
    (x := fun _ => -3 / 2) (fun _ => by norm_num)
    (funext fun _ => by simp [signedIncidence_mulVec])
  have hcost : (y () : ℝ) ≤ -2 :=
    hmin (fun _ => -2) (fun _ => by norm_num) (funext fun _ => by simp [signedIncidence_mulVec])
  exact ⟨y, hy, hyb, le_antisymm (by exact_mod_cast hcost) (hy ()).1⟩

-- With no arcs, an isolated vertex demanding one unit makes the relaxation infeasible.
private example :
    ¬ ∃ x : Fin 0 → ℝ,
      signedIncidence ℝ (fun _ => ()) (fun _ => ()) *ᵥ x = fun _ => 1 := by
  rintro ⟨x, hx⟩
  have h := congrFun hx ()
  simp [signedIncidence_mulVec] at h

end Cslib.Matrix.TotalUnimodularity
