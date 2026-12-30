/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCost
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SignedIncidence
import CslibFrontier.Foundations.Analysis.Convex.IntegerDifferences
import Mathlib.Algebra.BigOperators.Fin
meta import Mathlib.Tactic.FinCases

/-!
# Balanced prices certify integer STN difference-cost optima

Signed integral prices on the indexed duration penalties certify optimality if they conserve
price at each event and support every penalty over the corresponding hard upper bound.
Nondecreasing first differences reduce each support check to neighboring slopes. At a binding
upper bound only the backward slope constrains the price.

## Main results

* `differenceCost_le_of_balanced_slopes`: balanced integral prices satisfying the neighboring
  slope bounds certify a global minimum of the difference cost.

## References

This independent STN formulation uses the difference-cost model of
[Murota, *Discrete Convex Analysis*][Murota2003] as background. It proves sufficiency of
a given certificate. Certificate existence and convex-flow duality are separate questions.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths Cslib.ForMathlib Cslib.ForMathlib.Matrix
open _root_.Matrix
open scoped BigOperators

variable {V ι : Type*} [DecidableEq V] [Fintype ι]
variable {D : V → V → WithTop ℤ} {src dst : ι → V} {penalty : ι → ℤ → ℝ}
variable {s : V → ℤ} {price : ι → ℤ}

private theorem sum_price_mul_difference_eq_zero
    (hbalance : signedIncidence ℤ src dst *ᵥ price = 0) (q : V → ℤ) :
    ∑ i, price i * (q (dst i) - q (src i)) = 0 := by
  let vertices := Finset.univ.image src ∪ Finset.univ.image dst
  have endpointSum (endpoint : ι → V) (hmem : ∀ i, endpoint i ∈ vertices) :
      (∑ v ∈ vertices, (∑ i, if v = endpoint i then price i else 0) * q v) =
        ∑ i, price i * q (endpoint i) := by
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp only [Finset.sum_ite_eq', hmem i, ite_true]
  have hsrc (i : ι) : src i ∈ vertices :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hdst (i : ι) : dst i ∈ vertices :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  rw [← endpointSum dst hdst, ← endpointSum src hsrc]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv := congrFun hbalance v
  rw [signedIncidence_mulVec, Pi.zero_apply, sub_eq_zero] at hv
  rw [hv]

/-- A feasible schedule minimizes difference cost if the signed prices have zero net outflow
at every event and each price gives an affine support over its arc's allowed durations.
The same indexed family may include parallel arcs, loops and zero penalties on hard-only arcs. -/
private theorem differenceCost_le_of_balanced_prices
    (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hbalance : signedIncidence ℤ src dst *ᵥ price = 0)
    (hsupport : ∀ i (z : ℤ), (z : WithTop ℤ) ≤ D (src i) (dst i) →
      penalty i (s (dst i) - s (src i)) +
        (price i : ℝ) * ((z - (s (dst i) - s (src i)) : ℤ) : ℝ) ≤ penalty i z)
    (t : V → ℤ) :
    differenceCost D src dst penalty s ≤ differenceCost D src dst penalty t := by
  by_cases ht : (distanceGraph D).IsFeasiblePotential (fun _ => True) t
  · have hduration (i : ι) : (↑(t (dst i) - t (src i)) : WithTop ℤ) ≤ D (src i) (dst i) := by
      apply (WithTop.add_le_add_iff_left (WithTop.coe_ne_top (a := t (src i)))).mp
      simpa only [← WithTop.coe_add, add_sub_cancel] using
        isFeasiblePotential_distanceGraph_iff.mp ht (src i) (dst i)
    have hcancel :
        ∑ i, (price i : ℝ) *
          (((t (dst i) - t (src i)) - (s (dst i) - s (src i)) : ℤ) : ℝ) = 0 := by
      have h := sum_price_mul_difference_eq_zero hbalance (fun v => t v - s v)
      exact_mod_cast (calc
        (∑ i, price i * ((t (dst i) - t (src i)) - (s (dst i) - s (src i)))) =
            ∑ i, price i * ((t (dst i) - s (dst i)) - (t (src i) - s (src i))) :=
          Finset.sum_congr rfl fun i _ => by rw [sub_sub_sub_comm]
        _ = 0 := h)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      hsupport i (t (dst i) - t (src i)) (hduration i)
    rw [Finset.sum_add_distrib, hcancel, add_zero] at hsum
    rw [differenceCost_of_feasible src dst penalty hs,
      differenceCost_of_feasible src dst penalty ht]
    exact WithTop.coe_le_coe.mpr hsum
  · rw [differenceCost_of_not_feasible src dst penalty ht]
    exact le_top

/-- For penalties with nondecreasing first differences, balanced prices certify optimality
if every price is at least the backward slope and at most the forward slope whenever the
next integer duration satisfies the hard upper bound. -/
theorem differenceCost_le_of_balanced_slopes
    (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hbalance : signedIncidence ℤ src dst *ᵥ price = 0)
    (hconvex : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z)
    (hback : ∀ i, penalty i (s (dst i) - s (src i)) -
      penalty i (s (dst i) - s (src i) - 1) ≤ (price i : ℝ))
    (hforward : ∀ i, (↑(s (dst i) - s (src i) + 1) : WithTop ℤ) ≤ D (src i) (dst i) →
      (price i : ℝ) ≤ penalty i (s (dst i) - s (src i) + 1) -
        penalty i (s (dst i) - s (src i)))
    (t : V → ℤ) :
    differenceCost D src dst penalty s ≤ differenceCost D src dst penalty t := by
  refine differenceCost_le_of_balanced_prices hs hbalance (fun i z hz => ?_) t
  rw [mul_comm (price i : ℝ), ← zsmul_eq_mul]
  exact affine_le_of_monotone_first_differences (hconvex i) (fun _ => hback i) fun h =>
    hforward i ((WithTop.coe_le_coe.mpr (by omega)).trans hz)

section BindingBound

private def bindingBounds (u v : Fin 2) : WithTop ℤ :=
  if u = 1 ∧ v = 0 then ⊤ else if u = 1 then 1 else 0

private def bindingSrc (i : Fin 5) : Fin 2 := if i = 2 ∨ i = 4 then 1 else 0

private def bindingDst (i : Fin 5) : Fin 2 := if i < 2 ∨ i = 4 then 1 else 0

private def bindingPenalty (i : Fin 5) (z : ℤ) : ℝ := if i = 2 then 2 * z else 0

private def bindingPrice (i : Fin 5) : ℤ := if i = 4 then 0 else if i = 2 then 2 else 1

private def bindingSchedule (z : ℤ) (i : Fin 2) : ℤ := if i = 0 then 0 else z

private theorem bindingSchedule_feasible {z : ℤ} (hz : z ≤ 0) :
    (distanceGraph bindingBounds).IsFeasiblePotential (fun _ => True) (bindingSchedule z) := by
  rw [isFeasiblePotential_distanceGraph_iff]
  intro u v
  have hloop : (z : WithTop ℤ) ≤ z + 1 := le_add_of_nonneg_right (by norm_num)
  fin_cases u <;> fin_cases v <;> simp [bindingBounds, bindingSchedule, hz, hloop]

-- The two parallel forward arcs carry one unit each, balanced by the reverse price of two.
-- The binding self-loop at vertex zero carries price one and contributes zero net outflow.
-- The loop at vertex one has one unit of forward slack and price zero.
private theorem bindingPriceCertificate (t : Fin 2 → ℤ) :
    differenceCost bindingBounds bindingSrc bindingDst bindingPenalty (bindingSchedule 0) ≤
      differenceCost bindingBounds bindingSrc bindingDst bindingPenalty t := by
  apply differenceCost_le_of_balanced_slopes (price := bindingPrice)
    (bindingSchedule_feasible le_rfl)
  · funext v
    fin_cases v <;>
      norm_num [signedIncidence_mulVec, Fin.sum_univ_succ, bindingSrc, bindingDst, bindingPrice]
  · intro i a b _
    fin_cases i <;> norm_num [bindingPenalty, Int.cast_add, mul_add, add_sub_cancel_right]
  · intro i
    fin_cases i <;> norm_num [bindingPenalty, bindingSchedule, bindingPrice, bindingSrc, bindingDst]
  · intro i hi
    fin_cases i <;> norm_num [bindingSchedule, bindingPrice, bindingPenalty, bindingSrc, bindingDst]
    all_goals
      have himpossible : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := by
        simpa [bindingBounds, bindingSchedule, bindingSrc, bindingDst] using hi
      have := WithTop.coe_le_coe.mp himpossible
      omega

-- The zero-cost optimum is attained. A negative forward duration is feasible, and its
-- positive reverse duration lies on the unbounded arc. A positive forward duration costs top.
private example :
    (∀ t, differenceCost bindingBounds bindingSrc bindingDst bindingPenalty (bindingSchedule 0) ≤
      differenceCost bindingBounds bindingSrc bindingDst bindingPenalty t) ∧
    differenceCost bindingBounds bindingSrc bindingDst bindingPenalty (bindingSchedule 0) = 0 ∧
    differenceCost bindingBounds bindingSrc bindingDst bindingPenalty (bindingSchedule (-1)) = 2 ∧
    differenceCost bindingBounds bindingSrc bindingDst bindingPenalty (bindingSchedule 1) = ⊤ := by
  refine ⟨bindingPriceCertificate, ?_, ?_, ?_⟩
  · rw [differenceCost_of_feasible _ _ _ (bindingSchedule_feasible le_rfl)]
    norm_num [Fin.sum_univ_succ, bindingPenalty, bindingSchedule, bindingSrc, bindingDst]
  · rw [differenceCost_of_feasible _ _ _ (bindingSchedule_feasible (by omega))]
    norm_num [Fin.sum_univ_succ, bindingPenalty, bindingSchedule, bindingSrc, bindingDst]
  · apply differenceCost_of_not_feasible
    rw [isFeasiblePotential_distanceGraph_iff]
    intro h
    have h01 := h 0 1
    have himpossible : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := by
      simpa [bindingBounds, bindingSchedule, ← WithTop.coe_add] using h01
    have := WithTop.coe_le_coe.mp himpossible
    omega

end BindingBound

end Cslib.Algorithms.TemporalNetworks
