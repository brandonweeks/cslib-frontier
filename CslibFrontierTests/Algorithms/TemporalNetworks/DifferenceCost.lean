/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCostCutAdapter
meta import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCostCutAdapter

/-!
# Executable difference-cost schedule regressions

Checks the signed cut step on coupled events, disconnected events, an empty event set,
and a feasible incumbent whose penalty violates adjacent curvature.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.TemporalNetworks.DifferenceCost

open Cslib.Algorithms.ShortestPaths Cslib.Algorithms.TemporalNetworks

private def coupledBounds (u v : Option (Fin 2)) : WithTop ℤ :=
  if u.isSome && v.isSome then 0 else ⊤

-- The tight bounds couple the events. Both must rise together, with the origin at seven.
private def coupledUpwardCheck : Bool :=
  let src : Unit → Option (Fin 2) := fun _ => none
  let dst : Unit → Option (Fin 2) := fun _ => some 0
  (differenceCostCutStep (Equiv.refl _) coupledBounds src dst (fun _ z => -z) (fun _ => 7)).map
    (fun t => (t none, t (some 0), t (some 1))) == some (7, 8, 8)

/-- info: true -/
#guard_msgs in
#eval coupledUpwardCheck

-- Each sign improves a different event. The disconnected downward move saves more.
private def disconnectedDownwardCheck : Bool :=
  let D : Option (Fin 2) → Option (Fin 2) → WithTop ℤ := fun _ _ => ⊤
  let src : Fin 2 → Option (Fin 2) := fun _ => none
  let dst : Fin 2 → Option (Fin 2) := some
  let penalty : Fin 2 → ℤ → ℤ := fun i z => if i = 0 then -z else 2 * z
  (differenceCostCutStep (Equiv.refl _) D src dst penalty (fun _ => 0)).map
    (fun t => (t none, t (some 0), t (some 1))) == some (0, 0, -1)

/-- info: true -/
#guard_msgs in
#eval disconnectedDownwardCheck

-- With no free events, both decoded schedules tie the incumbent.
private def emptyStopCheck : Bool :=
  let D : Option (Fin 0) → Option (Fin 0) → WithTop ℤ := fun _ _ => ⊤
  let endpoint : Unit → Option (Fin 0) := fun _ => none
  (differenceCostCutStep (Equiv.refl _) D endpoint endpoint (fun _ z => z)
    (fun _ => 0)).isNone

/-- info: true -/
#guard_msgs in
#eval emptyStopCheck

-- Without adjacent curvature, the step can miss an improvement from a feasible incumbent.
private def nonconvexStopCheck : Bool :=
  let D : Option (Fin 2) → Option (Fin 2) → WithTop ℤ :=
    fun u v => if u.isSome && v.isNone then 0 else ⊤
  let src : Unit → Option (Fin 2) := fun _ => some 0
  let dst : Unit → Option (Fin 2) := fun _ => some 1
  let penalty : Unit → ℤ → ℤ := fun _ z => if z = -1 then -10 else 0
  let s : Option (Fin 2) → ℤ := fun _ => 0
  let t := anchoredScheduleMove (fun v => v == 0) 1 s
  let cost := integerDifferenceCost src dst penalty
  let feasible := (distanceGraph D).IsFeasiblePotential (fun _ => True)
  letI (r : Option (Fin 2) → ℤ) : Decidable (feasible r) :=
    decidable_of_iff _ isFeasiblePotential_distanceGraph_iff.symm
  (differenceCostCutStep (Equiv.refl _) D src dst penalty s).isNone &&
    decide (feasible s ∧ ¬ (2 * penalty () 0 ≤ penalty () (-1) + penalty () 1) ∧
      feasible t ∧ cost t < cost s)

/-- info: true -/
#guard_msgs in
#eval nonconvexStopCheck

end CslibFrontierTests.Algorithms.TemporalNetworks.DifferenceCost
