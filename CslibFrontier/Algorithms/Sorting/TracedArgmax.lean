/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.MinMax

/-!
# Comparison count for first-maximum search

Count comparisons of keys in a left-to-right scan, excluding key evaluation.
-/

public section

namespace Cslib

/-- This instruments the same accumulator and comparison function used by `List.argmax`. -/
@[expose] def tracedArgmax {α β : Type*} [LinearOrder β] (key : α → β) (xs : List α) :
    Option α × ℕ :=
  xs.foldl (fun state x =>
    (List.argAux (fun x y => key y < key x) state.1 x,
      state.2 + if state.1.isSome then 1 else 0))
    (none, 0)

/-- On a nonempty list `a :: xs`, `tracedArgmax` returns `List.argmax` and `xs.length`
comparisons. -/
theorem tracedArgmax_eq {α β : Type*} [LinearOrder β] (key : α → β) (a : α) (xs : List α) :
    tracedArgmax key (a :: xs) = ((a :: xs).argmax key, xs.length) := by
  let cmp (x y : α) := key y < key x
  let step (s : Option α × ℕ) (x : α) :=
    (List.argAux cmp s.1 x, s.2 + if s.1.isSome then 1 else 0)
  have run (ys : List α) (best : α) (cnt : ℕ) :
      ys.foldl step (some best, cnt) =
        (ys.foldl (List.argAux cmp) (some best), cnt + ys.length) := by
    induction ys generalizing best cnt with
    | nil => simp
    | cons y ys ih =>
      by_cases h : key best < key y <;>
        simpa [step, cmp, List.argAux, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih (if key best < key y then y else best) (cnt + 1)
  simpa [tracedArgmax, List.argmax, step, cmp, List.argAux] using run xs a 0

/-- In a nonempty scan the selected key dominates every candidate key. -/
theorem tracedArgmax_max {α β : Type*} [LinearOrder β] (f : α → β) (a : α) (xs : List α)
    (i : α) (h : i ∈ a :: xs) : f i ≤ f ((tracedArgmax f (a :: xs)).1.getD a) := by
  rw [tracedArgmax_eq]
  cases hm : (a :: xs).argmax f with
  | none => cases List.argmax_eq_none.mp hm
  | some m => exact List.le_of_mem_argmax h (m := m) hm

end Cslib
