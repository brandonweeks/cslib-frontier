/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.BoundedBerlekampMassey
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding

/-!
# Chien search over selected coordinates

Search a fixed-width locator vector at any finite family of points. At reciprocal locators
this identifies exactly the corrupted coordinates in the selected family. Searching just
the message positions still requires counting parity errors against the decoding radius.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Code.BerlekampMasseyBCHForney

open Finset Polynomial

variable {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι] {n t b : ℕ}
  {loc : Fin n → F}

/-- Evaluate the locator in increasing coefficient order and return the indices of its roots. -/
@[expose] def chienSearch (points : ι → F) (a : Vector F (t + 1)) : Finset ι :=
  univ.filter fun i => (∑ j : Fin (t + 1), a[j.val] * points i ^ j.val) = 0

/-- The fixed buffers suffice throughout synthesis, and the successful result includes
every locator coefficient up to the correction capacity, padded with zeros. -/
theorem boundedBerlekampMassey_eq_locator (hne : ∀ i, loc i ≠ 0)
    (hinj : Function.Injective loc) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) {syn : ℕ → F}
    (hsyn : ∀ j < 2 * t, syn j = ∑ i, (c + e) i * loc i ^ (b + j)) :
    boundedBerlekampMassey t syn (2 * t) =
      some (cyclicWordWeight e, Vector.ofFn fun j => (bchErrorLocator loc e).coeff j.val) := by
  obtain ⟨hlen, hconn, _⟩ := berlekampMassey_eq_locator_evaluator loc hne hinj b t hc he hsyn
  rw [boundedBerlekampMassey_eq]
  simp only [hlen, he, ↓reduceIte, hconn]

/-- The root set of the padded locator on a selection of inverse points. The selection
may reorder coordinates, omit them or sample the same position more than once. -/
theorem chienSearch_locator (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    (pos : ι → Fin n) {e : Fin n → F} (he : cyclicWordWeight e ≤ t) :
    chienSearch (fun i => (loc (pos i))⁻¹)
      (Vector.ofFn fun j : Fin (t + 1) => (bchErrorLocator loc e).coeff j.val) =
        univ.filter fun i => e (pos i) ≠ 0 := by
  have hdeg := (bchErrorLocator_natDegree hne e).trans_le he
  unfold chienSearch
  refine filter_congr fun i _ => ?_
  rw [← bchErrorLocator_eval_inv_eq_zero_iff hne hinj,
    eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), sum_range]
  simp only [Vector.getElem_ofFn]

/-- From the received symbols alone, bounded synthesis followed by Chien search returns
the total error count and precisely the requested positions that differ from the codeword. -/
theorem boundedBerlekampMassey_chienSearch (hne : ∀ i, loc i ≠ 0)
    (hinj : Function.Injective loc) (pos : ι → Fin n) {c rx : Fin n → F}
    (hc : IsAlternantBCHWord loc b t c) (he : cyclicWordWeight (rx - c) ≤ t) :
    (boundedBerlekampMassey t (bchSyndromeSeq loc b (2 * t) rx) (2 * t)).map
        (fun r => (r.1, chienSearch (fun i => (loc (pos i))⁻¹) r.2)) =
      some (cyclicWordWeight (rx - c), univ.filter fun i => rx (pos i) ≠ c (pos i)) := by
  rw [boundedBerlekampMassey_eq_locator hne hinj hc he (fun j hj => by
    rw [add_sub_cancel, bchSyndromeSeq_apply _ _ _ _ hj])]
  simp only [Option.map_some, chienSearch_locator hne hinj pos he, Pi.sub_apply, sub_ne_zero]

end Cslib.Code.BerlekampMasseyBCHForney
