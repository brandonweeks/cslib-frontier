/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-!
# Splitting a sum with a vanishing suffix

Triangular matrix products often have a last potentially nonzero summand.
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset

/-- Split off the last possible nonzero term of a sum with a vanishing suffix. -/
theorem sum_eq_add_sum_Iio {ι M : Type*} [LinearOrder ι] [Fintype ι]
    [LocallyFiniteOrderBot ι] [AddCommMonoid M] (i : ι) (f : ι → M)
    (h : ∀ j, i < j → f j = 0) :
    ∑ j, f j = f i + ∑ j ∈ Iio i, f j := by
  rw [add_sum_Iio_eq_sum_Iic]
  exact (sum_subset (subset_univ _) fun j _ hj => h j (lt_of_not_ge (mt mem_Iic.mpr hj))).symm

end Cslib.ForMathlib.Finset
