/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Algorithms.Lean.Query.Arith.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

/-!
# Three real matrix products for a complex product

Golub and Van Loan (2013), P1.1.5, p. 13. CSLib's Gauss program keeps the
order of multiplication, so the same queries work over a noncommutative ring.
Use `complexMulGauss_cost` directly with matrix addition and multiplication prices.
-/

public section

namespace Cslib.Query

/-- The mixed terms are recovered without exchanging factors. -/
theorem complexMulGauss_eval_noncomm {R : Type} [NonUnitalNonAssocRing R] (a b c d : R) :
    (complexMulGauss a b c d).eval ArithQuery.honest = (a * c - b * d, a * d + b * c) := by
  simp only [complexMulGauss, ArithQuery.doMul, ArithQuery.doSub, ArithQuery.doAdd,
    FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, ArithQuery.honest, add_mul, mul_add]
  congr 1
  abel

/-- The two outputs are the real and imaginary parts of the exact matrix product. -/
theorem complexMulGauss_eval_matrix {ι : Type} [Fintype ι]
    (X Y : Matrix ι ι ℂ) :
    (complexMulGauss (X.map Complex.re) (X.map Complex.im)
      (Y.map Complex.re) (Y.map Complex.im)).eval ArithQuery.honest =
        ((X * Y).map Complex.re, (X * Y).map Complex.im) := by
  rw [complexMulGauss_eval_noncomm]
  apply Prod.ext <;> ext i j <;>
    simp [Matrix.mul_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]

end Cslib.Query
