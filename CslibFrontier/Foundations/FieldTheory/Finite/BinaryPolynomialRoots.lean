/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod

/-!
# Roots of binary polynomials

Horner evaluation on natural number codes gives kernel-checkable root certificates in
a polynomial quotient. For roots of unity, one evaluation per cyclotomic coset suffices.
The Frobenius argument works over any prime field.
-/

public section

namespace Cslib

open Polynomial

/-- Evaluate the binary polynomial coded by `g` at the residue of `x` modulo `p`.
The low bit is the constant term. Each Horner step reduces the product modulo `p`. -/
@[expose] def evalModCode (g x p : ℕ) : ℕ :=
  g.bits.foldr (fun b a => b.toNat ^^^ modCode (mulCode x a) p) 0

/-- Horner evaluation represents polynomial evaluation in the quotient, even when the
modulus is reducible. -/
theorem mk_polyOfCode_evalModCode (g x p : ℕ) (ι : ZMod 2 →+* AdjoinRoot (polyOfCode p)) :
    AdjoinRoot.mk (polyOfCode p) (polyOfCode (evalModCode g x p)) =
      eval₂ ι (AdjoinRoot.mk (polyOfCode p) (polyOfCode x)) (polyOfCode g) := by
  rw [evalModCode, ← polyOfBits_bits g]
  induction g.bits with
  | nil => simp [polyOfBits_nil, polyOfCode_zero]
  | cons b l ih =>
    rw [List.foldr_cons, polyOfCode_xor, map_add, mk_polyOfCode_modCode, polyOfCode_mulCode,
      map_mul, ih, polyOfBits_cons, eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
    cases b <;> simp [polyOfCode_zero, polyOfCode_one]

/-- A zero remainder certifies a root at a specified power of the residue of `X`. -/
theorem eval₂_root_pow_of_evalModCode_eq_zero {f : (ZMod 2)[X]} {p g i : ℕ}
    (ι : ZMod 2 →+* AdjoinRoot f) (hf : f = polyOfCode p)
    (h : evalModCode g (powModCode 2 i p) p = 0) :
    eval₂ ι (AdjoinRoot.root f ^ i) (polyOfCode g) = 0 := by
  subst f
  have he := mk_polyOfCode_evalModCode g (powModCode 2 i p) p ι
  rw [h, polyOfCode_zero, map_zero, mk_polyOfCode_powModCode, polyOfCode_two,
    AdjoinRoot.mk_X] at he
  exact he.symm

/-- A root at exponent `r` gives a root at every exponent in its `q`-cyclotomic coset
modulo a period of `α`. -/
theorem eval₂_pow_eq_zero_of_cyclotomic_coset {q n r k j : ℕ} {R : Type*} [CommSemiring R]
    [hq : Fact q.Prime] {ι : ZMod q →+* R} {g : (ZMod q)[X]} {α : R}
    (hα : α ^ n = 1) (h : eval₂ ι (α ^ r) g = 0) (hk : k ≡ r * q ^ j [MOD n]) :
    eval₂ ι (α ^ k) g = 0 := by
  nontriviality R
  have : CharP R q := CharP.of_ringHom_of_ne_zero ι q hq.out.ne_zero
  have he := congrArg (iterateFrobenius R q j) h
  rw [hom_eval₂, RingHom.ext_zmod ((iterateFrobenius R q j).comp ι) ι,
    iterateFrobenius_def, ← pow_mul, map_zero] at he
  have eq : α ^ k = α ^ (r * q ^ j) := by
    rw [← pow_mod_orderOf α k, ← pow_mod_orderOf α (r * q ^ j),
      hk.of_dvd (orderOf_dvd_of_pow_eq_one hα)]
  rwa [eq]

end Cslib
