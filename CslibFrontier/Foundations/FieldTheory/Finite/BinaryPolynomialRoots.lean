/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
public import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod

/-!
# Roots of binary polynomials

A binary polynomial, and an element of a quotient `𝔽₂[X] / (p)`, are coded as natural numbers
whose bits are the coefficients, constant term first (`Cslib.polyOfCode`). This module evaluates a
coded polynomial at a coded element by Horner's rule, reducing modulo `p` after every step
(`Cslib.evalModCode`), and proves that the result is the value of the polynomial in the quotient
(`Cslib.mk_polyOfCode_evalModCode`). The modulus need not be irreducible. A zero result is
therefore a certificate, checkable by `decide`, that a power of the root of `X` is a root of the
polynomial (`Cslib.eval₂_root_pow_of_evalModCode_eq_zero`).

To certify the roots `α ^ (b + i * c)` for `i < len`, as a BCH or Reed–Solomon generator
polynomial requires, it is enough to evaluate at one exponent per binary cyclotomic coset. In
characteristic `q`, if `α ^ r` is a root of a polynomial over `𝔽_q` then so is `α ^ (r * q ^ j)`
for every `j` (`Cslib.eval₂_pow_eq_zero_of_cyclotomic_coset`): this is the classical fact that the
conjugates of a root are roots [Roth, *Introduction to Coding Theory*, Problem 3.30, p. 83 and
§8.3, p. 248][Roth2006], used in the proof of [Lidl and Niederreiter, *Finite Fields*, 2nd ed.,
Theorem 2.14, p. 52][LidlNiederreiter1997]. It holds here in any commutative semiring of
characteristic `q` and for any `α` with `α ^ n = 1`, with exponents compared modulo `n`.
`Cslib.eval₂_root_pow_of_coset_cover` combines the two: a list of representatives that each pass
the Horner check, and a cover of the required exponents by their cosets, certify every root.
The Horner evaluation and the coset-cover certificate are original to this library.

## Main results

* `Cslib.evalModCoeffs`, `Cslib.evalModCode`: Horner evaluation on codes, modulo `p`.
* `Cslib.mk_polyOfCode_evalModCoeffs`, `Cslib.mk_polyOfCode_evalModCode`: the evaluation computes
  the value in `AdjoinRoot (polyOfCode p)`.
* `Cslib.eval₂_root_pow_of_evalModCode_eq_zero`: a zero evaluation certifies a root.
* `Cslib.eval₂_pow_eq_zero_of_cyclotomic_coset`: the roots of a polynomial over `𝔽_q` are closed
  under the `q`-th power map, along cyclotomic cosets.
* `Cslib.eval₂_root_pow_of_coset_cover`: certification of a progression of roots from one check
  per cyclotomic coset.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
* [R. Lidl and H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed.
-/

public section

namespace Cslib

open Polynomial

/-- Horner evaluation for a low-degree-first list of binary extension-field coordinates.
Each entry codes a polynomial over the binary field, interpreted modulo `p`. -/
@[expose] def evalModCoeffs (l : List ℕ) (x p : ℕ) : ℕ :=
  l.foldr (fun a b => a ^^^ modCode (mulCode b x) p) 0

/-- Arithmetic on the codes computes the value of the coefficient list in the quotient. -/
theorem mk_polyOfCode_evalModCoeffs (l : List ℕ) (x p : ℕ) :
    AdjoinRoot.mk (polyOfCode p) (polyOfCode (evalModCoeffs l x p)) =
      eval (AdjoinRoot.mk (polyOfCode p) (polyOfCode x))
        (ofCoeffList (l.map fun a => AdjoinRoot.mk (polyOfCode p) (polyOfCode a))) := by
  unfold evalModCoeffs
  induction l with
  | nil => simp [polyOfCode_zero]
  | cons a l ih =>
    rw [List.foldr_cons, polyOfCode_xor, map_add, mk_polyOfCode_modCode, polyOfCode_mulCode,
      map_mul, ih, List.map_cons, ofCoeffList_cons, eval_add, eval_C, eval_mul, eval_X, mul_comm]

/-- Evaluate the binary polynomial coded by `g` at the residue of `x` modulo `p`.
The low bit is the constant term. Each Horner step reduces the product modulo `p`. -/
@[expose] def evalModCode (g x p : ℕ) : ℕ :=
  evalModCoeffs (g.bits.map Bool.toNat) x p

/-- Horner evaluation represents polynomial evaluation in the quotient, even when the
modulus is reducible. -/
theorem mk_polyOfCode_evalModCode (g x p : ℕ) (ι : ZMod 2 →+* AdjoinRoot (polyOfCode p)) :
    AdjoinRoot.mk (polyOfCode p) (polyOfCode (evalModCode g x p)) =
      eval₂ ι (AdjoinRoot.mk (polyOfCode p) (polyOfCode x)) (polyOfCode g) := by
  rw [evalModCode, mk_polyOfCode_evalModCoeffs, ← polyOfBits_bits g, polyOfBits,
    ← eval_map, map_ofCoeffList, List.map_map, List.map_map]
  have eq : (fun a => AdjoinRoot.mk (polyOfCode p) (polyOfCode a)) ∘ Bool.toNat =
      ι ∘ BitString.bitEquiv.symm := by
    funext b
    cases b <;> simp [polyOfCode_zero, polyOfCode_one]
  rw [eq]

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

/-- Certify a progression of roots by evaluating only a list of representatives.
Each required exponent must lie in a represented binary cyclotomic coset modulo `n`.
The search bound `d` limits the number of doublings to check per representative. -/
theorem eval₂_root_pow_of_coset_cover {f : (ZMod 2)[X]} {p g n b c len : ℕ}
    (ι : ZMod 2 →+* AdjoinRoot f) (hf : f = polyOfCode p)
    (period : AdjoinRoot.root f ^ n = 1) (reps : List ℕ) (d : ℕ)
    (checks : ∀ r ∈ reps, evalModCode g (powModCode 2 r p) p = 0)
    (cover : ∀ i : Fin len, ∃ r ∈ reps, ∃ j : Fin d, b + i.val * c ≡ r * 2 ^ j.val [MOD n]) :
    ∀ i < len, eval₂ ι (AdjoinRoot.root f ^ (b + i * c)) (polyOfCode g) = 0 := by
  intro i hi
  obtain ⟨r, hr, j, hj⟩ := cover ⟨i, hi⟩
  exact eval₂_pow_eq_zero_of_cyclotomic_coset period
    (eval₂_root_pow_of_evalModCode_eq_zero ι hf (checks r hr)) hj

end Cslib
