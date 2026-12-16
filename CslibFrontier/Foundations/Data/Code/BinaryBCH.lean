/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BinaryCyclic
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomialRoots
public import CslibFrontier.Foundations.FieldTheory.Finite.PrimitivePolynomial
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Foundations.Data.BitString.DoublyEven
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.RoosBCHBounds

/-!
# BCH bounds for systematic binary encoders

The generator need only vanish at the indicated powers in an extension field.
Systematicity ensures that a nonzero message gives a nonzero polynomial of degree
below the block length, as required by the cyclic BCH bound.
-/

public section

namespace Cslib.Code.BinaryCyclic

open BitString BerlekampMasseyBCHForney Polynomial

/-- A progression of `δ - 1` roots of the binary generator with step coprime to the block
length gives weight at least `δ` for every nonzero message. -/
theorem bch_bound {E : Type*} [Field E] {k p : ℕ} (hp : p ≠ 0) (ι : ZMod 2 →+* E)
    {α : E} (hα : orderOf α = k + p.log2) (b c δ : ℕ) (hδ : 2 ≤ δ)
    (hcop : Nat.Coprime c (k + p.log2))
    (hroots : ∀ i < δ - 1, eval₂ ι (α ^ (b + i * c)) (polyOfCode p) = 0)
    {m : BitVec k} (hm : m ≠ 0#k) :
    δ ≤ weight (equivBitVec.symm (encode hp m)) := by
  have hn : 0 < k + p.log2 := Nat.add_pos_left (BitVec.length_pos_of_ne hm) _
  obtain ⟨hpow, hmin⟩ := (orderOf_eq_iff hn).mp hα
  have prim : IsPrimitiveRootOfOrder α (k + p.log2) :=
    ⟨hpow, fun i hi hlt => hmin i hlt hi⟩
  have ne : toZModSpace _ (equivBitVec.symm (encode hp m)) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (toZModSpace _).injective, Equiv.symm_apply_eq, equivBitVec_zero]
    intro h
    apply hm
    rw [← systematic hp m, h, BitVec.extractLsb'_zero]
  rw [← codeWordWeight_toZModSpace]
  exact bch_cyclic_minWeight_bound ι hn prim (polyOfCode p) b c δ hδ hcop hroots
    (encode_mem hp m) ne

/-- Certify the binary BCH bound using an irreducible modulus code `q`, an order
certificate for its root, and a cyclotomic coset cover of the required progression.
The generator code `p` need not itself be irreducible. -/
theorem bch_bound_of_coset_cover {k p q : ℕ} (hp : p ≠ 0) (b c δ : ℕ) (hδ : 2 ≤ δ)
    (hcop : Nat.Coprime c (k + p.log2)) (hirr : isIrreducibleCode q = true)
    {factors : List ℕ} (hf : ∀ a ∈ factors, a.Prime)
    (hord : checkOrder factors q (k + p.log2) = true)
    (reps : List ℕ) (d : ℕ)
    (checks : ∀ r ∈ reps, evalModCode p (powModCode 2 r q) q = 0)
    (cover : ∀ i : Fin (δ - 1), ∃ r ∈ reps, ∃ j : Fin d,
      b + i.val * c ≡ r * 2 ^ j.val [MOD k + p.log2])
    {m : BitVec k} (hm : m ≠ 0#k) :
    δ ≤ weight (equivBitVec.symm (encode hp m)) := by
  have : Fact (Irreducible (polyOfCode q)) := ⟨(isIrreducibleCode_iff q).mp hirr⟩
  have ord := orderOf_root_of_checkOrder hf hord
  have period : AdjoinRoot.root (polyOfCode q) ^ (k + p.log2) = 1 :=
    ord ▸ pow_orderOf_eq_one (AdjoinRoot.root (polyOfCode q))
  exact bch_bound hp (AdjoinRoot.of _) ord b c δ hδ hcop
    (eval₂_root_pow_of_coset_cover (AdjoinRoot.of _) rfl period reps d checks cover) hm

end Cslib.Code.BinaryCyclic
