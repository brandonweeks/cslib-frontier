/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampWelch.Compute
public import CslibFrontier.Foundations.Data.Code.Linear

/-!
# Berlekamp–Welch decoding after shortening

Zero-extend a received word at the known shortened coordinates and decode at the retained
evaluation points. Agreement with a candidate on any information set is equivalent to the
transmitted symbols being within the decoding radius. The information set may include both
known zeros and systematic symbols.

Punctured coordinates are omitted from the evaluation points before applying the theorem.
They do not contribute to the distance, and the decoding budget uses the remaining length.
-/

public section

namespace Cslib.Code

open Finset

variable {F : Type*} [Field F] [DecidableEq F] {n k e : ℕ}

/-- A successful decoding that agrees with a zero-extended candidate on at least `k` distinct
coordinates is equivalent to distance at most `e` on the transmitted coordinates alone. -/
theorem berlekampWelchEval_eqOn_extend_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : Fin n → F} (hinj : Function.Injective α) (budget : 2 * e + k ≤ n)
    (emb : ι ↪ Fin n) (info : κ ↪ Fin n) (size : k ≤ Fintype.card κ)
    {x : ι → F} (hx : extend emb x ∈ reedSolomon α k) (w : ι → F) :
    (∃ c, berlekampWelchEval α e k (extend emb w) = some c ∧
      ∀ i, c (info i) = extend emb x (info i)) ↔ hammingDist w x ≤ e := by
  constructor
  · rintro ⟨c, hc, hi⟩
    obtain ⟨hmem, hdist⟩ := berlekampWelchEval_mem_reedSolomon hc
    have eq : c = extend emb x := by
      apply eq_of_eqOn_reedSolomon (S := univ.image info) hinj.injOn _ hmem hx
      · intro j hj
        obtain ⟨i, _, rfl⟩ := mem_image.mp hj
        exact hi i
      · rwa [card_image_of_injective _ info.injective, card_univ]
    rwa [eq, hammingDist_extend] at hdist
  · intro h
    exact ⟨_, berlekampWelchEval_eq_some_of_mem_reedSolomon hinj budget hx
      (by rwa [hammingDist_extend]), fun _ => rfl⟩

/-- With `z` known leading zeros and `m` systematic symbols, accepting a message requires
both a zero prefix and the claimed message after decoding. This test is exact whenever
these coordinates determine the evaluation polynomial. -/
theorem berlekampWelchEval_shortened_iff {z m : ℕ} {α : Fin (z + n) → F}
    (hinj : Function.Injective α) (budget : 2 * e + k ≤ z + n)
    (fits : m ≤ n) (size : k ≤ z + m) {x : Fin n → F}
    (hx : extend (Fin.natAddEmb z) x ∈ reedSolomon α k) {d : Fin m → F}
    (hs : ∀ i, x (Fin.castLE fits i) = d i) (w : Fin n → F) :
    (∃ c, berlekampWelchEval α e k (extend (Fin.natAddEmb z) w) = some c ∧
      (∀ i : Fin z, c (Fin.castAdd n i) = 0) ∧
      ∀ j : Fin m, c (Fin.natAdd z (Fin.castLE fits j)) = d j) ↔ hammingDist w x ≤ e := by
  let info := Fin.castLEEmb (Nat.add_le_add_left fits z)
  have hz (i : Fin z) : extend (Fin.natAddEmb z) x (Fin.castAdd n i) = 0 :=
    extend_of_notMem _ _ fun j => by simp [Fin.ext_iff]; omega
  have hd (j : Fin m) : extend (Fin.natAddEmb z) x (Fin.natAdd z (Fin.castLE fits j)) = d j :=
    (extend_emb (Fin.natAddEmb z) x _).trans (hs j)
  rw [← berlekampWelchEval_eqOn_extend_iff hinj budget (Fin.natAddEmb z) info
    (by rwa [Fintype.card_fin]) hx w]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hzero, hdata⟩
    exact Fin.addCases (fun i => (hzero i).trans (hz i).symm)
      (fun j => (hdata j).trans (hd j).symm)
  · intro h
    exact ⟨fun i => (h (Fin.castAdd m i)).trans (hz i),
      fun j => (h (Fin.natAdd z j)).trans (hd j)⟩

end Cslib.Code
