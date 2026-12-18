/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.CyclicReedSolomon
public import CslibFrontier.Foundations.Data.Code.ErrorsAndErasures
public import CslibFrontier.Foundations.Data.Code.SystematicCyclic
public import CslibFrontier.Foundations.Data.Code.SystematicDistance
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Shortened systematic Reed–Solomon codes

Let a monic generator of degree `r` over a characteristic-two field vanish at the first `r`
positive powers of a primitive root of order `N`. The systematic register encoder with `k`
message symbols and `r` parity symbols realizes precisely the shortening of the length-`N`
evaluation code to the first `k + r` coordinates, in increasing coefficient order.

The proof uses the information set above the parity coordinates, so no enumeration or finite
field assumption is needed. For a nonempty message the minimum distance is exactly `r + 1`.

`SystematicReedSolomon.encode` constructs the generator from the primitive root. In transmission
order a codeword is uniquely determined by its zero prefix and the message that follows it.
`SystematicReedSolomon.encode_eq_iff` characterizes the output even for an empty message or
zero parity symbols. In the presence of erasures, two candidate messages must agree when
the erasures and the two observed error counts together fit within the parity budget.
-/

public section

namespace Cslib.Code.BerlekampMasseyBCHForney.IsPrimitiveRootOfOrder

variable {F : Type*} [Field F] {N : ℕ} {α : F}

/-- Reordering a full period of evaluation points preserves distinctness. -/
theorem injective_pow_perm (hα : IsPrimitiveRootOfOrder α N) (order : Equiv.Perm (Fin N)) :
    Function.Injective (fun i => α ^ (order i).val) :=
  (hα.injective_pow_fin le_rfl).comp order.injective

/-- Every evaluation point in a reordered period is nonzero, including the
constant power at the start of the original order. -/
theorem pow_perm_ne_zero (hα : IsPrimitiveRootOfOrder α N) (order : Equiv.Perm (Fin N))
    (i : Fin N) : α ^ (order i).val ≠ 0 :=
  pow_ne_zero _ (hα.ne_zero (Nat.zero_lt_of_lt i.isLt))

end Cslib.Code.BerlekampMasseyBCHForney.IsPrimitiveRootOfOrder

namespace Cslib.Code.SystematicCyclic

open Finset Polynomial BerlekampMasseyBCHForney

variable {F : Type*} {k n N r : ℕ}

/-- Extending an encoded word by high zero symbols is the same as encoding into the longer
ambient word. The register never sees the padding. -/
theorem extend_encode [Semiring F] (taps : Fin r → F) (m : Fin k → F)
    (fits : k + r ≤ n) (hn : n ≤ N) :
    extend (Fin.castLEEmb hn) (encode n taps m) = encode N taps m := by
  ext i
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val, hi⟩
    exact (extend_emb (Fin.castLEEmb hn) (encode n taps m) j).trans rfl
  rw [encode_zero_of_le taps m i (by omega)]
  apply extend_of_notMem
  intro j h
  exact hi (h ▸ show ((Fin.castLEEmb hn) j).val < n from j.isLt)

/-- The parity positions are the only coordinates outside the information set. -/
private theorem eq_of_high [Field F] {x : Fin N → F} (hx : Function.Injective x)
    (order : Equiv.Perm (Fin N)) {c d : Fin N → F}
    (hc : c ∈ reedSolomon x (N - r)) (hd : d ∈ reedSolomon x (N - r))
    (h : ∀ i, r ≤ (order i).val → c i = d i) : c = d := by
  let pos : Fin (N - r) → Fin N := fun i => order.symm ⟨i.val + r, by omega⟩
  have inj : Function.Injective pos := by
    intro i j he
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (order.symm.injective he)))
  apply eq_of_eqOn_reedSolomon (S := univ.image pos) hx.injOn _ hc hd
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact h _ (by simp [pos])
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]

variable [Field F] [CharP F 2] {α : F} {g : F[X]}
    (hα : IsPrimitiveRootOfOrder α N) (hg : g.Monic) (hd : g.degree = r)
    (roots : ∀ j < r, eval (α ^ (1 + j)) g = 0)

include hα hg hd roots

/-- In any common coordinate order the full systematic encoder realizes the entire evaluation
code. The message is read off at the inverse permutation of the high coefficients. -/
theorem range_encode_eq_reedSolomon (hr : r ≤ N) (order : Equiv.Perm (Fin N)) :
    Set.range (fun m : Fin (N - r) → F =>
      encode N (fun i : Fin r => g.coeff i) m ∘ order) =
      (reedSolomon (fun i => α ^ (order i).val) (N - r) : Set (Fin N → F)) := by
  have fits : N - r + r ≤ N := by omega
  have mem (m : Fin (N - r) → F) :=
    mem_reedSolomon_of_mem_cyclicCodeOfGen hα order hr roots
      (encode_mem_cyclicCodeOfGen hg hd m fits)
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr mem) fun c hc => ?_
  let m : Fin (N - r) → F := fun j => c (order.symm ⟨j.val + r, by omega⟩)
  refine ⟨m, eq_of_high (hα.injective_pow_perm order) order
    (mem m) hc ?_⟩
  intro i hi
  let j : Fin (N - r) := ⟨(order i).val - r, by omega⟩
  have pos : (⟨j.val + r, by omega⟩ : Fin N) = order i := Fin.ext (Nat.sub_add_cancel hi)
  change encode N _ m (order i) = c i
  have hs := encode_systematic (fun i : Fin r => g.coeff i) m fits j
  rw [pos] at hs
  exact hs.trans (by unfold m; rw [pos, Equiv.symm_apply_apply])

/-- In transmission order the evaluation points run from `α ^ (N - 1)` down to `1`.
The initial zero symbols of a shortened message are part of this length-`N` word. -/
theorem encodeTransmission_mem_reedSolomon (m : Fin k → F) (fits : k + r ≤ N) :
    encodeTransmission N g r m ∈ reedSolomon (fun i : Fin N => α ^ i.rev.val) (N - r) := by
  rw [encodeTransmission_eq hg hd m fits]
  exact mem_reedSolomon_of_mem_cyclicCodeOfGen hα Fin.revPerm (by omega : r ≤ N) roots
    (encode_mem_cyclicCodeOfGen hg hd _ fits)

/-- With no shortening, sending the message first realizes the full evaluation code. -/
theorem range_encodeTransmission (hr : r ≤ N) :
    Set.range (encodeTransmission (k := N - r) N g r) =
      (reedSolomon (fun i : Fin N => α ^ i.rev.val) (N - r) : Set (Fin N → F)) := by
  have rev : Function.Surjective (fun m : Fin (N - r) → F => m ∘ Fin.rev) :=
    fun m => ⟨m ∘ Fin.rev, funext fun i => congrArg m (Fin.rev_rev i)⟩
  refine Eq.trans ?_ (range_encode_eq_reedSolomon hα hg hd roots hr Fin.revPerm)
  refine Eq.trans ?_ (rev.range_comp _)
  exact congrArg Set.range (funext fun m => encodeTransmission_eq hg hd m (by omega))

/-- Even with a leading zero prefix, distinct messages differ in at least one more
position than the parity count. This includes the case of zero parity symbols. -/
theorem le_hammingDist_encodeTransmission [DecidableEq F] (fits : k + r ≤ N)
    (a b : Fin k → F) (hab : a ≠ b) :
    r + 1 ≤ hammingDist (encodeTransmission N g r a) (encodeTransmission N g r b) := by
  have bound := (le_minDist_reedSolomon
    (hα.injective_pow_perm Fin.revPerm) (N - r)).trans
    (minDist_le_hammingDist (encodeTransmission_mem_reedSolomon hα hg hd roots a fits)
      (encodeTransmission_mem_reedSolomon hα hg hd roots b fits)
      ((encodeTransmission_injective hg hd fits).ne hab))
  rwa [Fintype.card_fin, Nat.sub_sub_self (show r ≤ N by omega), Nat.cast_le] at bound

/-- The range in coefficient order is exactly the shortening to the low coordinates. -/
theorem range_encode_eq_shorten (len : k + r = n) (hn : n ≤ N) :
    Set.range (encode (k := k) n (fun i : Fin r => g.coeff i)) =
      shorten (reedSolomon (fun i : Fin N => α ^ i.val) (N - r) : Set (Fin N → F))
        (Fin.castLEEmb hn) := by
  have mem (m : Fin k → F) :=
    mem_reedSolomon_of_mem_cyclicCodeOfGen hα (Equiv.refl _) (by omega : r ≤ N) roots
      (encode_mem_cyclicCodeOfGen hg hd m (len.le.trans hn))
  ext c
  rw [mem_shorten]
  constructor
  · rintro ⟨m, rfl⟩
    rw [extend_encode _ _ len.le hn]
    exact mem m
  intro hc
  let m : Fin k → F := fun j => c ⟨j.val + r, by omega⟩
  refine ⟨m, extend_injective (Fin.castLEEmb hn) ?_⟩
  rw [extend_encode _ _ len.le hn]
  apply eq_of_high (hα.injective_pow_fin le_rfl) (Equiv.refl _) (mem m) hc
  intro i hi
  change r ≤ i.val at hi
  by_cases h : i.val < n
  · let j : Fin k := ⟨i.val - r, by omega⟩
    have pos : (⟨j.val + r, by omega⟩ : Fin N) = i := Fin.ext (Nat.sub_add_cancel hi)
    have hs := encode_systematic (fun i : Fin r => g.coeff i) m (len.le.trans hn) j
    rw [pos] at hs
    refine hs.trans ?_
    exact (extend_emb (Fin.castLEEmb hn) c ⟨j.val + r, by omega⟩).symm.trans
      (congrArg _ pos)
  rw [Equiv.refl_apply, encode_zero_of_le _ _ i (by omega)]
  symm
  apply extend_of_notMem
  intro j he
  exact h (he ▸ show ((Fin.castLEEmb hn) j).val < n from j.isLt)

/-- Shortening a systematic Reed–Solomon encoder preserves its exact distance whenever
at least one message symbol remains. -/
theorem minDist_range_encode [DecidableEq F] (hk : 0 < k) (len : k + r = n) (hn : n ≤ N) :
    minDist (Set.range (encode (k := k) n (fun i : Fin r => g.coeff i))) =
      ((r + 1 : ℕ) : ℕ∞) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let pos : Fin k ↪ Fin n := ⟨fun i => ⟨i.val + r, by omega⟩,
    fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩
  have hcard : Fintype.card (Fin n) - Fintype.card (Fin k) = r := by
    rw [Fintype.card_fin, Fintype.card_fin, ← len, Nat.add_sub_cancel_left]
  have h := range_encode_eq_shorten hα hg hd roots len hn
  have he := minDist_range_of_systematic_of_mem_shorten_reedSolomon
    (enc := encode (k := k) n (fun i : Fin r => g.coeff i)) pos
    (fun m => encode_systematic _ m len.le) (hα.injective_pow_fin le_rfl)
    (d := N - r) (Fin.castLEEmb hn)
    (by rw [hcard, Fintype.card_fin, Nat.sub_sub_self (show r ≤ N by omega)])
    (fun m => (mem_shorten _ _ _).mp (h ▸ Set.mem_range_self m))
  rwa [hcard] at he

omit hd roots in
/-- For even redundancy, the Forney decoder recovers a shortened register word directly.
Errors in the message and parity positions count toward the same bound. -/
theorem bmForneyDecode_encode [DecidableEq F] {t : ℕ} (hdeg : g.degree = ↑(2 * t))
    (hroots : ∀ j < 2 * t, eval (α ^ (1 + j)) g = 0)
    (m : Fin k → F) (fits : k + 2 * t ≤ n) (hn : n ≤ N) {rx : Fin n → F}
    (h : hammingDist rx (encode n (fun i : Fin (2 * t) => g.coeff i) m) ≤ t) :
    bmForneyDecode (fun i : Fin n => α ^ i.val) 1 t rx =
      encode n (fun i : Fin (2 * t) => g.coeff i) m :=
  bmForneyDecode_eq_of_mem_cyclicCodeOfGen_of_hammingDist_le (RingHom.id F) (Equiv.refl _) hα hn
    (b := 1) (t := t) (fun j hj => by rw [eval₂_id]; exact hroots j hj)
    (encode_mem_cyclicCodeOfGen hg hdeg m fits) h

end Cslib.Code.SystematicCyclic

namespace Cslib.Code.SystematicReedSolomon

open Polynomial SystematicCyclic BerlekampMasseyBCHForney

variable {F : Type*} [Field F] {N k r : ℕ}

/-- The narrow-sense generator with roots indexed by the first `r` positive powers of `α`.
The product counts factors with multiplicity even when the powers repeat. -/
@[expose] noncomputable def generator (α : F) (r : ℕ) : F[X] :=
  Lagrange.nodal (Finset.range r) fun j => α ^ (1 + j)

theorem degree_generator (α : F) (r : ℕ) : (generator α r).degree = r := by
  rw [generator, Lagrange.degree_nodal, Finset.card_range]

theorem eval_generator (α : F) {j : ℕ} (hj : j < r) :
    eval (α ^ (1 + j)) (generator α r) = 0 :=
  Lagrange.eval_nodal_at_node (v := fun i => α ^ (1 + i)) (Finset.mem_range.mpr hj)

variable [CharP F 2] {α : F}

/-- Encode in transmission order with `r` parity symbols. When `k + r ≤ N`, the first
`N - (k + r)` positions are known zeros and the last `r` positions hold parity. -/
@[expose] noncomputable def encode (N : ℕ) (α : F) (r : ℕ) (m : Fin k → F) : Fin N → F :=
  encodeTransmission N (generator α r) r m

variable (hα : IsPrimitiveRootOfOrder α N) (m : Fin k → F)

include hα

/-- The encoder gives the unique evaluation codeword with the prescribed prefix and message.
The evaluation points run from `α ^ (N - 1)` down to `1`. -/
theorem encode_eq_iff (fits : k + r ≤ N) (c : Fin N → F) :
    encode N α r m = c ↔
      c ∈ reedSolomon (fun i : Fin N => α ^ i.rev.val) (N - r) ∧
      (∀ i : Fin N, i.val < N - (k + r) → c i = 0) ∧
      ∀ i : Fin k, c ⟨N - (k + r) + i.val, by omega⟩ = m i := by
  have hd := degree_generator α r
  have hg : (generator α r).Monic := Lagrange.nodal_monic
  have mem := encodeTransmission_mem_reedSolomon hα hg hd (fun _ => eval_generator α) m fits
  have hz := encodeTransmission_zero hg hd m fits
  have hs := encodeTransmission_systematic hg hd m fits
  constructor
  · rintro rfl
    exact ⟨mem, hz, hs⟩
  rintro ⟨hc, hzero, hdata⟩
  apply eq_of_high (hα.injective_pow_perm Fin.revPerm) Fin.revPerm mem hc
  intro i hi
  change r ≤ i.rev.val at hi
  rw [Fin.val_rev] at hi
  by_cases h : i.val < N - (k + r)
  · exact (hz i h).trans (hzero i h).symm
  let j : Fin k := ⟨i.val - (N - (k + r)), by omega⟩
  have pos : (⟨N - (k + r) + j.val, by omega⟩ : Fin N) = i := Fin.ext (by dsimp [j]; omega)
  have he := (hs j).trans (hdata j).symm
  rwa [pos] at he

/-- Every check needed by the consecutive-syndrome decoder vanishes on the padded word. -/
theorem syndromes_encode (fits : k + r ≤ N) :
    ∀ j < r, ∑ i : Fin N, encode N α r m i * (α ^ i.rev.val) ^ (1 + j) = 0 :=
  (mem_reedSolomon_iff_syndromes_of_pow_eq_one
    (hα.injective_pow_perm Fin.revPerm)
    (fun i => hα.pow_pow_eq_one i.rev.val) (show r ≤ N by omega) _).mp
      ((encode_eq_iff hα m fits _).mp rfl).1

variable [DecidableEq F]

/-- Erased positions count once. The two candidates may have different numbers of errors
on the remaining coordinates. This also covers a shortened message in the padded word. -/
theorem eq_of_errors_and_erasures (fits : k + r ≤ N) {a b : Fin k → F}
    {w : Fin N → F} {E : Finset (Fin N)}
    (budget : E.card + ((disagreementsOutside E w (encode N α r a)).card +
      (disagreementsOutside E w (encode N α r b)).card) ≤ r) : a = b := by
  by_contra h
  have lower := le_hammingDist_encodeTransmission hα
    (show (generator α r).Monic from Lagrange.nodal_monic) (degree_generator α r)
    (fun _ => eval_generator α) fits a b h
  exact (Nat.not_succ_le_self r)
    (lower.trans ((hammingDist_le_card_erasures_add E w _ _).trans budget))

/-- With even redundancy, Forney correction followed by extraction of the systematic
coordinates recovers every message within half the redundancy in transmission order. -/
theorem bmForneyDecode_message {t : ℕ} (fits : k + 2 * t ≤ N) {w : Fin N → F}
    (h : hammingDist w (encode N α (2 * t) m) ≤ t) :
    bmForneyDecode (fun i : Fin N => α ^ i.rev.val) 1 t w ∘
      (fun i : Fin k => (⟨N - (k + 2 * t) + i.val, by omega⟩ : Fin N)) = m := by
  have checks := syndromes_encode hα m fits
  have dec := bmForneyDecode_eq_of_hammingDist_le
    (loc := fun i : Fin N => α ^ i.rev.val) (b := 1)
    (hα.pow_perm_ne_zero Fin.revPerm)
    (hα.injective_pow_perm Fin.revPerm)
    (fun j => checks j.val j.isLt) h
  rw [dec]
  exact funext ((encode_eq_iff hα m fits _).mp rfl).2.2

end Cslib.Code.SystematicReedSolomon
