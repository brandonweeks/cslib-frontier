/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.CyclicReedSolomon
public import CslibFrontier.Foundations.Data.Code.SystematicCyclic
public import CslibFrontier.Foundations.Data.Code.SystematicDistance

/-!
# Shortened systematic Reed–Solomon codes

Let a monic generator of degree `r` over a characteristic-two field vanish at the first `r`
positive powers of a primitive root of order `N`. The systematic register encoder with `k`
message symbols and `r` parity symbols realizes precisely the shortening of the length-`N`
evaluation code to the first `k + r` coordinates, in increasing coefficient order.

The proof uses the information set above the parity coordinates, so no enumeration or finite
field assumption is needed. For a nonempty message the minimum distance is exactly `r + 1`.
-/

public section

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
  refine ⟨m, eq_of_high ((hα.injective_pow_fin le_rfl).comp order.injective) order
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
    ((hα.injective_pow_fin le_rfl).comp Fin.revPerm.injective) (N - r)).trans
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
  bmForneyDecode_eq_of_mem_cyclicCodeOfGen (RingHom.id F) (Equiv.refl _) hα hn
    (b := 1) (t := t) (fun j hj => by rw [eval₂_id]; exact hroots j hj)
    (encode_mem_cyclicCodeOfGen hg hdeg m fits) h

end Cslib.Code.SystematicCyclic
