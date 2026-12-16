/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampWelch.Shortening
public import CslibFrontier.Foundations.Data.Code.ReedSolomonErasures
public import CslibFrontier.Foundations.Data.Code.ShortenedReedSolomon

/-!
# Systematic Reed–Solomon codes with leading shortening and trailing puncturing

In a length-`N` word, omit a known zero prefix, send all `k` message symbols, and send
only enough parity to make `n` transmitted symbols. The resulting code has distance
`n - k + 1` for nonempty messages. The same geometry supports two decoding conventions:
Berlekamp–Welch uses only retained evaluation points, while erasure-initialized
Berlekamp–Massey uses all points and counts punctures as erasures.
-/

public section

namespace Cslib.Code

/-- A length-`N` systematic code shortened to `k` data symbols and punctured to length `n`. -/
structure ReedSolomonLayout (N k n : ℕ) where
  /-- Number of parity symbols before puncturing. -/
  parity : ℕ
  /-- The data and all original parity symbols fit in the full word. -/
  fits : k + parity ≤ N
  /-- Only parity symbols may be punctured. -/
  data_le : k ≤ n
  /-- The transmitted block contains no padding. -/
  sent_le : n ≤ k + parity

namespace ReedSolomonLayout

variable {N k n : ℕ} (p : ReedSolomonLayout N k n) {F : Type*}

/-- Number of omitted leading zeros. -/
@[expose] def zeros := N - (k + p.parity)

theorem length_le : p.zeros + n ≤ N := by
  unfold zeros
  have := p.fits
  have := p.sent_le
  omega

/-- Twice the transmitted correction radius fits in the redundancy after puncturing. -/
theorem budget : 2 * ((n - k) / 2) + (N - p.parity) ≤ p.zeros + n := by
  unfold zeros
  have := p.fits
  have := p.data_le
  omega

/-- Select the transmitted interval between the zero prefix and the punctures. -/
@[expose] def project (c : Fin N → F) : Fin n → F :=
  c ∘ Fin.castLE p.length_le ∘ Fin.natAdd p.zeros

/-- Insert the known zeros, leaving the punctured tail absent. -/
@[expose] noncomputable def restore [Zero F] (w : Fin n → F) : Fin (p.zeros + n) → F :=
  extend (Fin.natAddEmb p.zeros) w

/-- Restoring a transmitted block recovers precisely the unpunctured prefix. -/
theorem restore_project [Zero F] {c : Fin N → F} (hz : ∀ i : Fin N, i.val < p.zeros → c i = 0) :
    p.restore (p.project c) = c ∘ Fin.castLE p.length_le := by
  refine funext (Fin.addCases (fun i => ?_) (fun i => ?_))
  · rw [Function.comp_apply, hz _ i.isLt]
    exact extend_of_notMem _ _ fun j => by simp [Fin.ext_iff]; omega
  · exact extend_emb (Fin.natAddEmb p.zeros) (p.project c) i

/-- Restore both omitted intervals with zeros, including placeholders at punctures. -/
@[expose] noncomputable def pad [Zero F] (w : Fin n → F) : Fin N → F :=
  extend (Fin.castLEEmb p.length_le) (p.restore w)

/-- Reading the transmitted interval after padding gives the original symbols. -/
theorem project_pad [Zero F] (w : Fin n → F) : p.project (p.pad w) = w := by
  funext i
  change extend (Fin.castLEEmb p.length_le) _ (Fin.castLEEmb p.length_le (Fin.natAdd p.zeros i)) = _
  rw [extend_emb]
  exact extend_emb (Fin.natAddEmb p.zeros) w i

/-- The omitted prefix and suffix of the padded word are zero. -/
theorem pad_outside [Zero F] (w : Fin n → F) (i : Fin N)
    (hi : i.val < p.zeros ∨ p.zeros + n ≤ i.val) : p.pad w i = 0 := by
  by_cases h : i.val < p.zeros + n
  · change extend (Fin.castLEEmb p.length_le) _
      (Fin.castLEEmb p.length_le ⟨i.val, h⟩) = _
    rw [extend_emb]
    exact extend_of_notMem (Fin.natAddEmb p.zeros) w fun j => by simp [Fin.ext_iff]; omega
  · exact extend_of_notMem _ _ fun j => by simp [Fin.ext_iff]; omega

/-- Compute a padded symbol by testing membership in the transmitted interval. -/
theorem pad_apply [Zero F] (w : Fin n → F) (i : Fin N) :
    p.pad w i = if h : p.zeros ≤ i.val ∧ i.val < p.zeros + n then
      w ⟨i.val - p.zeros, by omega⟩ else 0 := by
  split
  · rename_i h
    let j : Fin n := ⟨i.val - p.zeros, by omega⟩
    have hi : Fin.castLE p.length_le (Fin.natAdd p.zeros j) = i :=
      Fin.ext (Nat.add_sub_of_le h.1)
    exact (congrArg (p.pad w) hi.symm).trans (congrFun (p.project_pad w) j)
  · exact p.pad_outside w i (by omega)

/-- In the full word, the punctured tail joins the transmitted erasures. -/
@[expose] def erasures (E : Finset (Fin n)) : Finset (Fin N) :=
  let kept := Fin.castLEEmb p.length_le
  (Finset.univ.map kept)ᶜ ∪ E.map ((Fin.natAddEmb p.zeros).trans kept)

/-- The original redundancy pays for punctures before any transmitted erasures. -/
theorem card_erasures (E : Finset (Fin n)) :
    (p.erasures E).card = p.parity - (n - k) + E.card := by
  unfold erasures
  rw [card_erasures_shorten]
  have := p.fits
  have := p.data_le
  unfold zeros
  omega

/-- The zero prefix, transmitted block and punctured tail partition the full length. -/
theorem length_add_punctures : p.zeros + n + (p.parity - (n - k)) = N := by
  have := p.fits
  have := p.data_le
  have := p.sent_le
  unfold zeros
  omega

/-- In transmission order, padding inserts the leading zeros and one zero placeholder
per punctured symbol. Splitting the middle list with `List.ofFn_add` separates the
message and the transmitted parity. -/
theorem ofFn_pad [Zero F] (w : Fin n → F) :
    List.ofFn (p.pad w) = List.replicate p.zeros 0 ++ List.ofFn w ++
      List.replicate (p.parity - (n - k)) 0 := by
  refine List.ext_getElem (by simpa [Nat.add_assoc] using p.length_add_punctures.symm)
    fun i _ _ => ?_
  simp only [List.getElem_ofFn, p.pad_apply, List.getElem_append, List.length_append,
    List.length_replicate, List.length_ofFn, List.getElem_replicate]
  split_ifs <;> first | rfl | omega

/-- An enumeration starting with the punctured tail and then listing the shifted
transmitted erasures covers precisely the full erasure set. -/
theorem image_range_erasures {m : ℕ} (e : Fin m ↪ Fin n) (order : ℕ → Fin N)
    (tail : ∀ j < p.parity - (n - k), (order j).val = p.zeros + n + j)
    (sent : ∀ i : Fin m, (order (p.parity - (n - k) + i.val)).val = p.zeros + (e i).val) :
    (Finset.range (p.parity - (n - k) + m)).image order =
      p.erasures (Finset.univ.map e) := by
  have h := p.length_add_punctures
  ext i
  simp only [erasures, Finset.mem_union, Finset.mem_compl, Finset.mem_map, Finset.mem_univ,
    true_and, Finset.mem_image, Finset.mem_range, Function.Embedding.trans_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases ht : j < p.parity - (n - k)
    · left
      rintro ⟨a, ha⟩
      have eq : a.val = (order j).val := congrArg Fin.val ha
      rw [tail j ht] at eq
      omega
    · let b : Fin m := ⟨j - (p.parity - (n - k)), by omega⟩
      refine Or.inr ⟨e b, ⟨b, rfl⟩, Fin.ext ?_⟩
      have hb := sent b
      rw [show p.parity - (n - k) + b.val = j by unfold b; simp; omega] at hb
      exact hb.symm
  · rintro (hi | ⟨_, ⟨a, rfl⟩, rfl⟩)
    · have hl : p.zeros + n ≤ i.val := le_of_not_gt fun he => hi ⟨⟨i.val, he⟩, rfl⟩
      refine ⟨i.val - (p.zeros + n), by omega, Fin.ext ?_⟩
      rw [tail _ (by omega), Nat.add_sub_of_le hl]
    · exact ⟨_, Nat.add_lt_add_left a.isLt _, Fin.ext (sent a)⟩

/-- List punctured coordinates in increasing order, then transmitted erasures in the
order given by `e`. Indices past the end return the supplied padding coordinate. -/
@[expose] def erasureAt {m : ℕ} (e : Fin m ↪ Fin n) (pad : Fin N) (j : ℕ) : Fin N :=
  if _ : j < p.parity - (n - k) then
    ⟨N - p.parity + (n - k) + j, by have := p.fits; omega⟩
  else if _ : j < p.parity - (n - k) + m then
    let i : Fin m := ⟨j - (p.parity - (n - k)), by omega⟩
    ⟨N - p.parity - k + (e i).val, by
      have := p.fits
      have := p.sent_le
      have := (e i).isLt
      omega⟩
  else pad

/-- Taking as many entries as there are erasures visits every erased coordinate. -/
theorem image_range_erasureAt {m : ℕ} (e : Fin m ↪ Fin n) (pad : Fin N) :
    (Finset.range (p.erasures (Finset.univ.map e)).card).image (p.erasureAt e pad) =
      p.erasures (Finset.univ.map e) := by
  rw [p.card_erasures, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have := p.fits
  have := p.data_le
  apply p.image_range_erasures e
  · intro j hj
    simp only [erasureAt, dite_eq_left hj, zeros]
    omega
  · intro i
    simp [erasureAt, zeros]
    omega

/-- Padding does not change the count of errors outside the known erasures. -/
theorem card_disagreementsOutside_pad [Zero F] [DecidableEq F] (E : Finset (Fin n))
    (w : Fin n → F) {c : Fin N → F} (hz : ∀ i, i.val < p.zeros → c i = 0) :
    (disagreementsOutside (p.erasures E) (p.pad w) c).card =
      (disagreementsOutside E w (p.project c)).card := by
  exact (congrArg Finset.card (disagreementsOutside_shorten (Fin.castLEEmb p.length_le)
    (Fin.natAddEmb p.zeros) E w (c := c) (x := p.project c) (p.restore_project hz))).trans
      (Finset.card_map _)

/-- Charging the punctures as erasures in the padded word is equivalent to using
only the transmitted parity budget. The received word may contain errors at erasures. -/
theorem budget_pad_iff [Zero F] [DecidableEq F] (E : Finset (Fin n)) (w : Fin n → F)
    {c : Fin N → F} (hz : ∀ i, i.val < p.zeros → c i = 0) :
    2 * (disagreementsOutside (p.erasures E) (p.pad w) c).card + (p.erasures E).card ≤ p.parity ↔
      2 * (disagreementsOutside E w (p.project c)).card + E.card ≤ n - k := by
  rw [p.card_disagreementsOutside_pad E w hz, p.card_erasures]
  have := p.sent_le
  omega

/-- A decoder that counts all located positions, or returns zero on an unchanged word,
can recover the observed error count by subtracting the number of known erasures.
Natural subtraction also covers the unchanged case with nonempty erasures. -/
theorem correction_count_pad [Zero F] [DecidableEq F] (E : Finset (Fin n)) (w : Fin n → F)
    {c : Fin N → F} (hz : ∀ i, i.val < p.zeros → c i = 0) :
    (if p.pad w = c then 0 else
      (p.erasures E ∪ disagreementsOutside (p.erasures E) (p.pad w) c).card) -
      (p.erasures E).card = (disagreementsOutside E w (p.project c)).card := by
  rw [← p.card_disagreementsOutside_pad E w hz]
  split
  · subst c
    simp [disagreementsOutside]
  · rw [Finset.card_union_of_disjoint (disjoint_disagreementsOutside _ _ _),
      Nat.add_sub_cancel_left]

variable [Field F] {x : Fin N → F}

/-- Puncturing preserves the evaluation polynomial on retained points. -/
theorem restore_mem {c : Fin N → F} (hc : c ∈ reedSolomon x (N - p.parity))
    (hz : ∀ i : Fin N, i.val < p.zeros → c i = 0) :
    p.restore (p.project c) ∈ reedSolomon (x ∘ Fin.castLE p.length_le) (N - p.parity) := by
  obtain ⟨q, hq, eq⟩ := mem_reedSolomon.mp hc
  rw [p.restore_project hz, ← eq]
  exact eval_mem_reedSolomon _ hq

variable [DecidableEq F]

/-- A systematic family in the shortened subcode achieves the Singleton bound after
any number of trailing parity symbols are punctured. -/
theorem minDist_project (hx : Function.Injective x) (hk : 0 < k)
    {enc : (Fin k → F) → Fin N → F} (hc : ∀ m, enc m ∈ reedSolomon x (N - p.parity))
    (hz : ∀ m i, i.val < p.zeros → enc m i = 0)
    (hs : ∀ m i, p.project (enc m) (Fin.castLE p.data_le i) = m i) :
    minDist (Set.range (fun m => p.project (enc m))) = ((n - k + 1 : ℕ) : ℕ∞) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hd : Fintype.card (Fin (p.zeros + n)) - (N - p.parity) =
      Fintype.card (Fin n) - Fintype.card (Fin k) := by
    simp only [Fintype.card_fin]
    unfold zeros
    have := p.fits
    have := p.data_le
    omega
  have h := minDist_range_of_systematic_of_mem_shorten_reedSolomon
    (enc := fun m => p.project (enc m)) (Fin.castLEEmb p.data_le) hs
    (hx.comp (Fin.castLE_injective p.length_le)) (Fin.natAddEmb p.zeros) hd
    (fun m => p.restore_mem (hc m) (hz m))
  rwa [Fintype.card_fin, Fintype.card_fin] at h

/-- Accept a Berlekamp–Welch result only with the required zero prefix and message. -/
@[expose] def Decoded (x : Fin N → F) (w : Fin n → F) (m : Fin k → F) : Prop :=
  ∃ c, berlekampWelchEval (x ∘ Fin.castLE p.length_le) ((n - k) / 2) (N - p.parity)
      (p.restore w) = some c ∧
    (∀ i : Fin p.zeros, c (Fin.castAdd n i) = 0) ∧
    ∀ j : Fin k, c (Fin.natAdd p.zeros (Fin.castLE p.data_le j)) = m j

/-- The acceptance test is exact at the transmitted unique-decoding radius. -/
theorem decoded_iff (hx : Function.Injective x) {c : Fin N → F}
    (hc : c ∈ reedSolomon x (N - p.parity)) (hz : ∀ i, i.val < p.zeros → c i = 0)
    {m : Fin k → F} (hs : ∀ i, p.project c (Fin.castLE p.data_le i) = m i) (w : Fin n → F) :
    p.Decoded x w m ↔ hammingDist w (p.project c) ≤ (n - k) / 2 :=
  berlekampWelchEval_shortened_iff (hx.comp (Fin.castLE_injective p.length_le)) p.budget
    p.data_le (by unfold zeros; have := p.fits; omega) (p.restore_mem hc hz) hs w

/-- Recover the full word from transmitted errors and erasures. Only errors and erasures
among the transmitted positions count against the remaining `n - k` parity symbols. -/
theorem erasureBMDecode_project {b : ℕ} (hne : ∀ i, x i ≠ 0) (hx : Function.Injective x)
    {c : Fin N → F} (hc : ∀ j < p.parity, ∑ i, c i * x i ^ (b + j) = 0)
    (hz : ∀ i, i.val < p.zeros → c i = 0) {w : Fin n → F} {E : Finset (Fin n)}
    (h : 2 * (disagreementsOutside E w (p.project c)).card + E.card ≤ n - k) :
    erasureBMDecode x b p.parity (p.erasures E) (p.pad w) = c :=
  erasureBMDecode_eq hne hx hc ((p.budget_pad_iff E w hz).mpr h)

/-! ### Transmission in descending coefficient order -/

open BerlekampMasseyBCHForney SystematicReedSolomon

variable [CharP F 2] {α : F} (hα : IsPrimitiveRootOfOrder α N)

include hα

/-- Removing the known zero prefix and puncturing the parity tail of the cyclic
encoder gives a code meeting the Singleton bound at the transmitted length. -/
theorem minDist_project_encode (hk : 0 < k) :
    minDist (Set.range (fun m : Fin k → F => p.project (encode N α p.parity m))) =
      ((n - k + 1 : ℕ) : ℕ∞) := by
  have spec (m : Fin k → F) := (encode_eq_iff hα m p.fits _).mp rfl
  exact p.minDist_project (hα.injective_pow_perm Fin.revPerm) hk
    (enc := encode N α p.parity)
    (fun m => (spec m).1) (fun m => (spec m).2.1) (fun m => (spec m).2.2)

/-- Berlekamp–Welch accepts the message exactly within half the transmitted
redundancy, with the evaluation points in descending order. -/
theorem decoded_project_encode_iff (w : Fin n → F) (m : Fin k → F) :
    p.Decoded (fun i => α ^ i.rev.val) w m ↔
      hammingDist w (p.project (encode N α p.parity m)) ≤ (n - k) / 2 := by
  obtain ⟨hc, hz, hs⟩ := (encode_eq_iff hα m p.fits _).mp rfl
  exact p.decoded_iff (hα.injective_pow_perm Fin.revPerm) hc hz hs w

/-- Erasure-initialized Berlekamp–Massey restores the full cyclic codeword, including
punctured parity. Only transmitted errors and erasures consume the remaining budget. -/
theorem erasureBMDecode_project_encode (w : Fin n → F) (m : Fin k → F) (E : Finset (Fin n))
    (budget : 2 * (disagreementsOutside E w (p.project (encode N α p.parity m))).card +
      E.card ≤ n - k) :
    erasureBMDecode (fun i : Fin N => α ^ i.rev.val) 1 p.parity (p.erasures E) (p.pad w) =
      encode N α p.parity m :=
  p.erasureBMDecode_project (hα.pow_perm_ne_zero Fin.revPerm)
    (hα.injective_pow_perm Fin.revPerm) (syndromes_encode hα m p.fits)
    ((encode_eq_iff hα m p.fits _).mp rfl).2.1 budget

end ReedSolomonLayout

end Cslib.Code
