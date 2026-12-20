/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Parameterized String Equivalence and Baker's `prev` Encoding

In Baker's parameterized pattern-matching model (`[Baker1996]`, Section 2), a *p-string* is a word
over the disjoint union `σ ⊕ α` of a static (constant) alphabet `σ` and a parameter alphabet `α`.
Two equal-length p-strings match when static characters agree identically at every position and
parameter characters match via a consistent bijection. When `σ` is empty (all positions are
parameters, as in `[AmirFarachMuthukrishnan1994]` and monoalphabetic substitution "isomorphs" in
cryptanalysis), p-matching reduces to preservation of pairwise character equalities.

Baker's transformation `pPrevEncode` replaces the first occurrence of each parameter by `0` and
each subsequent occurrence by the index distance to its most recent occurrence, leaving static
symbols unchanged. Two p-strings p-match if and only if their `prev` encodings are equal, even
across distinct parameter types `α` and `β`. Restricting to a suffix `t.drop s` clips any
parameter distance exceeding the local offset `k` to `0` (`pClipPrev`).

## Main definitions

* `Cslib.Algorithms.Lean.ParameterizedMatching.IsPMatch`: parameterized match relation between
  `List (σ ⊕ α)` and `List (σ ⊕ β)`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.pPrevEncode`: Baker's `prev` encoding into
  `List (σ ⊕ ℕ)`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.pClipPrev`: window-horizon clipping of a `prev`
  code at local offset `k`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.IsIsomorph`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.prevEncode`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.clipPrev`: pure-parameter specializations on
  `List α` and `List ℕ`.

## Main results

* `Cslib.Algorithms.Lean.ParameterizedMatching.isPMatch_iff_exists_equiv`: `IsPMatch u v` holds
  iff there is a bijection between active parameters `{a // .inr a ∈ u}` and `{b // .inr b ∈ v}`
  mapping `u` to `v` while fixing static symbols.
* `Cslib.Algorithms.Lean.ParameterizedMatching.isPMatch_iff_exists_perm`: over a shared parameter
  type `α` (finite or infinite), `IsPMatch u v` holds iff some global permutation
  `π : Equiv.Perm α` satisfies `u.map (Sum.map id π) = v` (`[Baker1996]`, Section 2).
* `Cslib.Algorithms.Lean.ParameterizedMatching.pPrevEncode_eq_iff_isPMatch`:
  `pPrevEncode u = pPrevEncode v ↔ IsPMatch u v` (`[Baker1996]`, Section 2).
* `Cslib.Algorithms.Lean.ParameterizedMatching.getElem_pPrevEncode_drop`:
  `(pPrevEncode (t.drop s))[k] = pClipPrev ((pPrevEncode t)[s + k]) k` for `s + k < t.length`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.prevEncode_eq_iff_isIsomorph`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.isIsomorph_iff_exists_perm`, and
  `Cslib.Algorithms.Lean.ParameterizedMatching.isIsomorph_of_injOn_map`: pure-parameter
  counterparts.

## References

* [B. S. Baker, *Parameterized Pattern Matching: Algorithms and Applications*][Baker1996],
  Section 2
* [A. Amir, M. Farach, and S. Muthukrishnan, *Alphabet Dependence in Parameterized
  Matching*][AmirFarachMuthukrishnan1994]
-/

public section

namespace Cslib.Algorithms.Lean.ParameterizedMatching

/-! ## Parameterized equivalence (`IsPMatch`) -/

/-- Two p-strings `u : List (σ ⊕ α)` and `v : List (σ ⊕ β)` p-match when they have the same
length, static symbols from `σ` agree at every position, and pairwise symbol equalities match at
all position pairs (`[Baker1996]`, Section 2). -/
@[expose] def IsPMatch {σ α β : Type*} (u : List (σ ⊕ α)) (v : List (σ ⊕ β)) : Prop :=
  u.length = v.length ∧
    (∀ (i : ℕ) (c : σ), u[i]? = some (.inl c) ↔ v[i]? = some (.inl c)) ∧
    (∀ i j : ℕ, u[i]? = u[j]? ↔ v[i]? = v[j]?)

namespace IsPMatch

@[refl]
theorem refl {σ α : Type*} (u : List (σ ⊕ α)) : IsPMatch u u :=
  ⟨rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

@[symm]
theorem symm {σ α β : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} (h : IsPMatch u v) :
    IsPMatch v u :=
  ⟨h.1.symm, fun i c => (h.2.1 i c).symm, fun i j => (h.2.2 i j).symm⟩

theorem trans {σ α β γ : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} {w : List (σ ⊕ γ)}
    (h₁ : IsPMatch u v) (h₂ : IsPMatch v w) : IsPMatch u w :=
  ⟨h₁.1.trans h₂.1, fun i c => (h₁.2.1 i c).trans (h₂.2.1 i c),
    fun i j => (h₁.2.2 i j).trans (h₂.2.2 i j)⟩

@[simp]
theorem nil_iff_nil {σ α β : Type*} {v : List (σ ⊕ β)} :
    IsPMatch ([] : List (σ ⊕ α)) v ↔ v = [] :=
  ⟨fun h => List.eq_nil_of_length_eq_zero h.1.symm, fun h => h ▸ ⟨rfl, by simp, by simp⟩⟩

theorem drop {σ α β : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} (h : IsPMatch u v) (k : ℕ) :
    IsPMatch (u.drop k) (v.drop k) := by
  refine ⟨by simp only [List.length_drop, h.1], fun i c => ?_, fun i j => ?_⟩
  · simpa only [List.getElem?_drop] using h.2.1 (k + i) c
  · simpa only [List.getElem?_drop] using h.2.2 (k + i) (k + j)

theorem take {σ α β : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} (h : IsPMatch u v) (k : ℕ) :
    IsPMatch (u.take k) (v.take k) := by
  refine ⟨by simp only [List.length_take, h.1], fun i c => ?_, fun i j => ?_⟩
  · rw [List.getElem?_take, List.getElem?_take]
    split_ifs
    · exact h.2.1 i c
    · simp
  · rw [List.getElem?_take, List.getElem?_take, List.getElem?_take, List.getElem?_take]
    split_ifs
    · exact h.2.2 i j
    · rw [List.getElem?_eq_none_iff, List.getElem?_eq_none_iff, h.1]
    · rw [eq_comm (a := none), eq_comm (a := none),
        List.getElem?_eq_none_iff, List.getElem?_eq_none_iff, h.1]
    · simp

/-- Under `IsPMatch u v`, a position in `u` holds a parameter iff the corresponding position in
`v` holds a parameter. -/
theorem isRight_iff {σ α β : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} (h : IsPMatch u v)
    {i : ℕ} (hi : i < u.length) :
    (u[i]'hi).isRight = (v[i]'(h.1 ▸ hi)).isRight := by
  have hv : i < v.length := h.1 ▸ hi
  rcases hu : u[i]'hi with c | a
  · have hc : v[i]? = some (.inl c) :=
      (h.2.1 i c).mp (by rw [List.getElem?_eq_getElem hi, hu])
    rw [List.getElem?_eq_getElem hv, Option.some.injEq] at hc
    simp only [hc, Sum.isRight_inl]
  · rcases hv_eq : v[i]'hv with c | b
    · have hc : u[i]? = some (.inl c) :=
        (h.2.1 i c).mpr (by rw [List.getElem?_eq_getElem hv, hv_eq])
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hc
      cases hu.symm.trans hc
    · rfl

end IsPMatch

/-! ### Decidability of `IsPMatch` -/

/-- Executable Boolean check for `IsPMatch`, exposed for kernel `decide` evaluation in downstream
`module` clients. -/
@[expose] def decidePMatch {σ α β : Type*} [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (u : List (σ ⊕ α)) (v : List (σ ⊕ β)) : Bool :=
  decide (u.length = v.length) &&
    (List.range u.length).all (fun i =>
      match u[i]?, v[i]? with
      | some (.inl c₁), some (.inl c₂) => decide (c₁ = c₂)
      | some (.inr _), some (.inr _) => true
      | _, _ => false) &&
    (List.range u.length).all (fun i =>
      (List.range u.length).all (fun j =>
        decide (u[i]? = u[j]?) == decide (v[i]? = v[j]?)))

theorem decidePMatch_eq_true_iff {σ α β : Type*} [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (u : List (σ ⊕ α)) (v : List (σ ⊕ β)) :
    decidePMatch u v = true ↔ IsPMatch u v := by
  unfold decidePMatch IsPMatch
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hlen, hstat⟩, hpair⟩
    refine ⟨hlen, fun i c => ?_, fun i j => ?_⟩
    · by_cases hi : i < u.length
      · have hv : i < v.length := hlen ▸ hi
        have hs := hstat i hi
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hv] at hs ⊢
        simp only [Option.some.injEq]
        rcases hui : u[i]'hi with c₁ | a <;> rcases hvi : v[i]'hv with c₂ | b
        · simp only [hui, hvi, decide_eq_true_eq] at hs
          simp [hs]
        · simp only [hui, hvi, Bool.false_eq_true] at hs
        · simp only [hui, hvi, Bool.false_eq_true] at hs
        · simp
      · have hu : u[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
        have hv : v[i]? = none := List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hi)
        simp only [hu, hv, reduceCtorEq]
    · by_cases hi : i < u.length
      · by_cases hj : j < u.length
        · exact decide_eq_decide.mp (hpair i hi j hj)
        · have hu_j : u[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hj)
          have hv_j : v[j]? = none := List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hj)
          rw [hu_j, hv_j, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi)]
          simp
      · have hu_i : u[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
        have hv_i : v[i]? = none := List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hi)
        rw [hu_i, hv_i]
        by_cases hj : j < u.length
        · rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hlen ▸ hj)]
          simp
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj),
            List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hj)]
          simp
  · rintro ⟨hlen, hstat, hpair⟩
    refine ⟨⟨hlen, fun i hi => ?_⟩, fun i _ j _ => ?_⟩
    · have hv : i < v.length := hlen ▸ hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hv]
      rcases hui : u[i]'hi with c₁ | a <;> rcases hvi : v[i]'hv with c₂ | b
      · have hc := (hstat i c₁).mp (by rw [List.getElem?_eq_getElem hi, hui])
        rw [List.getElem?_eq_getElem hv, hvi, Option.some.injEq, Sum.inl.injEq] at hc
        simp only [decide_eq_true_eq, hc.symm]
      · have hc := (hstat i c₁).mp (by rw [List.getElem?_eq_getElem hi, hui])
        rw [List.getElem?_eq_getElem hv, hvi] at hc
        cases hc
      · have hc := (hstat i c₂).mpr (by rw [List.getElem?_eq_getElem hv, hvi])
        rw [List.getElem?_eq_getElem hi, hui] at hc
        cases hc
      · rfl
    · exact decide_eq_decide.mpr (hpair i j)

instance {σ α β : Type*} [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (u : List (σ ⊕ α)) (v : List (σ ⊕ β)) : Decidable (IsPMatch u v) :=
  decidable_of_iff (decidePMatch u v = true) (decidePMatch_eq_true_iff u v)

/-! ## Bijection and `Set.InjOn` characterizations -/

/-- Lift a function on active parameters of `u` to elements occurring in `u`, fixing static
symbols. -/
def mapActiveParam {σ α β : Type*} (u : List (σ ⊕ α)) (f : {a : α // .inr a ∈ u} → β) :
    List (σ ⊕ β) :=
  u.attach.map fun p =>
    match hp : p.val with
    | .inl c => .inl c
    | .inr a => .inr (f ⟨a, hp ▸ p.property⟩)

@[simp]
theorem length_mapActiveParam {σ α β : Type*} (u : List (σ ⊕ α))
    (f : {a : α // .inr a ∈ u} → β) :
    (mapActiveParam u f).length = u.length := by
  simp [mapActiveParam]

theorem getElem_mapActiveParam_inl {σ α β : Type*} (u : List (σ ⊕ α))
    (f : {a : α // .inr a ∈ u} → β) {i : ℕ} (hi : i < u.length) {c : σ}
    (hc : u[i]'hi = .inl c) :
    (mapActiveParam u f)[i]'(by simp only [length_mapActiveParam]; exact hi) = .inl c := by
  have hia : i < u.attach.length := by rw [List.length_attach]; exact hi
  simp only [mapActiveParam, List.getElem_map]
  split
  · rename_i c' heq
    have hval : (u.attach[i]'hia).val = u[i]'hi := congrArg Subtype.val (List.getElem_attach hia)
    cases (hc.symm.trans hval.symm).trans heq
    rfl
  · rename_i a heq
    have hval : (u.attach[i]'hia).val = u[i]'hi := congrArg Subtype.val (List.getElem_attach hia)
    cases (hc.symm.trans hval.symm).trans heq

theorem getElem_mapActiveParam_inr {σ α β : Type*} (u : List (σ ⊕ α))
    (f : {a : α // .inr a ∈ u} → β) {i : ℕ} (hi : i < u.length) {a : α}
    (ha : u[i]'hi = .inr a) :
    (mapActiveParam u f)[i]'(by simp only [length_mapActiveParam]; exact hi) =
      .inr (f ⟨a, ha ▸ List.getElem_mem hi⟩) := by
  have hia : i < u.attach.length := by rw [List.length_attach]; exact hi
  simp only [mapActiveParam, List.getElem_map]
  split
  · rename_i c heq
    have hval : (u.attach[i]'hia).val = u[i]'hi := congrArg Subtype.val (List.getElem_attach hia)
    cases (ha.symm.trans hval.symm).trans heq
  · rename_i a' heq
    have hval : (u.attach[i]'hia).val = u[i]'hi := congrArg Subtype.val (List.getElem_attach hia)
    cases Sum.inr.inj ((ha.symm.trans hval.symm).trans heq)
    rfl

theorem isPMatch_mapActiveParam {σ α β : Type*} (u : List (σ ⊕ α))
    {f : {a : α // .inr a ∈ u} → β} (hf : Function.Injective f) :
    IsPMatch u (mapActiveParam u f) := by
  refine ⟨(length_mapActiveParam u f).symm, fun i c => ?_, fun i j => ?_⟩
  · by_cases hi : i < u.length
    · have him : i < (mapActiveParam u f).length := by simp only [length_mapActiveParam]; exact hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem him,
        Option.some.injEq, Option.some.injEq]
      rcases hu : u[i]'hi with c' | a
      · rw [getElem_mapActiveParam_inl u f hi hu]
        simp
      · rw [getElem_mapActiveParam_inr u f hi hu]
        simp
    · have hui : u[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
      have hmi : (mapActiveParam u f)[i]? = none :=
        List.getElem?_eq_none (by simp only [length_mapActiveParam]; omega)
      rw [hui, hmi]
      simp
  · by_cases hi : i < u.length
    · by_cases hj : j < u.length
      · have him : i < (mapActiveParam u f).length := by
          simp only [length_mapActiveParam]; exact hi
        have hjm : j < (mapActiveParam u f).length := by
          simp only [length_mapActiveParam]; exact hj
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem him, List.getElem?_eq_getElem hjm,
          Option.some.injEq, Option.some.injEq]
        rcases hui : u[i]'hi with ci | ai <;> rcases huj : u[j]'hj with cj | aj
        · rw [getElem_mapActiveParam_inl u f hi hui, getElem_mapActiveParam_inl u f hj huj]
          simp
        · rw [getElem_mapActiveParam_inl u f hi hui, getElem_mapActiveParam_inr u f hj huj]
          simp
        · rw [getElem_mapActiveParam_inr u f hi hui, getElem_mapActiveParam_inl u f hj huj]
          simp
        · rw [getElem_mapActiveParam_inr u f hi hui, getElem_mapActiveParam_inr u f hj huj]
          simp only [Sum.inr.injEq, hf.eq_iff, Subtype.mk.injEq]
      · have huj : u[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hj)
        have hmj : (mapActiveParam u f)[j]? = none :=
          List.getElem?_eq_none (by simp only [length_mapActiveParam]; omega)
        rw [huj, hmj, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem (by simp only [length_mapActiveParam]; exact hi)]
        simp
    · have hui : u[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
      have hmi : (mapActiveParam u f)[i]? = none :=
        List.getElem?_eq_none (by simp only [length_mapActiveParam]; omega)
      rw [hui, hmi]
      by_cases hj : j < u.length
      · rw [List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem (by simp only [length_mapActiveParam]; exact hj)]
        simp
      · have huj : u[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hj)
        have hmj : (mapActiveParam u f)[j]? = none :=
          List.getElem?_eq_none (by simp only [length_mapActiveParam]; omega)
        rw [huj, hmj]
        simp

private noncomputable def partnerParam {σ α β : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)}
    (h : IsPMatch u v) (x : {a : α // .inr a ∈ u}) : {b : β // .inr b ∈ v} :=
  open scoped Classical in
  let i := u.idxOf (.inr x.val)
  have hi_u : i < u.length := List.idxOf_lt_length_of_mem x.property
  have hui : u[i]'hi_u = .inr x.val := List.getElem_idxOf hi_u
  have hi_v : i < v.length := h.1 ▸ hi_u
  match hvi : v[i]'hi_v with
  | .inl c => False.elim (by
      have hr := h.isRight_iff hi_u
      simp [hui, hvi] at hr)
  | .inr b => ⟨b, hvi ▸ List.getElem_mem hi_v⟩

private theorem partnerParam_spec {σ α β : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)}
    (h : IsPMatch u v) {k : ℕ} (hk : k < u.length) {a : α} (ha : u[k]'hk = .inr a) :
    v[k]'(h.1 ▸ hk) = .inr (partnerParam h ⟨a, ha ▸ List.getElem_mem hk⟩).val := by
  classical
  have hmem : (.inr a : σ ⊕ α) ∈ u := ha ▸ List.getElem_mem hk
  let i := u.idxOf (.inr a)
  have hi_u : i < u.length := List.idxOf_lt_length_of_mem hmem
  have hui : u[i]'hi_u = .inr a := List.getElem_idxOf hi_u
  have hi_v : i < v.length := h.1 ▸ hi_u
  have hk_v : k < v.length := h.1 ▸ hk
  have hu_eq : u[k]? = u[i]? := by
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi_u, ha, hui]
  have hv_eq : v[k]'hk_v = v[i]'hi_v := by
    have := (h.2.2 k i).mp hu_eq
    rwa [List.getElem?_eq_getElem hk_v, List.getElem?_eq_getElem hi_v, Option.some.injEq] at this
  rw [hv_eq]
  unfold partnerParam
  dsimp only
  split
  · rename_i c hvi
    have hr := h.isRight_iff hi_u
    change v[i]'hi_v = .inl c at hvi
    rw [hui, hvi] at hr
    cases hr
  · rename_i b hvi
    exact hvi

/-- Two p-strings p-match iff there is a bijection between their active parameters mapping `u`
to `v` while preserving static symbols. -/
theorem isPMatch_iff_exists_equiv {σ α β : Type*} (u : List (σ ⊕ α)) (v : List (σ ⊕ β)) :
    IsPMatch u v ↔
      ∃ e : {a : α // .inr a ∈ u} ≃ {b : β // .inr b ∈ v},
        mapActiveParam u (fun x => (e x).val) = v := by
  constructor
  · intro h
    refine ⟨{
      toFun := partnerParam h
      invFun := partnerParam h.symm
      left_inv := fun ⟨a, ha⟩ => by
        obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp ha
        have hvk := partnerParam_spec h hk hka
        have huk := partnerParam_spec h.symm (h.1 ▸ hk) hvk
        ext
        exact Sum.inr.inj (huk.symm.trans hka)
      right_inv := fun ⟨b, hb⟩ => by
        obtain ⟨k, hk, hkb⟩ := List.mem_iff_getElem.mp hb
        have huk := partnerParam_spec h.symm hk hkb
        have hvk := partnerParam_spec h (h.1.symm ▸ hk) huk
        ext
        exact Sum.inr.inj (hvk.symm.trans hkb)
    }, List.ext_getElem (by simp only [length_mapActiveParam, h.1]) fun k hk1 hk2 => ?_⟩
    have hku : k < u.length := by simpa only [length_mapActiveParam] using hk1
    rcases huk : u[k]'hku with c | a
    · rw [getElem_mapActiveParam_inl u _ hku huk]
      have hvc : v[k]? = some (.inl c) :=
        (h.2.1 k c).mp (by rw [List.getElem?_eq_getElem hku, huk])
      rw [List.getElem?_eq_getElem hk2, Option.some.injEq] at hvc
      exact hvc.symm
    · rw [getElem_mapActiveParam_inr u _ hku huk]
      exact (partnerParam_spec h hku huk).symm
  · rintro ⟨e, he⟩
    rw [← he]
    exact isPMatch_mapActiveParam u (Subtype.val_injective.comp e.injective)

/-- Any equivalence between two finite subsets `A` and `B` of the same type `α` extends to a
global permutation `Equiv.Perm α` fixing `(A ∪ B)ᶜ`. -/
private noncomputable def extendFinsetEquiv {α : Type*} [DecidableEq α]
    (A B : Finset α) (e : {a // a ∈ A} ≃ {b // b ∈ B}) : Equiv.Perm α :=
  have hsdiff : (B \ A).card = (A \ B).card := by
    have hcardAB : A.card = B.card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr e
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2
    omega
  let ψ : {x // x ∈ B \ A} ≃ {x // x ∈ A \ B} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hsdiff)
  { toFun := fun x =>
      if hxA : x ∈ A then (e ⟨x, hxA⟩).val
      else if hxBA : x ∈ B \ A then (ψ ⟨x, hxBA⟩).val
      else x
    invFun := fun y =>
      if hyB : y ∈ B then (e.symm ⟨y, hyB⟩).val
      else if hyAB : y ∈ A \ B then (ψ.symm ⟨y, hyAB⟩).val
      else y
    left_inv := fun x => by
      by_cases hxA : x ∈ A
      · simp only [hxA, ↓reduceDIte, (e ⟨x, hxA⟩).property]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hxA⟩)
      · by_cases hxBA : x ∈ B \ A
        · have hψ_mem : (ψ ⟨x, hxBA⟩).val ∈ A \ B := (ψ ⟨x, hxBA⟩).property
          have hnotB : (ψ ⟨x, hxBA⟩).val ∉ B := (Finset.mem_sdiff.mp hψ_mem).2
          simp only [hxA, hxBA, ↓reduceDIte, hnotB, hψ_mem]
          exact congrArg Subtype.val (ψ.symm_apply_apply ⟨x, hxBA⟩)
        · have hnotB : x ∉ B := fun hxB => hxBA (Finset.mem_sdiff.mpr ⟨hxB, hxA⟩)
          have hnotAB : x ∉ A \ B := fun hxAB => hxA (Finset.mem_sdiff.mp hxAB).1
          simp only [hxA, hxBA, hnotB, hnotAB, ↓reduceDIte]
    right_inv := fun y => by
      by_cases hyB : y ∈ B
      · simp only [hyB, ↓reduceDIte, (e.symm ⟨y, hyB⟩).property]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hyB⟩)
      · by_cases hyAB : y ∈ A \ B
        · have hψ_mem : (ψ.symm ⟨y, hyAB⟩).val ∈ B \ A := (ψ.symm ⟨y, hyAB⟩).property
          have hnotA : (ψ.symm ⟨y, hyAB⟩).val ∉ A := (Finset.mem_sdiff.mp hψ_mem).2
          simp only [hyB, hyAB, ↓reduceDIte, hnotA, hψ_mem]
          exact congrArg Subtype.val (ψ.apply_symm_apply ⟨y, hyAB⟩)
        · have hnotA : y ∉ A := fun hyA => hyAB (Finset.mem_sdiff.mpr ⟨hyA, hyB⟩)
          have hnotBA : y ∉ B \ A := fun hyBA => hyB (Finset.mem_sdiff.mp hyBA).1
          simp only [hyB, hyAB, hnotA, hnotBA, ↓reduceDIte] }

private theorem extendFinsetEquiv_apply_of_mem {α : Type*} [DecidableEq α]
    (A B : Finset α) (e : {a // a ∈ A} ≃ {b // b ∈ B}) {x : α} (hx : x ∈ A) :
    extendFinsetEquiv A B e x = (e ⟨x, hx⟩).val := by
  simp only [extendFinsetEquiv, Equiv.coe_fn_mk, hx, ↓reduceDIte]

/-- Any mapping `Sum.map id f` that is injective on `u`'s active parameters produces a p-match. -/
theorem isPMatch_of_injOn_map {σ α β : Type*} (u : List (σ ⊕ α)) {f : α → β}
    (hf : Set.InjOn f {a : α | .inr a ∈ u}) :
    IsPMatch u (u.map (Sum.map id f)) := by
  have heq : u.map (Sum.map id f) = mapActiveParam u (fun x => f x.val) := by
    refine List.ext_getElem (by simp only [List.length_map, length_mapActiveParam])
      fun i hi1 _ => ?_
    have hi : i < u.length := by simpa only [List.length_map] using hi1
    rw [List.getElem_map]
    rcases hui : u[i]'hi with c | a
    · rw [getElem_mapActiveParam_inl u _ hi hui]
      rfl
    · rw [getElem_mapActiveParam_inr u _ hi hui]
      rfl
  rw [heq]
  exact isPMatch_mapActiveParam u fun x₁ x₂ hfx => Subtype.ext (hf x₁.property x₂.property hfx)

/-- Over a common parameter alphabet `α` (finite or infinite), two p-strings p-match iff there
exists a global permutation `π : Equiv.Perm α` renaming parameters of `u` to `v` while fixing
static symbols (`[Baker1996]`, Section 2). -/
theorem isPMatch_iff_exists_perm {σ α : Type*} (u v : List (σ ⊕ α)) :
    IsPMatch u v ↔ ∃ π : Equiv.Perm α, u.map (Sum.map id π) = v := by
  classical
  constructor
  · intro h
    obtain ⟨e, he⟩ := (isPMatch_iff_exists_equiv u v).mp h
    let A : Finset α := (u.filterMap Sum.getRight?).toFinset
    let B : Finset α := (v.filterMap Sum.getRight?).toFinset
    have hmem (w : List (σ ⊕ α)) (a : α) :
        a ∈ (w.filterMap Sum.getRight?).toFinset ↔ (.inr a : σ ⊕ α) ∈ w := by
      simp only [List.mem_toFinset, List.mem_filterMap]
      refine ⟨fun ⟨x, hx, hget⟩ => ?_, fun hx => ⟨.inr a, hx, rfl⟩⟩
      rcases x with c | a'
      · simp at hget
      · simp only [Sum.getRight?_inr, Option.some.injEq] at hget
        exact hget ▸ hx
    let eFin : {a // a ∈ A} ≃ {b // b ∈ B} :=
      ((Equiv.subtypeEquivRight (hmem u)).trans e).trans
        (Equiv.subtypeEquivRight (hmem v)).symm
    let π := extendFinsetEquiv A B eFin
    refine ⟨π, ?_⟩
    rw [← he]
    refine List.ext_getElem (by simp only [List.length_map, length_mapActiveParam])
      fun i hi1 _ => ?_
    have hi : i < u.length := by simpa only [List.length_map] using hi1
    rw [List.getElem_map]
    rcases hui : u[i]'hi with c | a
    · rw [getElem_mapActiveParam_inl u _ hi hui]
      rfl
    · rw [getElem_mapActiveParam_inr u _ hi hui]
      have ha_A : a ∈ A := (hmem u a).mpr (hui ▸ List.getElem_mem hi)
      simp only [Sum.map_inr]
      rw [extendFinsetEquiv_apply_of_mem A B eFin ha_A]
      rfl
  · rintro ⟨π, rfl⟩
    exact isPMatch_of_injOn_map u π.injective.injOn

/-- When `β` is nonempty, `IsPMatch u v` yields a total parameter renaming `f : α → β` injective
on active parameters of `u`. -/
theorem exists_injOn_map_of_isPMatch {σ α β : Type*} [Nonempty β]
    {u : List (σ ⊕ α)} {v : List (σ ⊕ β)} (h : IsPMatch u v) :
    ∃ f : α → β, Set.InjOn f {a : α | .inr a ∈ u} ∧ u.map (Sum.map id f) = v := by
  classical
  obtain ⟨e, he⟩ := (isPMatch_iff_exists_equiv u v).mp h
  let b₀ : β := Classical.arbitrary β
  let f : α → β := fun a => if ha : (.inr a : σ ⊕ α) ∈ u then (e ⟨a, ha⟩).val else b₀
  refine ⟨f, fun a₁ ha₁ a₂ ha₂ hfeq => ?_, ?_⟩
  · change (.inr a₁ : σ ⊕ α) ∈ u at ha₁
    change (.inr a₂ : σ ⊕ α) ∈ u at ha₂
    dsimp only [f] at hfeq
    simp only [ha₁, ha₂, ↓reduceDIte] at hfeq
    exact congrArg Subtype.val (e.injective (Subtype.ext hfeq))
  · rw [← he]
    refine List.ext_getElem (by simp only [List.length_map, length_mapActiveParam])
      fun i hi1 _ => ?_
    have hi : i < u.length := by simpa only [List.length_map] using hi1
    rw [List.getElem_map]
    rcases hui : u[i]'hi with c | a
    · rw [getElem_mapActiveParam_inl u _ hi hui]
      rfl
    · rw [getElem_mapActiveParam_inr u _ hi hui]
      have ha : (.inr a : σ ⊕ α) ∈ u := hui ▸ List.getElem_mem hi
      simp only [Sum.map_inr, f, ha, ↓reduceDIte]

/-! ## Baker's `prev` encoding (`pPrevEncode`) and substring horizon clipping (`pClipPrev`) -/

/-- Distance from the right end of `w` (`1`-based) to the last occurrence of `x` in `w`, or `0`
if `x ∉ w`. -/
private def lastDist {γ : Type*} [DecidableEq γ] (x : γ) : List γ → ℕ
  | [] => 0
  | y :: ys =>
    let d := lastDist x ys
    if d = 0 then
      if x = y then ys.length + 1 else 0
    else
      d

private theorem lastDist_le_length {γ : Type*} [DecidableEq γ] (x : γ) (w : List γ) :
    lastDist x w ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    dsimp only [lastDist]
    split_ifs <;> simp only [List.length_cons] <;> omega

private theorem lastDist_eq_zero_iff {γ : Type*} [DecidableEq γ] (x : γ) (w : List γ) :
    lastDist x w = 0 ↔ ∀ j (hj : j < w.length), w[j]'hj ≠ x := by
  induction w with
  | nil => simp [lastDist]
  | cons y ys ih =>
    dsimp only [lastDist]
    constructor
    · intro h j hj
      by_cases hd : lastDist x ys = 0
      · simp only [hd, ↓reduceIte] at h
        by_cases hxy : x = y
        · simp only [hxy, ↓reduceIte, Nat.add_one_ne_zero] at h
        · rcases j with _ | j'
          · exact fun hyx => hxy hyx.symm
          · exact ih.mp hd j' (by simp only [List.length_cons] at hj; omega)
      · simp only [hd, ↓reduceIte] at h
    · intro hall
      have hd : lastDist x ys = 0 :=
        ih.mpr fun j hj => hall (j + 1) (by simp only [List.length_cons]; omega)
      have hxy : x ≠ y := fun h => hall 0 (by simp) h.symm
      simp only [hd, hxy, ↓reduceIte]

private theorem lastDist_pos_spec {γ : Type*} [DecidableEq γ] (x : γ) (w : List γ)
    (hpos : 0 < lastDist x w) :
    ∃ (hle : lastDist x w ≤ w.length),
      w[w.length - lastDist x w]'(Nat.sub_lt (by omega) hpos) = x ∧
      ∀ j, w.length - lastDist x w < j → (hj : j < w.length) → w[j]'hj ≠ x := by
  induction w with
  | nil => simp [lastDist] at hpos
  | cons y ys ih =>
    refine ⟨lastDist_le_length x (y :: ys), ?_⟩
    by_cases hd : lastDist x ys = 0
    · have hxy : x = y := by
        by_contra hne
        dsimp only [lastDist] at hpos
        simp only [hd, hne, ↓reduceIte, Nat.lt_irrefl] at hpos
      subst hxy
      have hval : lastDist x (x :: ys) = ys.length + 1 := by
        dsimp only [lastDist]
        simp only [hd, ↓reduceIte]
      have hidx : (x :: ys).length - lastDist x (x :: ys) = 0 := by
        simp only [hval, List.length_cons, Nat.sub_self]
      refine ⟨?_, fun j hjlt hj => ?_⟩
      · simp only [hidx, List.getElem_cons_zero]
      · rcases j with _ | j'
        · simp only [hidx] at hjlt; omega
        · exact (lastDist_eq_zero_iff x ys).mp hd j'
            (by simp only [List.length_cons] at hj; omega)
    · have hd_pos : 0 < lastDist x ys := Nat.pos_of_ne_zero hd
      obtain ⟨_, hget, hnone⟩ := ih hd_pos
      have hval : lastDist x (y :: ys) = lastDist x ys := by
        dsimp only [lastDist]
        simp only [hd, ↓reduceIte]
      have hsub : (y :: ys).length - lastDist x (y :: ys) = (ys.length - lastDist x ys) + 1 := by
        have := lastDist_le_length x ys
        simp only [hval, List.length_cons]
        omega
      refine ⟨?_, fun j hjlt hj => ?_⟩
      · have hcons : (y :: ys)[(y :: ys).length - lastDist x (y :: ys)] =
            ys[ys.length - lastDist x ys] := by
          simp only [hsub, List.getElem_cons_succ]
        exact hcons.trans hget
      · rcases j with _ | j'
        · simp only [hsub] at hjlt; omega
        · exact hnone j' (by simp only [hsub] at hjlt; omega)
            (by simp only [List.length_cons] at hj; omega)

private theorem lastDist_append {γ : Type*} [DecidableEq γ] (x : γ) (u v : List γ) :
    lastDist x (u ++ v) =
      if lastDist x v = 0 then
        if lastDist x u = 0 then 0 else lastDist x u + v.length
      else
        lastDist x v := by
  induction u with
  | nil =>
    simp only [List.nil_append, lastDist]
    split_ifs with hv
    · exact hv
    · rfl
  | cons y ys ih =>
    dsimp only [List.cons_append, lastDist]
    rw [ih]
    by_cases hv : lastDist x v = 0
    · simp only [hv, ↓reduceIte]
      by_cases hys : lastDist x ys = 0
      · simp only [hys, ↓reduceIte]
        by_cases hxy : x = y
        · have hne : ys.length + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [hxy, hne, ↓reduceIte, List.length_append]
          omega
        · simp only [hxy, ↓reduceIte]
      · have hne : lastDist x ys + v.length ≠ 0 := by omega
        simp only [hys, hne, ↓reduceIte]
    · simp only [hv, ↓reduceIte]

private theorem lastDist_eq_of_iff {γ₁ γ₂ : Type*} [DecidableEq γ₁] [DecidableEq γ₂]
    {x₁ : γ₁} {x₂ : γ₂} {w₁ : List γ₁} {w₂ : List γ₂}
    (hlen : w₁.length = w₂.length)
    (hiff : ∀ j (hj : j < w₁.length), w₁[j]'hj = x₁ ↔ w₂[j]'(hlen ▸ hj) = x₂) :
    lastDist x₁ w₁ = lastDist x₂ w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    obtain rfl : w₂ = [] := List.eq_nil_of_length_eq_zero hlen.symm
    rfl
  | cons y₁ ys₁ ih =>
    rcases w₂ with _ | ⟨y₂, ys₂⟩
    · simp at hlen
    · have hlen' : ys₁.length = ys₂.length := Nat.succ.inj hlen
      have htail : lastDist x₁ ys₁ = lastDist x₂ ys₂ :=
        ih hlen' fun j hj => hiff (j + 1) (Nat.succ_lt_succ hj)
      have hhead : x₁ = y₁ ↔ x₂ = y₂ := by
        simpa only [List.getElem_cons_zero, eq_comm] using hiff 0 (Nat.zero_lt_succ _)
      dsimp only [lastDist]
      rw [htail, hlen']
      by_cases hd : lastDist x₂ ys₂ = 0
      · simp only [hd, ↓reduceIte]
        by_cases hx : x₁ = y₁
        · simp only [hx, hhead.mp hx, ↓reduceIte]
        · have hx₂ : x₂ ≠ y₂ := fun h => hx (hhead.mpr h)
          simp only [hx, hx₂, ↓reduceIte]
      · simp only [hd, ↓reduceIte]

private def revDist {γ : Type*} [DecidableEq γ] (x : γ) : List γ → ℕ
  | [] => 0
  | y :: ys =>
    if x = y then 1
    else
      let d := revDist x ys
      if d = 0 then 0 else d + 1

private theorem revDist_reverse {γ : Type*} [DecidableEq γ] (x : γ) (w : List γ) :
    revDist x w.reverse = lastDist x w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u y ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, revDist,
      lastDist_append]
    by_cases hxy : x = y
    · simp only [hxy, lastDist, List.length_nil, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]
    · simp only [hxy, ih, lastDist, List.length_singleton, ↓reduceIte]

/-- Clip a `prev` code `x : σ ⊕ ℕ` to a local window offset `k`: parameter offsets exceeding `k`
referred to occurrences before the window start and become `0` (`[Baker1996]`, Section 2). -/
@[expose] def pClipPrev {σ : Type*} (x : σ ⊕ ℕ) (k : ℕ) : σ ⊕ ℕ :=
  match x with
  | .inl c => .inl c
  | .inr d => .inr (if d ≤ k then d else 0)

@[simp]
theorem pClipPrev_inl {σ : Type*} (c : σ) (k : ℕ) : pClipPrev (.inl c : σ ⊕ ℕ) k = .inl c := rfl

@[simp]
theorem pClipPrev_inr {σ : Type*} (d k : ℕ) :
    pClipPrev (.inr d : σ ⊕ ℕ) k = .inr (if d ≤ k then d else 0) := rfl

private theorem clip_lastDist_append {γ : Type*} [DecidableEq γ] (x : γ) (u v : List γ) :
    (if lastDist x (u ++ v) ≤ v.length then lastDist x (u ++ v) else 0) = lastDist x v := by
  rw [lastDist_append]
  by_cases hv : lastDist x v = 0
  · simp only [hv, ↓reduceIte]
    by_cases hu : lastDist x u = 0
    · simp only [hu, ↓reduceIte, Nat.zero_le]
    · have hgt : ¬ (lastDist x u + v.length ≤ v.length) := by omega
      simp only [hu, hgt, ↓reduceIte]
  · simp only [hv, ↓reduceIte, lastDist_le_length]

/-- Encode a single symbol `x : σ ⊕ α` preceded by prefix `pref : List (σ ⊕ α)`. -/
def pPrevToken {σ α : Type*} [DecidableEq α] (pref : List (σ ⊕ α)) : (σ ⊕ α) → (σ ⊕ ℕ)
  | .inl c => .inl c
  | .inr a => .inr (lastDist (some a) (pref.map Sum.getRight?))

private def pPrevEncodeGo {σ α : Type*} [DecidableEq α]
    (revPref : List (Option α)) : List (σ ⊕ α) → List (σ ⊕ ℕ)
  | [] => []
  | .inl c :: xs => .inl c :: pPrevEncodeGo (none :: revPref) xs
  | .inr a :: xs => .inr (revDist (some a) revPref) :: pPrevEncodeGo (some a :: revPref) xs

/-- Baker's `prev` encoding of a p-string `u : List (σ ⊕ α)` (`[Baker1996]`, Section 2): static
symbols `.inl c` are preserved, and parameter symbols `.inr a` are replaced by `0` on their first
occurrence or by the positive distance to their most recent prior occurrence. -/
def pPrevEncode {σ α : Type*} [DecidableEq α] (u : List (σ ⊕ α)) : List (σ ⊕ ℕ) :=
  pPrevEncodeGo [] u

private theorem pPrevEncodeGo_append {σ α : Type*} [DecidableEq α]
    (revPref : List (Option α)) (u v : List (σ ⊕ α)) :
    pPrevEncodeGo revPref (u ++ v) =
      pPrevEncodeGo revPref u ++ pPrevEncodeGo ((u.map Sum.getRight?).reverse ++ revPref) v := by
  induction u generalizing revPref with
  | nil => simp [pPrevEncodeGo]
  | cons x xs ih =>
    rcases x with c | a
    · simp only [List.cons_append, pPrevEncodeGo, ih (none :: revPref), List.map_cons,
        Sum.getRight?_inl, List.reverse_cons, List.append_assoc]
      rfl
    · simp only [List.cons_append, pPrevEncodeGo, ih (some a :: revPref), List.map_cons,
        Sum.getRight?_inr, List.reverse_cons, List.append_assoc]
      rfl

private theorem length_pPrevEncodeGo {σ α : Type*} [DecidableEq α]
    (revPref : List (Option α)) (u : List (σ ⊕ α)) :
    (pPrevEncodeGo revPref u).length = u.length := by
  induction u generalizing revPref with
  | nil => rfl
  | cons x xs ih =>
    rcases x with c | a <;> simp only [pPrevEncodeGo, List.length_cons, ih]

@[simp]
theorem pPrevEncode_nil {σ α : Type*} [DecidableEq α] :
    pPrevEncode ([] : List (σ ⊕ α)) = [] := by
  rfl

@[simp]
theorem length_pPrevEncode {σ α : Type*} [DecidableEq α] (u : List (σ ⊕ α)) :
    (pPrevEncode u).length = u.length :=
  length_pPrevEncodeGo [] u

theorem pPrevEncode_append_singleton {σ α : Type*} [DecidableEq α]
    (u : List (σ ⊕ α)) (x : σ ⊕ α) :
    pPrevEncode (u ++ [x]) = pPrevEncode u ++ [pPrevToken u x] := by
  rw [pPrevEncode, pPrevEncodeGo_append, List.append_nil]
  rcases x with c | a
  · rfl
  · simp only [pPrevEncode, pPrevEncodeGo, pPrevToken, revDist_reverse]

@[simp]
theorem pPrevEncode_take {σ α : Type*} [DecidableEq α] (u : List (σ ⊕ α)) (k : ℕ) :
    pPrevEncode (u.take k) = (pPrevEncode u).take k := by
  rcases le_or_gt k u.length with hle | hgt
  · have hsplit : u = u.take k ++ u.drop k := (List.take_append_drop k u).symm
    conv_rhs => rw [hsplit, pPrevEncode, pPrevEncodeGo_append]
    rw [List.take_left' (by rw [length_pPrevEncodeGo, List.length_take_of_le hle])]
    rfl
  · rw [List.take_of_length_le hgt.le,
      List.take_of_length_le (by rw [length_pPrevEncode]; exact hgt.le)]

theorem getElem_pPrevEncode {σ α : Type*} [DecidableEq α] (u : List (σ ⊕ α))
    {i : ℕ} (hi : i < u.length) :
    (pPrevEncode u)[i]'(by rw [length_pPrevEncode]; exact hi) =
      pPrevToken (u.take i) (u[i]'hi) := by
  have htake : u.take (i + 1) = u.take i ++ [u[i]'hi] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  have h1 : (pPrevEncode (u.take (i + 1)))[i]'(by
      rw [length_pPrevEncode, List.length_take_of_le (Nat.succ_le_of_lt hi)]; omega) =
      (pPrevEncode u)[i]'(by rw [length_pPrevEncode]; exact hi) := by
    simp only [pPrevEncode_take, List.getElem_take]
  rw [← h1]
  simp only [htake, pPrevEncode_append_singleton]
  rw [List.getElem_append_right (by rw [length_pPrevEncode, List.length_take_of_le hi.le])]
  simp only [length_pPrevEncode, List.length_take_of_le hi.le, Nat.sub_self,
    List.getElem_singleton]

theorem pClipPrev_getElem_pPrevEncode_self {σ α : Type*} [DecidableEq α] (u : List (σ ⊕ α))
    {i : ℕ} (hi : i < u.length) :
    pClipPrev ((pPrevEncode u)[i]'(by rw [length_pPrevEncode]; exact hi)) i =
      (pPrevEncode u)[i]'(by rw [length_pPrevEncode]; exact hi) := by
  rw [getElem_pPrevEncode u hi]
  rcases u[i]'hi with c | a
  · rfl
  · simp only [pPrevToken, pClipPrev_inr]
    have hle : lastDist (some a) ((u.take i).map Sum.getRight?) ≤ i := by
      refine (lastDist_le_length _ _).trans ?_
      simp only [List.length_map, List.length_take, Nat.min_eq_left hi.le, le_rfl]
    simp only [hle, ↓reduceIte]

/-- **Substring horizon-clipping identity** (`[Baker1996]`, Section 2): at offset `k` inside the
suffix `t.drop s`, the `prev` code equals `pClipPrev` of the global `prev` code at `s + k`. -/
theorem getElem_pPrevEncode_drop {σ α : Type*} [DecidableEq α] (t : List (σ ⊕ α))
    {s k : ℕ} (hsk : s + k < t.length) :
    (pPrevEncode (t.drop s))[k]'(by rw [length_pPrevEncode, List.length_drop]; omega) =
      pClipPrev ((pPrevEncode t)[s + k]'(by rw [length_pPrevEncode]; exact hsk)) k := by
  have hk_drop : k < (t.drop s).length := by rw [List.length_drop]; omega
  rw [getElem_pPrevEncode (t.drop s) hk_drop, getElem_pPrevEncode t hsk, List.getElem_drop]
  rcases t[s + k]'hsk with c | a
  · rfl
  · simp only [pPrevToken, pClipPrev_inr, Sum.inr.injEq]
    have hsplit : t.take (s + k) = t.take s ++ (t.drop s).take k := List.take_add
    have hlen : (((t.drop s).take k).map Sum.getRight?).length = k := by
      rw [List.length_map, List.length_take_of_le hk_drop.le]
    rw [hsplit, List.map_append]
    simpa only [hlen] using
      (clip_lastDist_append (some a) ((t.take s).map Sum.getRight?)
        (((t.drop s).take k).map Sum.getRight?)).symm

/-- Clipping `pPrevToken t x` to horizon `j ≤ t.length` equals `pPrevToken` on the length-`j`
suffix `t.drop (t.length - j)`. -/
theorem pClipPrev_pPrevToken_eq_drop {σ α : Type*} [DecidableEq α]
    (t : List (σ ⊕ α)) (x : σ ⊕ α) {j : ℕ} (hj : j ≤ t.length) :
    pClipPrev (pPrevToken t x) j = pPrevToken (t.drop (t.length - j)) x := by
  rcases x with c | a
  · rfl
  · simp only [pPrevToken, pClipPrev_inr, Sum.inr.injEq]
    have hsplit : t = t.take (t.length - j) ++ t.drop (t.length - j) :=
      (List.take_append_drop (t.length - j) t).symm
    have hlen : ((t.drop (t.length - j)).map Sum.getRight?).length = j := by
      rw [List.length_map, List.length_drop]
      omega
    conv_lhs => rw [hsplit, List.map_append]
    simpa only [hlen] using
      clip_lastDist_append (some a) ((t.take (t.length - j)).map Sum.getRight?)
        ((t.drop (t.length - j)).map Sum.getRight?)

/-- **Baker's canonical `prev`-encoding theorem** (`[Baker1996]`, Section 2):
two p-strings p-match if and only if their `prev` encodings are equal. -/
theorem pPrevEncode_eq_iff_isPMatch {σ α β : Type*} [DecidableEq α] [DecidableEq β]
    (u : List (σ ⊕ α)) (v : List (σ ⊕ β)) :
    pPrevEncode u = pPrevEncode v ↔ IsPMatch u v := by
  constructor
  · intro henc
    have hlen : u.length = v.length := by
      simpa only [length_pPrevEncode] using congrArg List.length henc
    have hstatic : ∀ (i : ℕ) (c : σ), u[i]? = some (.inl c) ↔ v[i]? = some (.inl c) := by
      intro i c
      by_cases hi : i < u.length
      · have hv : i < v.length := hlen ▸ hi
        have helem : (pPrevEncode u)[i]'(by rw [length_pPrevEncode]; exact hi) =
            (pPrevEncode v)[i]'(by rw [length_pPrevEncode]; exact hv) := by
          simp only [henc]
        rw [getElem_pPrevEncode u hi, getElem_pPrevEncode v hv] at helem
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hv,
          Option.some.injEq, Option.some.injEq]
        rcases hui : u[i]'hi with c₁ | a <;> rcases hvi : v[i]'hv with c₂ | b <;>
          simp only [hui, hvi, pPrevToken] at helem ⊢ <;> grind
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi),
          List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hi)]
        simp
    have hpair_le : ∀ (i : ℕ) (hi : i < u.length) (j : ℕ) (_hj : j ≤ i),
        u[j]'(Nat.lt_of_le_of_lt _hj hi) = u[i]'hi ↔
          v[j]'(hlen ▸ Nat.lt_of_le_of_lt _hj hi) = v[i]'(hlen ▸ hi) := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi j hjle
        rcases Nat.eq_or_lt_of_le hjle with rfl | hjlt
        · exact ⟨fun _ => rfl, fun _ => rfl⟩
        · have hj : j < u.length := hjlt.trans hi
          have hvi : i < v.length := hlen ▸ hi
          have hvj : j < v.length := hlen ▸ hj
          have helem : pPrevToken (u.take i) (u[i]'hi) = pPrevToken (v.take i) (v[i]'hvi) := by
            rw [← getElem_pPrevEncode u hi, ← getElem_pPrevEncode v hvi]
            simp only [henc]
          rcases hui : u[i]'hi with ci | ai
          · have hvi_eq : v[i]'hvi = .inl ci := by
              have := (hstatic i ci).mp (by rw [List.getElem?_eq_getElem hi, hui])
              rwa [List.getElem?_eq_getElem hvi, Option.some.injEq] at this
            rw [hvi_eq]
            simpa only [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hvj,
              Option.some.injEq] using hstatic j ci
          · rcases hvi_eq : v[i]'hvi with cv | bi
            · simp only [hui, hvi_eq, pPrevToken, reduceCtorEq] at helem
            · simp only [hui, hvi_eq, pPrevToken, Sum.inr.injEq] at helem
              let wu := (u.take i).map Sum.getRight?
              let wv := (v.take i).map Sum.getRight?
              change lastDist (some ai) wu = lastDist (some bi) wv at helem
              have hwu_len : wu.length = i := by
                simp only [wu, List.length_map, List.length_take_of_le hi.le]
              have hwv_len : wv.length = i := by
                simp only [wv, List.length_map, List.length_take_of_le hvi.le]
              have hwu_eq (m : ℕ) (hm : m < i) :
                  wu[m]'(hwu_len ▸ hm) = some ai ↔ u[m]'(hm.trans hi) = .inr ai := by
                simp only [wu, List.getElem_map, List.getElem_take]
                rcases u[m]'(hm.trans hi) with _ | _ <;> simp
              have hwv_eq (m : ℕ) (hm : m < i) :
                  wv[m]'(hwv_len ▸ hm) = some bi ↔ v[m]'(hm.trans hvi) = .inr bi := by
                simp only [wv, List.getElem_map, List.getElem_take]
                rcases v[m]'(hm.trans hvi) with _ | _ <;> simp
              by_cases hd0 : lastDist (some ai) wu = 0
              · have hdv0 : lastDist (some bi) wv = 0 := helem ▸ hd0
                have hnu := (lastDist_eq_zero_iff (some ai) wu).mp hd0 j (hwu_len ▸ hjlt)
                have hnv := (lastDist_eq_zero_iff (some bi) wv).mp hdv0 j (hwv_len ▸ hjlt)
                exact iff_of_false (fun h => hnu ((hwu_eq j hjlt).mpr h))
                  (fun h => hnv ((hwv_eq j hjlt).mpr h))
              · have hd_pos : 0 < lastDist (some ai) wu := Nat.pos_of_ne_zero hd0
                have hdv_pos : 0 < lastDist (some bi) wv := helem ▸ hd_pos
                obtain ⟨_, hmatch_u, hnone_u⟩ := lastDist_pos_spec (some ai) wu hd_pos
                obtain ⟨_, hmatch_v, hnone_v⟩ := lastDist_pos_spec (some bi) wv hdv_pos
                let r := i - lastDist (some ai) wu
                have hr_lt : r < i := Nat.sub_lt (by omega) hd_pos
                have hr_v : wv.length - lastDist (some bi) wv = r := by
                  rw [hwv_len, ← helem]
                have hur : u[r]'(hr_lt.trans hi) = .inr ai :=
                  (hwu_eq r hr_lt).mp (by simpa only [hwu_len, r] using hmatch_u)
                have hvr : v[r]'(hr_lt.trans hvi) = .inr bi :=
                  (hwv_eq r hr_lt).mp (by simpa only [hr_v] using hmatch_v)
                rcases lt_trichotomy r j with hrj | rfl | hjr
                · have hnu := hnone_u j (by simpa only [hwu_len, r] using hrj) (hwu_len ▸ hjlt)
                  have hnv := hnone_v j (by simpa only [hr_v] using hrj) (hwv_len ▸ hjlt)
                  exact iff_of_false (fun h => hnu ((hwu_eq j hjlt).mpr h))
                    (fun h => hnv ((hwv_eq j hjlt).mpr h))
                · exact iff_of_true hur hvr
                · rw [← hur, ← hvr]
                  exact ih r hr_lt (hr_lt.trans hi) j hjr.le
    refine ⟨hlen, hstatic, fun i j => ?_⟩
    by_cases hi : i < u.length
    · by_cases hj : j < u.length
      · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem (hlen ▸ hi), List.getElem?_eq_getElem (hlen ▸ hj),
          Option.some.injEq, Option.some.injEq]
        rcases le_total j i with hji | hij
        · exact ⟨fun h => (hpair_le i hi j hji).mp h.symm |>.symm,
            fun h => (hpair_le i hi j hji).mpr h.symm |>.symm⟩
        · exact hpair_le j hj i hij
      · have huj : u[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hj)
        have hvj : v[j]? = none := List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hj)
        rw [huj, hvj, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi)]
        simp
    · have hui : u[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
      have hvi : v[i]? = none := List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hi)
      rw [hui, hvi]
      by_cases hj : j < u.length
      · rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hlen ▸ hj)]
        simp
      · have huj : u[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hj)
        have hvj : v[j]? = none := List.getElem?_eq_none (hlen ▸ Nat.le_of_not_lt hj)
        rw [huj, hvj]
        simp
  · intro h
    refine List.ext_getElem (by simp only [length_pPrevEncode, h.1]) fun i hi1 _ => ?_
    have hiu : i < u.length := by simpa only [length_pPrevEncode] using hi1
    have hiv : i < v.length := h.1 ▸ hiu
    rw [getElem_pPrevEncode u hiu, getElem_pPrevEncode v hiv]
    rcases hui : u[i]'hiu with c | a
    · have hvc : v[i]'hiv = .inl c := by
        have := (h.2.1 i c).mp (by rw [List.getElem?_eq_getElem hiu, hui])
        rwa [List.getElem?_eq_getElem hiv, Option.some.injEq] at this
      rw [hvc]
      rfl
    · rcases hvi : v[i]'hiv with c | b
      · have huc : u[i]'hiu = .inl c := by
          have := (h.2.1 i c).mpr (by rw [List.getElem?_eq_getElem hiv, hvi])
          rwa [List.getElem?_eq_getElem hiu, Option.some.injEq] at this
        cases hui.symm.trans huc
      · simp only [pPrevToken, Sum.inr.injEq]
        refine lastDist_eq_of_iff
          (by simp only [List.length_map, List.length_take, h.1]) fun j hj => ?_
        have hji : j < i := by
          simpa only [List.length_map, List.length_take_of_le hiu.le] using hj
        have hju : j < u.length := hji.trans hiu
        have hjv : j < v.length := h.1 ▸ hju
        simp only [List.getElem_map, List.getElem_take]
        have hp := h.2.2 j i
        rw [List.getElem?_eq_getElem hju, List.getElem?_eq_getElem hiu,
          List.getElem?_eq_getElem hjv, List.getElem?_eq_getElem hiv,
          Option.some.injEq, Option.some.injEq, hui, hvi] at hp
        rcases hju_eq : u[j]'hju with cu | au <;> rcases hjv_eq : v[j]'hjv with cv | bv <;>
          simp only [hju_eq, hjv_eq, Sum.getRight?_inl, Sum.getRight?_inr] at hp ⊢
        · simp
        · simp only [Sum.inr.injEq] at hp
          exact iff_of_false (by simp) (fun hbv => by cases hp.mpr (Option.some.inj hbv))
        · simp only [Sum.inr.injEq] at hp
          exact iff_of_false (fun hau => by cases hp.mp (Option.some.inj hau)) (by simp)
        · simp only [Sum.inr.injEq, Option.some.injEq] at hp ⊢
          exact hp

/-! ## Pure-parameter ("isomorph") specialization -/

/-- Pure-parameter equivalence ("isomorphs"): `u : List α` and `v : List β` have the same length
and identical pairwise equality patterns (`u[i]? = u[j]? ↔ v[i]? = v[j]?`). -/
@[expose] def IsIsomorph {α β : Type*} (u : List α) (v : List β) : Prop :=
  u.length = v.length ∧ ∀ i j : ℕ, u[i]? = u[j]? ↔ v[i]? = v[j]?

theorem isPMatch_map_inr_iff {α β : Type*} (u : List α) (v : List β) :
    IsPMatch (u.map (.inr : α → Empty ⊕ α)) (v.map (.inr : β → Empty ⊕ β)) ↔ IsIsomorph u v := by
  unfold IsPMatch IsIsomorph
  have hinj_α : ∀ o₁ o₂ : Option α,
      o₁.map (.inr : α → Empty ⊕ α) = o₂.map .inr ↔ o₁ = o₂ := fun o₁ o₂ => by
    cases o₁ <;> cases o₂ <;> simp
  have hinj_β : ∀ o₁ o₂ : Option β,
      o₁.map (.inr : β → Empty ⊕ β) = o₂.map .inr ↔ o₁ = o₂ := fun o₁ o₂ => by
    cases o₁ <;> cases o₂ <;> simp
  simp only [List.length_map, List.getElem?_map, hinj_α, hinj_β]
  exact and_congr_right fun _ => ⟨And.right, fun h => ⟨fun _ c => c.elim, h⟩⟩

instance {α β : Type*} [DecidableEq α] [DecidableEq β] (u : List α) (v : List β) :
    Decidable (IsIsomorph u v) :=
  decidable_of_iff
    (IsPMatch (u.map (.inr : α → Empty ⊕ α)) (v.map (.inr : β → Empty ⊕ β)))
    (isPMatch_map_inr_iff u v)

namespace IsIsomorph

@[refl]
theorem refl {α : Type*} (u : List α) : IsIsomorph u u := ⟨rfl, fun _ _ => Iff.rfl⟩

@[symm]
theorem symm {α β : Type*} {u : List α} {v : List β} (h : IsIsomorph u v) : IsIsomorph v u :=
  ⟨h.1.symm, fun i j => (h.2 i j).symm⟩

theorem trans {α β γ : Type*} {u : List α} {v : List β} {w : List γ}
    (h₁ : IsIsomorph u v) (h₂ : IsIsomorph v w) : IsIsomorph u w :=
  ⟨h₁.1.trans h₂.1, fun i j => (h₁.2 i j).trans (h₂.2 i j)⟩

theorem take {α β : Type*} {u : List α} {v : List β} (h : IsIsomorph u v) (k : ℕ) :
    IsIsomorph (u.take k) (v.take k) := by
  rw [← isPMatch_map_inr_iff, List.map_take, List.map_take]
  exact ((isPMatch_map_inr_iff u v).mpr h).take k

theorem drop {α β : Type*} {u : List α} {v : List β} (h : IsIsomorph u v) (k : ℕ) :
    IsIsomorph (u.drop k) (v.drop k) := by
  rw [← isPMatch_map_inr_iff, List.map_drop, List.map_drop]
  exact ((isPMatch_map_inr_iff u v).mpr h).drop k

end IsIsomorph

/-- Two words over `α` are isomorphic iff some global permutation `π : Equiv.Perm α` maps `u`
to `v`. -/
theorem isIsomorph_iff_exists_perm {α : Type*} (u v : List α) :
    IsIsomorph u v ↔ ∃ π : Equiv.Perm α, u.map π = v := by
  rw [← isPMatch_map_inr_iff, isPMatch_iff_exists_perm]
  have hcomp (π : Equiv.Perm α) :
      (Sum.map (id : Empty → Empty) π ∘ (.inr : α → Empty ⊕ α)) =
        ((.inr : α → Empty ⊕ α) ∘ π) := rfl
  constructor
  · rintro ⟨π, hπ⟩
    rw [List.map_map, hcomp π, ← List.map_map] at hπ
    exact ⟨π, List.map_injective_iff.mpr Sum.inr_injective hπ⟩
  · rintro ⟨π, rfl⟩
    exact ⟨π, by rw [List.map_map, hcomp π, ← List.map_map]⟩

/-- Two words are isomorphic iff there is a bijection between their active letter sets mapping `u`
to `v`. -/
theorem isIsomorph_iff_exists_equiv {α β : Type*} (u : List α) (v : List β) :
    IsIsomorph u v ↔
      ∃ e : {a : α // a ∈ u} ≃ {b : β // b ∈ v},
        u.attach.map (fun x => (e x).val) = v := by
  rw [← isPMatch_map_inr_iff, isPMatch_iff_exists_equiv]
  let eu : {a : α // a ∈ u} ≃ {a : α // (.inr a : Empty ⊕ α) ∈ u.map .inr} :=
    Equiv.subtypeEquivRight fun _ => (List.mem_map_of_injective Sum.inr_injective).symm
  let ev : {b : β // b ∈ v} ≃ {b : β // (.inr b : Empty ⊕ β) ∈ v.map .inr} :=
    Equiv.subtypeEquivRight fun _ => (List.mem_map_of_injective Sum.inr_injective).symm
  have hmap (e : {a : α // a ∈ u} ≃ {b : β // b ∈ v}) :
      mapActiveParam (u.map (.inr : α → Empty ⊕ α))
        (fun x => (((eu.symm.trans e).trans ev) x).val) =
        (u.attach.map (fun x => (e x).val)).map (.inr : β → Empty ⊕ β) := by
    refine List.ext_getElem (by simp only [length_mapActiveParam, List.length_map,
      List.length_attach]) fun i hi1 _ => ?_
    have hi : i < u.length := by simpa only [length_mapActiveParam, List.length_map] using hi1
    have him : i < (u.map (.inr : α → Empty ⊕ α)).length := by
      simp only [List.length_map]; exact hi
    have hum_eq : (u.map (.inr : α → Empty ⊕ α))[i]'him = .inr (u[i]'hi) := List.getElem_map _
    have hia : i < u.attach.length := by rw [List.length_attach]; exact hi
    have hatt : (u.attach[i]'hia).val = u[i]'hi :=
      congrArg Subtype.val (List.getElem_attach hia)
    rw [getElem_mapActiveParam_inr _ _ him hum_eq]
    simp only [List.getElem_map, Equiv.trans_apply, Sum.inr.injEq]
    exact congrArg (fun x => (e x).val) (Subtype.ext hatt.symm)
  constructor
  · rintro ⟨e, he⟩
    let e' : {a : α // a ∈ u} ≃ {b : β // b ∈ v} := (eu.trans e).trans ev.symm
    have heq : (eu.symm.trans e').trans ev = e := by
      ext x; simp [e']
    refine ⟨e', List.map_injective_iff.mpr (@Sum.inr_injective Empty β) ?_⟩
    rw [← hmap e', heq, he]
  · rintro ⟨e, he⟩
    exact ⟨(eu.symm.trans e).trans ev, by rw [hmap e, he]⟩

/-- Mapping `u` by any `f : α → β` injective on `u`'s letters produces an isomorph of `u`. -/
theorem isIsomorph_of_injOn_map {α β : Type*} (u : List α) {f : α → β}
    (hf : Set.InjOn f {a : α | a ∈ u}) :
    IsIsomorph u (u.map f) := by
  rw [← isPMatch_map_inr_iff]
  have hf' : Set.InjOn f {a : α | (.inr a : Empty ⊕ α) ∈ u.map .inr} := by
    intro a₁ ha₁ a₂ ha₂ hfeq
    exact hf ((List.mem_map_of_injective Sum.inr_injective).mp ha₁)
      ((List.mem_map_of_injective Sum.inr_injective).mp ha₂) hfeq
  have hcomp : (Sum.map (id : Empty → Empty) f ∘ (.inr : α → Empty ⊕ α)) =
      ((.inr : β → Empty ⊕ β) ∘ f) := rfl
  have hpm := isPMatch_of_injOn_map (u.map (.inr : α → Empty ⊕ α)) hf'
  rwa [List.map_map, hcomp, ← List.map_map] at hpm

/-- When `β` is nonempty, `IsIsomorph u v` yields a total `f : α → β` injective on `u`'s
letters with `u.map f = v`. -/
theorem exists_injOn_map_of_isIsomorph {α β : Type*} [Nonempty β]
    {u : List α} {v : List β} (h : IsIsomorph u v) :
    ∃ f : α → β, Set.InjOn f {a : α | a ∈ u} ∧ u.map f = v := by
  obtain ⟨f, hf, hmap⟩ := exists_injOn_map_of_isPMatch ((isPMatch_map_inr_iff u v).mpr h)
  have hcomp : (Sum.map (id : Empty → Empty) f ∘ (.inr : α → Empty ⊕ α)) =
      ((.inr : β → Empty ⊕ β) ∘ f) := rfl
  rw [List.map_map, hcomp, ← List.map_map] at hmap
  exact ⟨f, fun a₁ ha₁ a₂ ha₂ hfeq =>
    hf (List.mem_map_of_mem ha₁) (List.mem_map_of_mem ha₂) hfeq,
    List.map_injective_iff.mpr Sum.inr_injective hmap⟩

/-- Pure-parameter horizon clipping: `d` if `d ≤ k`, else `0`. -/
@[expose] def clipPrev (d k : ℕ) : ℕ :=
  if d ≤ k then d else 0

/-- Pure-parameter `prev` encoding (`List α → List ℕ`), replacing each first occurrence by `0`
and each subsequent occurrence by the distance to its most recent occurrence. -/
def prevEncode {α : Type*} [DecidableEq α] (u : List α) : List ℕ :=
  (pPrevEncode (u.map (.inr : α → Empty ⊕ α))).map fun
    | .inl c => c.elim
    | .inr d => d

theorem pPrevEncode_map_inr {α : Type*} [DecidableEq α] (u : List α) :
    pPrevEncode (u.map (.inr : α → Empty ⊕ α)) =
      (prevEncode u).map (.inr : ℕ → Empty ⊕ ℕ) := by
  unfold prevEncode
  rw [List.map_map]
  conv_lhs => rw [← List.map_id (pPrevEncode (u.map (.inr : α → Empty ⊕ α)))]
  refine List.map_congr_left fun x _ => ?_
  rcases x with c | d
  · exact c.elim
  · rfl

@[simp]
theorem length_prevEncode {α : Type*} [DecidableEq α] (u : List α) :
    (prevEncode u).length = u.length := by
  simp [prevEncode]

@[simp]
theorem prevEncode_take {α : Type*} [DecidableEq α] (u : List α) (k : ℕ) :
    prevEncode (u.take k) = (prevEncode u).take k := by
  simp [prevEncode, List.map_take]

/-- Pure-parameter `prev` invariant: `prevEncode u = prevEncode v ↔ IsIsomorph u v`. -/
theorem prevEncode_eq_iff_isIsomorph {α β : Type*} [DecidableEq α] [DecidableEq β]
    (u : List α) (v : List β) :
    prevEncode u = prevEncode v ↔ IsIsomorph u v := by
  rw [← isPMatch_map_inr_iff, ← pPrevEncode_eq_iff_isPMatch, pPrevEncode_map_inr,
    pPrevEncode_map_inr]
  exact ⟨congrArg (List.map (.inr : ℕ → Empty ⊕ ℕ)), fun h =>
    List.map_injective_iff.mpr Sum.inr_injective h⟩

/-- Pure-parameter substring clipping:
`(prevEncode (t.drop s))[k] = clipPrev (prevEncode t)[s + k] k`. -/
theorem getElem_prevEncode_drop {α : Type*} [DecidableEq α] (t : List α)
    {s k : ℕ} (hsk : s + k < t.length) :
    (prevEncode (t.drop s))[k]'(by rw [length_prevEncode, List.length_drop]; omega) =
      clipPrev ((prevEncode t)[s + k]'(by rw [length_prevEncode]; exact hsk)) k := by
  have hmap := getElem_pPrevEncode_drop (t.map (.inr : α → Empty ⊕ α))
    (s := s) (k := k) (by rw [List.length_map]; exact hsk)
  simp only [← List.map_drop, pPrevEncode_map_inr, List.getElem_map, pClipPrev_inr,
    Sum.inr.injEq] at hmap
  exact hmap

/-! ### Boundary sanity checks -/

-- Mixed static + parameter matching: static mismatch blocks an otherwise valid parameter renaming.
private example :
    ¬ IsPMatch ([.inr 'x', .inl 0, .inr 'x'] : List (ℕ ⊕ Char))
               ([.inr 1,   .inl 1, .inr 1]   : List (ℕ ⊕ ℕ)) := by
  decide

-- Window clipping: `'a'` at index 0 is outside `drop 1`, so its reappearance at index 2 (offset 1
-- inside `drop 1`) has global `prev` distance 2 > 1 and clips to 0.
private example :
    prevEncode ['a', 'b', 'a'] = [0, 0, 2] ∧
      prevEncode (['a', 'b', 'a'].drop 1) = [0, 0] ∧
      clipPrev 2 1 = 0 := by
  decide

end Cslib.Algorithms.Lean.ParameterizedMatching
