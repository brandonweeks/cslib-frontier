/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.DPLL
public import CslibFrontier.Algorithms.Lean.ParameterizedMatching.Search

/-!
# Compatibility-Tolerant Parameterized Matching and CNF/LRUP Reduction

Extends pure-parameter matching (`IsIsomorph`) from exact equality to an arbitrary ternary
compatibility relation `compat : α → β → γ → Prop` relating pattern letters `α`, latent target
symbols `β`, and observed text symbols `γ` (library-original infrastructure motivating noisy
substitution, per-letter structural side conditions, and multi-transcription crib analysis).

Given a pattern `pat : List α`, a candidate target alphabet `dom : List β`, and a window
`sub : List γ`, `IsCompatibleIsomorphIn compat dom pat sub` holds when `|pat| = |sub|` and there
is an injective assignment `f : {a // a ∈ pat} → β` taking values in `dom` such that
`compat pat[k] (f pat[k]) sub[k]` holds at every position `k < |pat|`. Pure observation noise
`R : β → γ → Prop` is the special case `compat := fun _ => R`, while combining a per-letter
side condition `side : α → β → Prop` with `R` is `compat := fun a b c => side a b ∧ R b c`. When
`compat` is not an equivalence relation (for example, nearest-neighbor `±1` jitter on a cycle),
`prev`-encoding no longer applies because compatibility is not transitive.

This module provides two verified, kernel-reducible decision and refutation paths:

1. **Candidate-pruned backtracking search** (`hasCompatibleIsomorph`,
   `compatibleIsomorphMatches`): prefilters `dom` for each distinct pattern symbol against all of
   that symbol's occurrences in the window, then searches injective assignments by structural
   recursion.
2. **Propositional CNF encoding** (`compatibleIsomorphCNF`): emits one positive candidate clause
   per distinct pattern symbol and binary alldifferent clauses across distinct pattern symbols
   sharing a candidate target, proved equisatisfiable with `IsCompatibleIsomorphIn` so
   `Cslib.Algorithms.Lean.DPLL.solve` and `Cslib.Logic.PL.CNF.checkLRUP` produce and check LRUP
   refutation certificates.

## Implementation notes

When verifying large families of transformed texts or parameter sweeps via `decide +kernel`,
batching hundreds of full-text searches into a single kernel reduction can exhaust memory; split
large sweeps into smaller declarations (for example, a few dozen candidates per theorem) or export
CNF instances to an external SAT solver and verify LRUP certificates via
`not_isCompatibleIsomorphIn_of_checkLRUP`.

## Main definitions

* `Cslib.Algorithms.Lean.ParameterizedMatching.IsCompatibleIsomorphIn`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.IsCompatibleIsomorph`: domain-restricted and
  unconstrained compatibility-tolerant isomorph predicates.
* `Cslib.Algorithms.Lean.ParameterizedMatching.hasCompatibleIsomorph`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.compatibleIsomorphMatches`: candidate-pruned
  executable window checker and substring matcher.
* `Cslib.Algorithms.Lean.ParameterizedMatching.compatibleIsomorphCNF`: equisatisfiable `CNF ℕ`
  encoding of `IsCompatibleIsomorphIn`.

## Main results

* `Cslib.Algorithms.Lean.ParameterizedMatching.isCompatibleIsomorph_eq_iff`: for
  `compat = fun _ => Eq`, `IsCompatibleIsomorph (fun _ => Eq) pat sub ↔ IsIsomorph pat sub`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.hasCompatibleIsomorph_eq_true_iff` and
  `Cslib.Algorithms.Lean.ParameterizedMatching.mem_compatibleIsomorphMatches_iff`: unconditional
  soundness and completeness of candidate-pruned backtracking search.
* `Cslib.Algorithms.Lean.ParameterizedMatching.no_compatible_injOn_infix_of_eq_nil`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.no_compatible_injOn_infix_of_forall₂`, and
  `Cslib.Algorithms.Lean.ParameterizedMatching.no_injOn_infix_of_forall₂_of_eq_nil`: refutation
  of noisy and side-constrained injective occurrences across all shifts, including direct bridges
  from `List.Forall₂ R ct obs`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.satisfiable_compatibleIsomorphCNF_iff`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.isSat_solve_compatibleIsomorphCNF_iff`, and
  `Cslib.Algorithms.Lean.ParameterizedMatching.not_isCompatibleIsomorphIn_of_checkLRUP`:
  equisatisfiability of the CNF encoding and soundness of LRUP refutation certificates.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ParameterizedMatching

open Cslib.Logic.PL Cslib.Logic.PL.CNF
open Std.Tactic.BVDecide (LRAT.IntAction)

/-! ## Specifications and structural laws -/

/-- `pat` matches `sub` up to injective assignment into `dom : List β` under ternary compatibility
relation `compat : α → β → γ → Prop`. -/
def IsCompatibleIsomorphIn {α β γ : Type*} (compat : α → β → γ → Prop) (dom : List β)
    (pat : List α) (sub : List γ) : Prop :=
  pat.length = sub.length ∧
    ∃ f : {a : α // a ∈ pat} → β,
      Function.Injective f ∧
      (∀ x : {a : α // a ∈ pat}, f x ∈ dom) ∧
      (∀ (k : ℕ) (hk : k < pat.length) (hsub : k < sub.length),
        compat (pat[k]'hk) (f ⟨pat[k]'hk, List.getElem_mem hk⟩) (sub[k]'hsub))

/-- Unconstrained compatibility-tolerant isomorph over all of `β`. -/
def IsCompatibleIsomorph {α β γ : Type*} (compat : α → β → γ → Prop)
    (pat : List α) (sub : List γ) : Prop :=
  pat.length = sub.length ∧
    ∃ f : {a : α // a ∈ pat} → β,
      Function.Injective f ∧
      (∀ (k : ℕ) (hk : k < pat.length) (hsub : k < sub.length),
        compat (pat[k]'hk) (f ⟨pat[k]'hk, List.getElem_mem hk⟩) (sub[k]'hsub))

/-- When `dom` enumerates every element of `β` (for instance `List.finRange n` on `Fin n`),
`IsCompatibleIsomorphIn` coincides with `IsCompatibleIsomorph`. -/
theorem isCompatibleIsomorphIn_iff_of_forall_mem {α β γ : Type*} (compat : α → β → γ → Prop)
    {dom : List β} (hdom : ∀ b : β, b ∈ dom) (pat : List α) (sub : List γ) :
    IsCompatibleIsomorphIn compat dom pat sub ↔ IsCompatibleIsomorph compat pat sub := by
  unfold IsCompatibleIsomorphIn IsCompatibleIsomorph
  exact and_congr_right fun _ => exists_congr fun f => and_congr_right fun _ =>
    ⟨And.right, fun h => ⟨fun x => hdom (f x), h⟩⟩

theorem IsCompatibleIsomorphIn.mono {α β γ : Type*} {compat₁ compat₂ : α → β → γ → Prop}
    (himp : ∀ a b c, compat₁ a b c → compat₂ a b c) {dom₁ dom₂ : List β}
    (hdom : ∀ b ∈ dom₁, b ∈ dom₂) {pat : List α} {sub : List γ}
    (h : IsCompatibleIsomorphIn compat₁ dom₁ pat sub) :
    IsCompatibleIsomorphIn compat₂ dom₂ pat sub := by
  rcases h with ⟨hlen, f, hinj, hfdom, hcomp⟩
  exact ⟨hlen, f, hinj, fun x => hdom _ (hfdom x),
    fun k hk hsub => himp _ _ _ (hcomp k hk hsub)⟩

theorem IsCompatibleIsomorph.mono {α β γ : Type*} {compat₁ compat₂ : α → β → γ → Prop}
    (himp : ∀ a b c, compat₁ a b c → compat₂ a b c) {pat : List α} {sub : List γ}
    (h : IsCompatibleIsomorph compat₁ pat sub) :
    IsCompatibleIsomorph compat₂ pat sub := by
  rcases h with ⟨hlen, f, hinj, hcomp⟩
  exact ⟨hlen, f, hinj, fun k hk hsub => himp _ _ _ (hcomp k hk hsub)⟩

/-- Under exact equality `fun _ => Eq`, `IsCompatibleIsomorph` reduces to `IsIsomorph`. -/
theorem isCompatibleIsomorph_eq_iff {α β : Type*} (pat : List α) (sub : List β) :
    IsCompatibleIsomorph (fun _ => Eq) pat sub ↔ IsIsomorph pat sub := by
  constructor
  · rintro ⟨hlen, f, hinj, hcomp⟩
    rw [isIsomorph_iff_exists_equiv]
    have hmem (x : {a : α // a ∈ pat}) : f x ∈ sub := by
      obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp x.property
      have hsub : k < sub.length := hlen ▸ hk
      have heq : f ⟨pat[k]'hk, List.getElem_mem hk⟩ = sub[k]'hsub := hcomp k hk hsub
      have hsub_ext : (⟨pat[k]'hk, List.getElem_mem hk⟩ : {a // a ∈ pat}) = x := Subtype.ext hxk
      rw [hsub_ext] at heq
      rw [heq]
      exact List.getElem_mem hsub
    have hsurj : ∀ y : {b : β // b ∈ sub}, ∃ x : {a : α // a ∈ pat}, f x = y.val := by
      rintro ⟨b, hb⟩
      obtain ⟨k, hsub, hbk⟩ := List.mem_iff_getElem.mp hb
      have hk : k < pat.length := hlen.symm ▸ hsub
      exact ⟨⟨pat[k]'hk, List.getElem_mem hk⟩, (hcomp k hk hsub).trans hbk⟩
    classical
    let e : {a : α // a ∈ pat} ≃ {b : β // b ∈ sub} :=
      Equiv.ofBijective (fun x => ⟨f x, hmem x⟩)
        ⟨fun x₁ x₂ h => hinj (congrArg Subtype.val h),
          fun y => let ⟨x, hx⟩ := hsurj y; ⟨x, Subtype.ext hx⟩⟩
    refine ⟨e, List.ext_getElem (by simp only [List.length_map, List.length_attach, hlen])
      fun k hk1 hk2 => ?_⟩
    have hk : k < pat.length := by simpa only [List.length_map, List.length_attach] using hk1
    have hka : k < pat.attach.length := by rw [List.length_attach]; exact hk
    have hatt : pat.attach[k]'hka = ⟨pat[k]'hk, List.getElem_mem hk⟩ :=
      Subtype.ext (congrArg Subtype.val (List.getElem_attach hka))
    simp only [List.getElem_map, hatt, e]
    exact hcomp k hk hk2
  · intro hiso
    obtain ⟨e, he⟩ := (isIsomorph_iff_exists_equiv pat sub).mp hiso
    refine ⟨hiso.1, fun x => (e x).val, Subtype.val_injective.comp e.injective,
      fun k hk hsub => ?_⟩
    have hget := congrArg (fun l => l[k]?) he
    have hkm : k < (pat.attach.map fun x => (e x).val).length := by
      simp only [List.length_map, List.length_attach]; exact hk
    have hka : k < pat.attach.length := by rw [List.length_attach]; exact hk
    have hatt : pat.attach[k]'hka = ⟨pat[k]'hk, List.getElem_mem hk⟩ :=
      Subtype.ext (congrArg Subtype.val (List.getElem_attach hka))
    rw [List.getElem?_eq_getElem hkm, List.getElem?_eq_getElem hsub, Option.some.injEq,
      List.getElem_map, hatt] at hget
    exact hget

/-- A total map `f : α → β` injective on `pat`'s letters and compatible pointwise with `sub`
witnesses `IsCompatibleIsomorphIn`. -/
theorem isCompatibleIsomorphIn_of_injOn {α β γ : Type*} {compat : α → β → γ → Prop}
    {dom : List β} {pat : List α} {sub : List γ} {f : α → β}
    (hlen : pat.length = sub.length)
    (hinj : Set.InjOn f {a : α | a ∈ pat})
    (hdom : ∀ a ∈ pat, f a ∈ dom)
    (hcomp : ∀ (k : ℕ) (hk : k < pat.length) (hsub : k < sub.length),
      compat (pat[k]'hk) (f (pat[k]'hk)) (sub[k]'hsub)) :
    IsCompatibleIsomorphIn compat dom pat sub :=
  ⟨hlen, fun x => f x.val, fun x₁ x₂ h => Subtype.ext (hinj x₁.property x₂.property h),
    fun x => hdom x.val x.property, fun k hk hsub => hcomp k hk hsub⟩

/-! ## Candidate-pruned backtracking search -/

/-- Duplicate-erasing helper using `[DecidableEq α]`, keeping first occurrences. -/
def dedupFirst {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => a :: (dedupFirst as).filter (· ≠ a)

@[simp]
theorem mem_dedupFirst {α : Type*} [DecidableEq α] {x : α} {l : List α} :
    x ∈ dedupFirst l ↔ x ∈ l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [dedupFirst, List.mem_cons, List.mem_filter, ih, ne_eq, decide_not,
      Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases hxa : x = a
    · simp only [hxa, true_or]
    · simp only [hxa, not_false_eq_true, and_true]

theorem nodup_dedupFirst {α : Type*} [DecidableEq α] (l : List α) :
    (dedupFirst l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [dedupFirst]
    refine List.Nodup.cons ?_ (ih.filter _)
    simp [List.mem_filter]

/-- Check whether assigning pattern symbol `a` to target `b` satisfies `compat a b sub[k]` at every
position `k` where `pat[k] = a`. -/
def validTargetFor {α β γ : Type*} [DecidableEq α] (compat : α → β → γ → Prop)
    [∀ a b c, Decidable (compat a b c)] (pat : List α) (sub : List γ) (a : α) (b : β) : Bool :=
  (List.range pat.length).all fun k =>
    match pat[k]?, sub[k]? with
    | some a', some c => !decide (a' = a) || decide (compat a b c)
    | _, _ => true

theorem validTargetFor_eq_true_iff {α β γ : Type*} [DecidableEq α]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    {pat : List α} {sub : List γ} (hlen : pat.length = sub.length) (a : α) (b : β) :
    validTargetFor compat pat sub a b = true ↔
      ∀ (k : ℕ) (hk : k < pat.length) (hsub : k < sub.length),
        pat[k]'hk = a → compat a b (sub[k]'hsub) := by
  unfold validTargetFor
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h k hk hsub hka
    have hk' := h k hk
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hsub] at hk'
    simpa only [hka, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] using hk'
  · intro h k hk
    have hsub : k < sub.length := hlen ▸ hk
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hsub]
    by_cases hka : pat[k]'hk = a
    · simp only [hka, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq]
      exact h k hk hsub hka
    · simp only [hka, decide_false, Bool.not_false, Bool.true_or]

/-- Prefiltered candidate list for pattern symbol `a` within `dom`. -/
def candidatesFor {α β γ : Type*} [DecidableEq α] (compat : α → β → γ → Prop)
    [∀ a b c, Decidable (compat a b c)] (dom : List β) (pat : List α) (sub : List γ)
    (a : α) : List β :=
  dom.filter (validTargetFor compat pat sub a)

/-- Backtracking search over duplicate-free remaining pattern symbols `rem`, avoiding `used`
targets. -/
def searchInjAssign {α β : Type*} [DecidableEq β] (cands : α → List β)
    (used : List β) : List α → Bool
  | [] => true
  | a :: as =>
    ((cands a).filter fun b => !decide (b ∈ used)).any fun b =>
      searchInjAssign cands (b :: used) as

private theorem searchInjAssign_eq_true_iff {α β : Type*} [DecidableEq β]
    (cands : α → List β) (used : List β) {rem : List α} (hnd : rem.Nodup) :
    searchInjAssign cands used rem = true ↔
      ∃ g : {a : α // a ∈ rem} → β,
        Function.Injective g ∧
        ∀ x : {a : α // a ∈ rem}, g x ∈ cands x.val ∧ g x ∉ used := by
  classical
  induction rem generalizing used with
  | nil =>
    simp only [searchInjAssign, true_iff]
    refine ⟨fun x => False.elim (List.not_mem_nil x.property), ?_, ?_⟩
    · intro x
      exact False.elim (List.not_mem_nil x.property)
    · intro x
      exact False.elim (List.not_mem_nil x.property)
  | cons a as ih =>
    obtain ⟨ha_not_mem, hnd_as⟩ := List.nodup_cons.mp hnd
    simp only [searchInjAssign, List.any_eq_true, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not, ih (used := _ :: used) hnd_as]
    constructor
    · rintro ⟨b, ⟨hb_cand, hb_unused⟩, g', hg'_inj, hg'_spec⟩
      let g : {x : α // x ∈ a :: as} → β := fun x =>
        if hxa : x.val = a then b
        else g' ⟨x.val, (List.mem_cons.mp x.property).resolve_left hxa⟩
      refine ⟨g, fun x₁ x₂ hgeq => ?_, fun x => ?_⟩
      · dsimp only [g] at hgeq
        by_cases h1 : x₁.val = a <;> by_cases h2 : x₂.val = a
        · exact Subtype.ext (h1.trans h2.symm)
        · simp only [h1, h2, ↓reduceDIte] at hgeq
          have hmem := (hg'_spec ⟨x₂.val, (List.mem_cons.mp x₂.property).resolve_left h2⟩).2
          exact (hmem (List.mem_cons.mpr (Or.inl hgeq.symm))).elim
        · simp only [h1, h2, ↓reduceDIte] at hgeq
          have hmem := (hg'_spec ⟨x₁.val, (List.mem_cons.mp x₁.property).resolve_left h1⟩).2
          exact (hmem (List.mem_cons.mpr (Or.inl hgeq))).elim
        · simp only [h1, h2, ↓reduceDIte] at hgeq
          have hval := congrArg Subtype.val (hg'_inj hgeq)
          exact Subtype.ext hval
      · dsimp only [g]
        by_cases hxa : x.val = a
        · simp only [hxa, ↓reduceDIte]
          exact ⟨hb_cand, hb_unused⟩
        · simp only [hxa, ↓reduceDIte]
          have hsp := hg'_spec ⟨x.val, (List.mem_cons.mp x.property).resolve_left hxa⟩
          exact ⟨hsp.1, fun hmem => hsp.2 (List.mem_cons_of_mem b hmem)⟩
    · rintro ⟨g, hg_inj, hg_spec⟩
      let x₀ : {x : α // x ∈ a :: as} := ⟨a, List.mem_cons_self⟩
      let b := g x₀
      let g' : {y : α // y ∈ as} → β := fun y =>
        g ⟨y.val, List.mem_cons_of_mem a y.property⟩
      refine ⟨b, ⟨(hg_spec x₀).1, (hg_spec x₀).2⟩, g',
        fun y₁ y₂ hyeq => ?_, fun y => ?_⟩
      · have hval := congrArg Subtype.val (hg_inj hyeq)
        exact Subtype.ext hval
      · have hsp := hg_spec ⟨y.val, List.mem_cons_of_mem a y.property⟩
        refine ⟨hsp.1, fun hmem => ?_⟩
        rcases List.mem_cons.mp hmem with hgb | hused
        · have heq := hg_inj hgb
          have hya : y.val = a := congrArg Subtype.val heq
          exact ha_not_mem (hya ▸ y.property)
        · exact hsp.2 hused

/-- Executable check for `IsCompatibleIsomorphIn compat dom pat sub`. -/
def hasCompatibleIsomorph {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (sub : List γ) : Bool :=
  decide (pat.length = sub.length) &&
    searchInjAssign (candidatesFor compat (dedupFirst dom) pat sub) [] (dedupFirst pat)

theorem hasCompatibleIsomorph_eq_true_iff {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (sub : List γ) :
    hasCompatibleIsomorph compat dom pat sub = true ↔
      IsCompatibleIsomorphIn compat dom pat sub := by
  unfold hasCompatibleIsomorph IsCompatibleIsomorphIn
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun hlen => ?_
  rw [searchInjAssign_eq_true_iff _ [] (nodup_dedupFirst pat)]
  constructor
  · rintro ⟨g, hg_inj, hg_spec⟩
    let f : {a : α // a ∈ pat} → β := fun x => g ⟨x.val, mem_dedupFirst.mpr x.property⟩
    refine ⟨f, fun x₁ x₂ hfeq => ?_, fun x => ?_, fun k hk hsub => ?_⟩
    · have hval := congrArg Subtype.val (hg_inj hfeq)
      exact Subtype.ext hval
    · have hc := (hg_spec ⟨x.val, mem_dedupFirst.mpr x.property⟩).1
      simp only [candidatesFor, List.mem_filter, mem_dedupFirst] at hc
      exact hc.1
    · have hc := (hg_spec ⟨pat[k]'hk, mem_dedupFirst.mpr (List.getElem_mem hk)⟩).1
      simp only [candidatesFor, List.mem_filter] at hc
      exact (validTargetFor_eq_true_iff compat hlen _ _).mp hc.2 k hk hsub rfl
  · rintro ⟨f, hf_inj, hf_dom, hf_comp⟩
    let g : {a : α // a ∈ dedupFirst pat} → β := fun x =>
      f ⟨x.val, mem_dedupFirst.mp x.property⟩
    refine ⟨g, fun x₁ x₂ hgeq => ?_, fun x => ?_⟩
    · have hval := congrArg Subtype.val (hf_inj hgeq)
      exact Subtype.ext hval
    · refine ⟨?_, List.not_mem_nil⟩
      simp only [candidatesFor, List.mem_filter, mem_dedupFirst]
      refine ⟨hf_dom ⟨x.val, mem_dedupFirst.mp x.property⟩,
        (validTargetFor_eq_true_iff compat hlen _ _).mpr fun k hk hsub hka => ?_⟩
      have harg : (⟨pat[k]'hk, List.getElem_mem hk⟩ : {a // a ∈ pat}) =
          ⟨x.val, mem_dedupFirst.mp x.property⟩ := Subtype.ext hka
      dsimp only [g]
      rw [← harg, ← hka]
      exact hf_comp k hk hsub

/-- Return all `0`-indexed shifts `s` where `pat` has a `compat`-tolerant match in `ct` over
target domain `dom`, in strictly increasing order. -/
def compatibleIsomorphMatches {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (ct : List γ) : List ℕ :=
  (List.range (ct.length + 1)).filter fun s =>
    decide (s + pat.length ≤ ct.length) &&
      hasCompatibleIsomorph compat dom pat ((ct.drop s).take pat.length)

theorem mem_compatibleIsomorphMatches_iff {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (ct : List γ) (s : ℕ) :
    s ∈ compatibleIsomorphMatches compat dom pat ct ↔
      s + pat.length ≤ ct.length ∧
        IsCompatibleIsomorphIn compat dom pat ((ct.drop s).take pat.length) := by
  simp only [compatibleIsomorphMatches, List.mem_filter, List.mem_range, Nat.lt_succ_iff,
    Bool.and_eq_true, decide_eq_true_eq, hasCompatibleIsomorph_eq_true_iff]
  exact ⟨And.right, fun ⟨hle, hm⟩ => ⟨by omega, hle, hm⟩⟩

theorem pairwise_lt_compatibleIsomorphMatches {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (ct : List γ) :
    (compatibleIsomorphMatches compat dom pat ct).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem nodup_compatibleIsomorphMatches {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (ct : List γ) :
    (compatibleIsomorphMatches compat dom pat ct).Nodup :=
  (pairwise_lt_compatibleIsomorphMatches compat dom pat ct).imp fun h => Nat.ne_of_lt h

/-- **Noise-tolerant crib refutation**: if `compatibleIsomorphMatches compat dom pat ct = []`,
then no `f : α → β` injective on `pat` with `f '' pat ⊆ dom` can map `pat` to a `compat`-noisy
window anywhere inside `ct`. -/
theorem no_compatible_injOn_infix_of_eq_nil {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {compat : α → β → γ → Prop} [∀ a b c, Decidable (compat a b c)]
    {dom : List β} {pat : List α} {ct : List γ}
    (hempty : compatibleIsomorphMatches compat dom pat ct = []) :
    ¬ ∃ (f : α → β) (pre sub suf : List γ),
        Set.InjOn f {a : α | a ∈ pat} ∧
        (∀ a ∈ pat, f a ∈ dom) ∧
        ct = pre ++ sub ++ suf ∧
        pat.length = sub.length ∧
        ∀ (k : ℕ) (hk : k < pat.length) (hsub : k < sub.length),
          compat (pat[k]'hk) (f (pat[k]'hk)) (sub[k]'hsub) := by
  rintro ⟨f, pre, sub, suf, hinj, hdom, rfl, hlen, hcomp⟩
  have hbound : pre.length + pat.length ≤ (pre ++ sub ++ suf).length := by
    simp only [List.length_append, hlen]
    omega
  have hslice : (((pre ++ sub ++ suf).drop pre.length).take pat.length) = sub := by
    rw [List.append_assoc, List.drop_left, List.take_left' hlen.symm]
  have hmem : pre.length ∈ compatibleIsomorphMatches compat dom pat (pre ++ sub ++ suf) := by
    rw [mem_compatibleIsomorphMatches_iff, hslice]
    exact ⟨hbound, isCompatibleIsomorphIn_of_injOn hlen hinj hdom hcomp⟩
  rw [hempty] at hmem
  exact List.not_mem_nil hmem

/-- **Noise- and side-condition-tolerant crib refutation via `List.Forall₂`**: if `ct` is
pointwise `R`-related to `obs` (`List.Forall₂ R ct obs`), `side a b` and `R b c` imply
`compat a b c`, and `compatibleIsomorphMatches compat dom pat obs = []` over a complete target
domain `dom`, then no injective map `f : α → β` satisfying `side` on `pat` realizes `pat.map f`
as an infix of `ct`. -/
theorem no_compatible_injOn_infix_of_forall₂ {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    {R : β → γ → Prop} {side : α → β → Prop}
    (hcompat : ∀ a b c, side a b → R b c → compat a b c)
    {dom : List β} (hdom : ∀ b : β, b ∈ dom)
    {pat : List α} {ct : List β} {obs : List γ}
    (hrel : List.Forall₂ R ct obs)
    (hempty : compatibleIsomorphMatches compat dom pat obs = []) :
    ¬ ∃ (f : α → β) (pre suf : List β),
        Set.InjOn f {a : α | a ∈ pat} ∧
        (∀ a ∈ pat, side a (f a)) ∧
        ct = pre ++ pat.map f ++ suf := by
  rintro ⟨f, pre, suf, hinj, hside, hct⟩
  have hlen_obs : ct.length = obs.length := hrel.length_eq
  have hbound : pre.length + pat.length ≤ obs.length := by
    rw [← hlen_obs, hct]
    simp only [List.length_append, List.length_map]
    omega
  have hsub_len : pat.length = ((obs.drop pre.length).take pat.length).length := by
    simp only [List.length_take, List.length_drop]
    omega
  have hmem : pre.length ∈ compatibleIsomorphMatches compat dom pat obs := by
    rw [mem_compatibleIsomorphMatches_iff]
    refine ⟨hbound, isCompatibleIsomorphIn_of_injOn hsub_len hinj (fun a _ => hdom (f a))
      fun k hk hsub => ?_⟩
    have hct_k : pre.length + k < ct.length := by omega
    have hobs_k : pre.length + k < obs.length := by omega
    have hR : R (ct[pre.length + k]'hct_k) (obs[pre.length + k]'hobs_k) :=
      hrel.get hct_k hobs_k
    have hct_eq : ct[pre.length + k]'hct_k = f (pat[k]'hk) := by
      subst hct
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_map]; omega),
        List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left, List.getElem_map]
    have hobs_eq : ((obs.drop pre.length).take pat.length)[k]'hsub =
        obs[pre.length + k]'hobs_k := by
      rw [List.getElem_take, List.getElem_drop]
    rw [hobs_eq]
    exact hcompat (pat[k]'hk) (f (pat[k]'hk)) (obs[pre.length + k]'hobs_k)
      (hside _ (List.getElem_mem hk)) (hct_eq ▸ hR)
  rw [hempty] at hmem
  exact List.not_mem_nil hmem

/-- **Noise-tolerant crib refutation via `List.Forall₂`**: specializes
`no_compatible_injOn_infix_of_forall₂` to a pure observation relation `R : β → γ → Prop` with no
per-letter side condition. -/
theorem no_injOn_infix_of_forall₂_of_eq_nil {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {R : β → γ → Prop} [DecidableRel R]
    {dom : List β} (hdom : ∀ b : β, b ∈ dom)
    {pat : List α} {ct : List β} {obs : List γ}
    (hrel : List.Forall₂ R ct obs)
    (hempty : compatibleIsomorphMatches (fun _ => R) dom pat obs = []) :
    ¬ ∃ (f : α → β) (pre suf : List β),
        Set.InjOn f {a : α | a ∈ pat} ∧
        ct = pre ++ pat.map f ++ suf := by
  rintro ⟨f, pre, suf, hinj, hct⟩
  exact no_compatible_injOn_infix_of_forall₂ (fun _ => R) (side := fun _ _ => True)
    (fun _ _ _ _ hr => hr) hdom hrel hempty ⟨f, pre, suf, hinj, fun _ _ => trivial, hct⟩

/-! ## Equisatisfiable propositional CNF encoding and LRUP refutation -/

/-- Propositional variable number `i * n + j` encoding assignment of the `i`-th distinct pattern
symbol to the `j`-th distinct domain target (`j < n`). -/
def compatVar (n i j : ℕ) : ℕ :=
  i * n + j

private theorem compatVar_div {n : ℕ} (i : ℕ) {j : ℕ} (hj : j < n) :
    compatVar n i j / n = i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  rw [compatVar, mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]

private theorem compatVar_mod {n : ℕ} (i : ℕ) {j : ℕ} (hj : j < n) :
    compatVar n i j % n = j := by
  rw [compatVar, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- At-least-one compatible target clause for distinct pattern symbol `i < syms.length`. -/
def compatAtLeastOneClause {α β γ : Type*} [DecidableEq α]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (syms : List α) (dom' : List β) (pat : List α) (sub : List γ) (i : ℕ) : Clause ℕ :=
  match syms[i]? with
  | none => []
  | some a =>
    ((List.range dom'.length).filter fun j =>
      match dom'[j]? with
      | none => false
      | some b => validTargetFor compat pat sub a b).map fun j =>
      (compatVar dom'.length i j, true)

/-- Binary alldifferent clauses forbidding distinct pattern symbols `i₁ < i₂` from sharing target
`j < dom'.length`. -/
def compatAllDiffClauses {α β γ : Type*} [DecidableEq α]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (syms : List α) (dom' : List β) (pat : List α) (sub : List γ) : CNF ℕ :=
  (List.range syms.length).flatMap fun i₂ =>
    (List.range i₂).flatMap fun i₁ =>
      ((List.range dom'.length).filter fun j =>
        match syms[i₁]?, syms[i₂]?, dom'[j]? with
        | some a₁, some a₂, some b =>
          validTargetFor compat pat sub a₁ b && validTargetFor compat pat sub a₂ b
        | _, _, _ => false).map fun j =>
        [(compatVar dom'.length i₁ j, false), (compatVar dom'.length i₂ j, false)]

/-- Propositional CNF formula equisatisfiable with `IsCompatibleIsomorphIn compat dom pat sub`. -/
def compatibleIsomorphCNF {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (sub : List γ) : CNF ℕ :=
  if pat.length = sub.length then
    let syms := dedupFirst pat
    let dom' := dedupFirst dom
    (List.range syms.length).map (compatAtLeastOneClause compat syms dom' pat sub) ++
      compatAllDiffClauses compat syms dom' pat sub
  else
    [[]]

private structure PickedTarget {α β γ : Type*} [DecidableEq α]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (syms : List α) (dom' : List β) (pat : List α) (sub : List γ)
    (σ : ℕ → Bool) (i : ℕ) (hi : i < syms.length) where
  j : ℕ
  hj : j < dom'.length
  valid : validTargetFor compat pat sub (syms[i]'hi) (dom'[j]'hj) = true
  sat : σ (compatVar dom'.length i j) = true

/-- **Equisatisfiability of `compatibleIsomorphCNF`**: the generated `CNF ℕ` formula is
satisfiable if and only if `IsCompatibleIsomorphIn compat dom pat sub` holds. -/
theorem satisfiable_compatibleIsomorphCNF_iff {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (sub : List γ) :
    (compatibleIsomorphCNF compat dom pat sub).Satisfiable ↔
      IsCompatibleIsomorphIn compat dom pat sub := by
  unfold compatibleIsomorphCNF
  by_cases hlen : pat.length = sub.length
  · simp only [hlen, ↓reduceIte]
    set syms := dedupFirst pat
    set dom' := dedupFirst dom
    have hsyms_nd : syms.Nodup := nodup_dedupFirst pat
    have hdom_nd : dom'.Nodup := nodup_dedupFirst dom
    constructor
    · rintro ⟨σ, hσ⟩
      rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
        CNF.eval_eq_true_iff] at hσ
      rcases hσ with ⟨halo, hdiff⟩
      have hex_j : ∀ (i : ℕ) (hi : i < syms.length),
          ∃ (j : ℕ) (hj : j < dom'.length),
            validTargetFor compat pat sub (syms[i]'hi) (dom'[j]'hj) = true ∧
            σ (compatVar dom'.length i j) = true := by
        intro i hi
        have hcl := (Clause.eval_eq_true_iff σ _).mp (halo i (List.mem_range.mpr hi))
        unfold compatAtLeastOneClause at hcl
        rw [List.getElem?_eq_getElem hi] at hcl
        dsimp only at hcl
        simp only [List.mem_map, List.mem_filter, List.mem_range] at hcl
        obtain ⟨l, ⟨j, ⟨hj, hval⟩, rfl⟩, hlit⟩ := hcl
        rw [List.getElem?_eq_getElem hj] at hval
        exact ⟨j, hj, hval, hlit⟩
      have hno_clash : ∀ {i₁ i₂ j : ℕ} (hi₁ : i₁ < syms.length) (hi₂ : i₂ < syms.length)
          (hj : j < dom'.length),
          i₁ < i₂ →
          validTargetFor compat pat sub (syms[i₁]'hi₁) (dom'[j]'hj) = true →
          validTargetFor compat pat sub (syms[i₂]'hi₂) (dom'[j]'hj) = true →
          ¬ (σ (compatVar dom'.length i₁ j) = true ∧
             σ (compatVar dom'.length i₂ j) = true) := by
        intro i₁ i₂ j hi₁ hi₂ hj hlt hv1 hv2 ⟨hs1, hs2⟩
        have hmem_cl :
            [(compatVar dom'.length i₁ j, false),
             (compatVar dom'.length i₂ j, false)] ∈
              compatAllDiffClauses compat syms dom' pat sub := by
          simp only [compatAllDiffClauses, List.mem_flatMap, List.mem_range, List.mem_map,
            List.mem_filter]
          refine ⟨i₂, hi₂, i₁, hlt, j, ⟨hj, ?_⟩, rfl⟩
          rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
            List.getElem?_eq_getElem hj]
          dsimp only
          rw [hv1, hv2]
          rfl
        have hev := hdiff _ hmem_cl
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          hs1, hs2] at hev
        cases hev
      classical
      let pickJ (i : ℕ) (hi : i < syms.length) :
          PickedTarget compat syms dom' pat sub σ i hi :=
        let h := hex_j i hi
        let j := Classical.choose h
        let h2 := Classical.choose_spec h
        let hj := Classical.choose h2
        let h3 := Classical.choose_spec h2
        ⟨j, hj, h3.1, h3.2⟩
      let f : {a : α // a ∈ pat} → β := fun x =>
        let hmem : x.val ∈ syms := mem_dedupFirst.mpr x.property
        let i := syms.idxOf x.val
        have hi : i < syms.length := List.idxOf_lt_length_of_mem hmem
        let pj := pickJ i hi
        dom'[pj.j]'pj.hj
      refine ⟨hlen, f, fun x₁ x₂ hfeq => ?_, fun x => ?_, fun k hk hsub => ?_⟩
      · have hm1 : x₁.val ∈ syms := mem_dedupFirst.mpr x₁.property
        have hm2 : x₂.val ∈ syms := mem_dedupFirst.mpr x₂.property
        let i₁ := syms.idxOf x₁.val
        let i₂ := syms.idxOf x₂.val
        have hi₁ : i₁ < syms.length := List.idxOf_lt_length_of_mem hm1
        have hi₂ : i₂ < syms.length := List.idxOf_lt_length_of_mem hm2
        let pj₁ := pickJ i₁ hi₁
        let pj₂ := pickJ i₂ hi₂
        have hj_eq : pj₁.j = pj₂.j :=
          (List.Nodup.getElem_inj_iff hdom_nd).mp hfeq
        rcases lt_trichotomy i₁ i₂ with hlt | heqi | hgt
        · exfalso
          have hv2 : validTargetFor compat pat sub (syms[i₂]'hi₂) (dom'[pj₁.j]'pj₁.hj) =
              true := by
            simpa only [hj_eq] using pj₂.valid
          have hs2 : σ (compatVar dom'.length i₂ pj₁.j) = true := by
            simpa only [hj_eq] using pj₂.sat
          exact hno_clash hi₁ hi₂ pj₁.hj hlt pj₁.valid hv2 ⟨pj₁.sat, hs2⟩
        · have hx1 : syms[i₁]'hi₁ = x₁.val := List.getElem_idxOf hi₁
          have hx2 : syms[i₂]'hi₂ = x₂.val := List.getElem_idxOf hi₂
          have hval_eq : x₁.val = x₂.val := by
            rw [← hx1, ← hx2]
            congr 1
          exact Subtype.ext hval_eq
        · exfalso
          have hv1 : validTargetFor compat pat sub (syms[i₁]'hi₁) (dom'[pj₂.j]'pj₂.hj) =
              true := by
            simpa only [← hj_eq] using pj₁.valid
          have hs1 : σ (compatVar dom'.length i₁ pj₂.j) = true := by
            simpa only [← hj_eq] using pj₁.sat
          exact hno_clash hi₂ hi₁ pj₂.hj hgt pj₂.valid hv1 ⟨pj₂.sat, hs1⟩
      · have hm : x.val ∈ syms := mem_dedupFirst.mpr x.property
        have hi : syms.idxOf x.val < syms.length := List.idxOf_lt_length_of_mem hm
        let pj := pickJ (syms.idxOf x.val) hi
        exact mem_dedupFirst.mp (List.getElem_mem pj.hj)
      · let xk : {a : α // a ∈ pat} := ⟨pat[k]'hk, List.getElem_mem hk⟩
        have hm : xk.val ∈ syms := mem_dedupFirst.mpr xk.property
        let i := syms.idxOf xk.val
        have hi : i < syms.length := List.idxOf_lt_length_of_mem hm
        let pj := pickJ i hi
        have hsym_eq : syms[i]'hi = pat[k]'hk := List.getElem_idxOf hi
        have hv : validTargetFor compat pat sub (pat[k]'hk) (dom'[pj.j]'pj.hj) = true :=
          hsym_eq ▸ pj.valid
        exact (validTargetFor_eq_true_iff compat hlen _ _).mp hv k hk hsub rfl
    · rintro ⟨_, f, hf_inj, hf_dom, hf_comp⟩
      let σ : ℕ → Bool := fun v =>
        if dom'.length = 0 then false
        else
          match syms[v / dom'.length]?, dom'[v % dom'.length]? with
          | some a, some b =>
            if ha : a ∈ pat then decide (b = f ⟨a, ha⟩) else false
          | _, _ => false
      have hσ_eval (i j : ℕ) (hi : i < syms.length) (hj : j < dom'.length) :
          σ (compatVar dom'.length i j) =
            decide (dom'[j]'hj = f ⟨syms[i]'hi, mem_dedupFirst.mp (List.getElem_mem hi)⟩) := by
        have hn0 : dom'.length ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)
        have ha : syms[i]'hi ∈ pat := mem_dedupFirst.mp (List.getElem_mem hi)
        dsimp only [σ]
        rw [ite_eq_right hn0, compatVar_div i hj, compatVar_mod i hj,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
        simp only [ha, ↓reduceDIte]
      refine ⟨σ, ?_⟩
      rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff, CNF.eval_eq_true_iff]
      refine ⟨fun i hi_mem => ?_, fun c hc_mem => ?_⟩
      · have hi : i < syms.length := List.mem_range.mp hi_mem
        let xi : {a : α // a ∈ pat} := ⟨syms[i]'hi, mem_dedupFirst.mp (List.getElem_mem hi)⟩
        let j := dom'.idxOf (f xi)
        have hj : j < dom'.length :=
          List.idxOf_lt_length_of_mem (mem_dedupFirst.mpr (hf_dom xi))
        have hdom_j : dom'[j]'hj = f xi := List.getElem_idxOf hj
        have hval : validTargetFor compat pat sub (syms[i]'hi) (dom'[j]'hj) = true := by
          rw [hdom_j, validTargetFor_eq_true_iff compat hlen]
          intro k hk hsub hka
          have harg : (⟨pat[k]'hk, List.getElem_mem hk⟩ : {a // a ∈ pat}) = xi :=
            Subtype.ext hka
          rw [← harg, ← hka]
          exact hf_comp k hk hsub
        rw [Clause.eval_eq_true_iff]
        refine ⟨(compatVar dom'.length i j, true), ?_, ?_⟩
        · unfold compatAtLeastOneClause
          rw [List.getElem?_eq_getElem hi]
          dsimp only
          simp only [List.mem_map, List.mem_filter, List.mem_range]
          refine ⟨j, ⟨hj, ?_⟩, rfl⟩
          rw [List.getElem?_eq_getElem hj]
          exact hval
        · dsimp only
          rw [hσ_eval i j hi hj]
          simp only [hdom_j, decide_true, xi]
      · simp only [compatAllDiffClauses, List.mem_flatMap, List.mem_range, List.mem_map,
          List.mem_filter] at hc_mem
        obtain ⟨i₂, hi₂, i₁, hlt, j, ⟨hj, _⟩, rfl⟩ := hc_mem
        have hi₁ : i₁ < syms.length := hlt.trans hi₂
        let x₁ : {a : α // a ∈ pat} := ⟨syms[i₁]'hi₁, mem_dedupFirst.mp (List.getElem_mem hi₁)⟩
        let x₂ : {a : α // a ∈ pat} := ⟨syms[i₂]'hi₂, mem_dedupFirst.mp (List.getElem_mem hi₂)⟩
        have hne_sym : syms[i₁]'hi₁ ≠ syms[i₂]'hi₂ :=
          fun hEq => Nat.ne_of_lt hlt ((List.Nodup.getElem_inj_iff hsyms_nd).mp hEq)
        have hne_f : f x₁ ≠ f x₂ :=
          fun hEq => hne_sym (congrArg Subtype.val (hf_inj hEq))
        rw [Clause.eval_eq_true_iff]
        by_cases hdj : dom'[j]'hj = f x₁
        · refine ⟨(compatVar dom'.length i₂ j, false),
            List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          dsimp only
          rw [hσ_eval i₂ j hi₂ hj]
          simp only [decide_eq_false_iff_not, hdj]
          exact hne_f
        · refine ⟨(compatVar dom'.length i₁ j, false), List.mem_cons_self, ?_⟩
          dsimp only
          rw [hσ_eval i₁ j hi₁ hj]
          simp only [decide_eq_false_iff_not]
          exact hdj
  · simp only [hlen, ↓reduceIte]
    refine iff_of_false ?_ (fun h => hlen h.1)
    rintro ⟨σ, hσ⟩
    simp only [CNF.eval_cons, Clause.eval_nil, Bool.false_and, Bool.false_eq_true] at hσ

/-- Running `DPLL.solve` on `compatibleIsomorphCNF` decides `IsCompatibleIsomorphIn`. -/
theorem isSat_solve_compatibleIsomorphCNF_iff {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (compat : α → β → γ → Prop) [∀ a b c, Decidable (compat a b c)]
    (dom : List β) (pat : List α) (sub : List γ) :
    (DPLL.solve (compatibleIsomorphCNF compat dom pat sub)).isSat = true ↔
      IsCompatibleIsomorphIn compat dom pat sub :=
  (DPLL.isSat_solve_iff _).trans (satisfiable_compatibleIsomorphCNF_iff compat dom pat sub)

/-- Any LRUP certificate accepted by `CNF.checkLRUP` on `compatibleIsomorphCNF` refutes
`IsCompatibleIsomorphIn`. -/
theorem not_isCompatibleIsomorphIn_of_checkLRUP {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {compat : α → β → γ → Prop} [∀ a b c, Decidable (compat a b c)]
    {dom : List β} {pat : List α} {sub : List γ} {cert : Array LRAT.IntAction}
    (hcert : (compatibleIsomorphCNF compat dom pat sub).checkLRUP cert = true) :
    ¬ IsCompatibleIsomorphIn compat dom pat sub :=
  fun h => not_satisfiable_of_checkLRUP hcert
    ((satisfiable_compatibleIsomorphCNF_iff compat dom pat sub).mpr h)

/-! ### Boundary sanity checks -/

-- Reflexive, symmetric, non-transitive `±1` circular compatibility on `Fin 8`.
private def near8 (b c : Fin 8) : Prop :=
  b = c ∨ (b.val + 1) % 8 = c.val ∨ (c.val + 1) % 8 = b.val

private instance : DecidableRel near8 := fun b c =>
  inferInstanceAs (Decidable (b = c ∨ (b.val + 1) % 8 = c.val ∨ (c.val + 1) % 8 = b.val))

-- Exact matching rejects `['A', 'B', 'A']` on `[0, 4, 1]` (`0 ≠ 1`), whereas `near8` finds shift 0
-- via `A ↦ 0, B ↦ 4` (`near8 0 1`).
private example :
    isomorphMatchesList ['A', 'B', 'A'] ([0, 4, 1] : List (Fin 8)) = [] ∧
      compatibleIsomorphMatches (fun _ => near8) (List.finRange 8) ['A', 'B', 'A'] [0, 4, 1] =
        [0] :=
  ⟨by rw [isomorphMatchesList_eq_filter_range]; decide, by decide⟩

-- Per-letter side condition + `List.Forall₂` bridge: requiring `'A'` to map to `≥ 4` rules out
-- the common `near8` neighbors `{7, 0, 1} ∩ {0, 1, 2} = {0, 1}` of `0` and `1`, refuting
-- `['A', 'B', 'A']` in one line even though `near8` alone matched at shift 0 above.
private example {ct : List (Fin 8)} (hrel : List.Forall₂ near8 ct [0, 4, 1]) :
    ¬ ∃ (f : Char → Fin 8) (pre suf : List (Fin 8)),
      Set.InjOn f {a : Char | a ∈ ['A', 'B', 'A']} ∧
      (∀ a ∈ ['A', 'B', 'A'], (a = 'A' → 4 ≤ (f a).val)) ∧
      ct = pre ++ ['A', 'B', 'A'].map f ++ suf :=
  no_compatible_injOn_infix_of_forall₂
    (fun a b c => (a = 'A' → 4 ≤ b.val) ∧ near8 b c)
    (fun _ _ _ hs hr => ⟨hs, hr⟩) List.mem_finRange hrel (by decide)

-- Pure-observation `List.Forall₂` refutation one-liner (no side condition): `['A', 'A']` cannot
-- occur in any `near8`-noisy realization of `[0, 4]`.
private example {ct : List (Fin 8)} (hrel : List.Forall₂ near8 ct [0, 4]) :
    ¬ ∃ (f : Char → Fin 8) (pre suf : List (Fin 8)),
      Set.InjOn f {a : Char | a ∈ ['A', 'A']} ∧
      ct = pre ++ ['A', 'A'].map f ++ suf :=
  no_injOn_infix_of_forall₂_of_eq_nil List.mem_finRange hrel (by decide)

-- Non-trivial pigeonhole CNF/LRUP refutation: 4 distinct letters `['A', 'B', 'C', 'D']` against
-- `[0, 0, 0, 0]` under `near8`, where every letter has 3 valid candidates `{7, 0, 1}` (no empty
-- unary domain) yet DPLL produces a multi-step LRUP certificate accepted by `checkLRUP`.
private example :
    ¬ IsCompatibleIsomorph (fun _ => near8) ['A', 'B', 'C', 'D']
      ([0, 0, 0, 0] : List (Fin 8)) := by
  rw [← isCompatibleIsomorphIn_iff_of_forall_mem (fun _ => near8) List.mem_finRange]
  let φ := compatibleIsomorphCNF (fun _ => near8) (List.finRange 8) ['A', 'B', 'C', 'D']
    [0, 0, 0, 0]
  have hunsat : (DPLL.solve φ).isSat = false := by decide
  intro h
  have hsat := (isSat_solve_compatibleIsomorphCNF_iff (fun _ => near8) (List.finRange 8)
    ['A', 'B', 'C', 'D'] [0, 0, 0, 0]).mpr h
  rw [hunsat] at hsat
  cases hsat

end Cslib.Algorithms.Lean.ParameterizedMatching
