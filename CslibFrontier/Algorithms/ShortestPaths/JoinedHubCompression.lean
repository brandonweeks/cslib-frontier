/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Closure
public import CslibFrontier.Algorithms.ShortestPaths.HubCompression
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Compressing graphs by hubs that may be joined

`Cslib.Algorithms.ShortestPaths.compress` adds hubs that have arcs to the given vertices only. Here
a hub becomes an ordinary vertex as soon as it is added: the distances are computed again, and the
next hub may also replace arcs of earlier hubs. So hubs can be joined to each other, which may save
many more arcs.

Every step adds one hub to a graph and keeps the distances between its vertices. Hence the distances
between the vertices at the start are kept, whatever hubs the search proposes.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.compressJoined`: the repeated addition of the best useful hub.
* `Cslib.Algorithms.ShortestPaths.trimmedModularHubs`: a search for hubs.

## Main results

* `isDistanceRealization_compressJoined`: the result has the given shortest distances.
* `ncard_compressJoined_add_le`: every added hub saves at least one arc.
* `ncard_compressJoined_lt`: there are fewer arcs if the search proposes a useful hub at the start.

The result need not have the fewest arcs.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V W G : Type*}

/-- The weights of a graph on `Fin n`, stored row by row. -/
abbrev WeightTable (n : ℕ) (G : Type*) := Vector (Vector (WithTop G) n) n

/-- Store all weights. -/
@[expose] def WeightTable.ofFn {n : ℕ} (A : Fin n → Fin n → WithTop G) : WeightTable n G :=
  Vector.ofFn fun i => Vector.ofFn (A i)

/-- The weight of an arc. -/
@[expose] def WeightTable.entry {n : ℕ} (T : WeightTable n G) (i j : Fin n) : WithTop G :=
  T[i][j]

@[simp] theorem WeightTable.entry_ofFn {n : ℕ} (A : Fin n → Fin n → WithTop G) :
    (WeightTable.ofFn A).entry = A := by
  funext i j
  simp [WeightTable.entry, WeightTable.ofFn]

/-- A graph whose first `n` vertices are given and whose other vertices are hubs. -/
structure JoinedCompression (n : ℕ) (G : Type*) where
  /-- The number of vertices. -/
  size : ℕ
  /-- The given vertices are still there. -/
  le : n ≤ size
  /-- The weights. -/
  table : WeightTable size G

section Monoid

variable [AddCommMonoid G] [LinearOrder G] {n : ℕ}

/-- Add a hub as the last vertex and remove the arcs that it replaces. -/
@[expose] def Hub.join (h : Hub (Fin n) G) (A : Fin n → Fin n → WithTop G) (x y : Fin (n + 1)) :
    WithTop G :=
  hubGraph (h.remove A) (fun i (_ : Fin 1) => h.into i) (fun _ j => h.out j)
    (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)

/-- Add the useful hub that leaves the fewest arcs among those that `search` proposes for the
shortest distances and the arcs. There is no result if none of them is useful or if the graph has a
negative cycle. -/
def joinBestHub
    (search : (n : ℕ) → (d A : Fin n → Fin n → WithTop G) → List (Hub (Fin n) G))
    (T : WeightTable n G) : Option (WeightTable (n + 1) G) :=
  match close T.entry (List.finRange n) with
  | .inl _ => none
  | .inr c =>
    let d := WeightTable.ofFn (zeroDiag c)
    (((search n d.entry T.entry).filter fun h => h.IsUseful d.entry T.entry).argmin
      fun h => arcCount (h.remove T.entry) + h.size).map fun h => .ofFn (h.join T.entry)

private theorem arcCount_join (h : Hub (Fin n) G) (A : Fin n → Fin n → WithTop G) :
    arcCount (h.join A) = arcCount (h.remove A) + h.size := by
  have (m) (B : Fin m → Fin m → WithTop G) :
      arcCount B = ∑ i, ∑ j, if B i j ≠ ⊤ then 1 else 0 := by
    rw [arcCount, Finset.card_filter, Fintype.sum_prod_type]
  rw [this, this, Hub.size, Finset.card_filter, Finset.card_filter]
  simp only [Hub.join, ← finSumFinEquiv.sum_comp, Equiv.symm_apply_apply, Fintype.sum_sum_type,
    hubGraph, Finset.sum_add_distrib]
  simp [add_assoc, add_comm]

private theorem exists_of_joinBestHub_eq_some {search} {T : WeightTable n G} {T'}
    (h : joinBestHub search T = some T') : ∃ (c : _) (k : Hub (Fin n) G),
      close T.entry (List.finRange n) = .inr c ∧ k.IsUseful (zeroDiag c) T.entry ∧
        T'.entry = k.join T.entry := by
  unfold joinBestHub at h
  split at h
  · simp at h
  · next c hc =>
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨c, k, hc, by simpa using (List.mem_filter.mp (List.argmin_mem hk)).2,
      WeightTable.entry_ofFn _⟩

private theorem arcCount_lt_of_joinBestHub_eq_some {search} {T : WeightTable n G} {T'}
    (h : joinBestHub search T = some T') : arcCount T'.entry < arcCount T.entry := by
  obtain ⟨c, k, -, hk, hT⟩ := exists_of_joinBestHub_eq_some h
  rw [hT, arcCount_join]
  exact hk.2

/-- **Compression by hubs that may be joined**: add the best useful hub that `search` proposes,
compute the distances again, and repeat this until no proposed hub is useful. -/
def compressJoined
    (search : (n : ℕ) → (d A : Fin n → Fin n → WithTop G) → List (Hub (Fin n) G)) {n : ℕ}
    (T : WeightTable n G) : JoinedCompression n G :=
  match _h : joinBestHub search T with
  | none => ⟨n, le_rfl, T⟩
  | some T' =>
    let r := compressJoined search T'
    ⟨r.size, n.le_succ.trans r.le, r.table⟩
termination_by arcCount T.entry
decreasing_by exact arcCount_lt_of_joinBestHub_eq_some _h

/-- Shortest distances do not depend on the names of the vertices. -/
private theorem IsShortestDistanceMatrix.comp_equiv {D d : V → V → WithTop G}
    (hd : IsShortestDistanceMatrix D d) (f : W ≃ V) :
    IsShortestDistanceMatrix (fun i j => D (f i) (f j)) fun i j => d (f i) (f j) := by
  refine ⟨⟨fun i => hd.self _, fun i j k => hd.tri _ _ _⟩, fun i j => hd.le _ _, fun i j w hw => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hd.walk _ _ w hw
  clear hw
  induction p generalizing i with
  | nil => exact ⟨[], f.injective hp, rfl⟩
  | cons a p ih =>
    obtain ⟨⟨u, v⟩, ha⟩ := a
    obtain ⟨rfl, -, hp⟩ := hp
    obtain ⟨v, rfl⟩ := f.surjective v
    obtain ⟨q, hq, hqp⟩ := ih v hp
    exact ⟨⟨(i, v), ha⟩ :: q, ⟨rfl, trivial, hq⟩, by
      rw [ArcGraph.walkWeight_cons, ArcGraph.walkWeight_cons, hqp]; rfl⟩

variable [IsOrderedAddMonoid G]

/-- A useful hub keeps the distances. -/
private theorem isDistanceRealization_join {A d : Fin n → Fin n → WithTop G} {h : Hub (Fin n) G}
    (hd : IsShortestDistanceMatrix A d) (hh : ∀ i j, d i j ≤ h.into i + h.out j) :
    IsDistanceRealization (h.join A) Fin.castSucc d := by
  obtain ⟨e, he, hed⟩ := hd.isDistanceRealization_hubGraph (K := Fin 1) (A := h.remove A)
    (X := fun i _ => h.into i) (Y := fun _ j => h.out j) (fun i _ j => hh i j)
    (fun i j => by unfold Hub.remove; split_ifs; exacts [le_top, hd.le i j])
    fun i j => by
      unfold Hub.remove
      split_ifs with hij
      exacts [.inr ⟨0, hij⟩, .inl le_rfl]
  refine ⟨_, he.comp_equiv finSumFinEquiv.symm, fun i j => ?_⟩
  have (i : Fin n) : finSumFinEquiv.symm i.castSucc = .inl i :=
    finSumFinEquiv_symm_apply_castAdd i
  rw [this, this, hed]

/-- **Compression keeps the distances**, whatever hubs the search proposes. -/
theorem isDistanceRealization_compressJoined
    (search : (n : ℕ) → (d A : Fin n → Fin n → WithTop G) → List (Hub (Fin n) G)) {n : ℕ}
    {T : WeightTable n G} {d : Fin n → Fin n → WithTop G}
    (hd : IsShortestDistanceMatrix T.entry d) :
    IsDistanceRealization (compressJoined search T).table.entry
      (Fin.castLE (compressJoined search T).le) d := by
  induction n, T using compressJoined.induct search with
  | case1 n T h =>
    rw [compressJoined, h]
    exact ⟨d, hd, fun _ _ => rfl⟩
  | case2 n T T' h ih =>
    rw [compressJoined, h]
    obtain ⟨c, k, hc, hk, hT⟩ := exists_of_joinBestHub_eq_some h
    obtain rfl := hd.unique (isShortestDistanceMatrix_zeroDiag_of_close_eq_inr List.mem_finRange hc)
    obtain ⟨e, he, hed⟩ := isDistanceRealization_join hd hk.1
    obtain ⟨e', he', hee⟩ := ih (hT ▸ he)
    exact ⟨e', he', fun i j => (hee _ _).trans (hed i j)⟩

omit [IsOrderedAddMonoid G] in
/-- **Every added hub saves at least one arc.** -/
theorem ncard_compressJoined_add_le
    (search : (n : ℕ) → (d A : Fin n → Fin n → WithTop G) → List (Hub (Fin n) G)) {n : ℕ}
    (T : WeightTable n G) :
    {e : _ × _ | (compressJoined search T).table.entry e.1 e.2 ≠ ⊤}.ncard +
      ((compressJoined search T).size - n) ≤ {e : _ × _ | T.entry e.1 e.2 ≠ ⊤}.ncard := by
  simp only [ncard_eq_arcCount]
  induction n, T using compressJoined.induct search with
  | case1 n T h => rw [compressJoined, h]; simp
  | case2 n T T' h ih =>
    rw [compressJoined, h]
    have := arcCount_lt_of_joinBestHub_eq_some h
    dsimp only
    omega

/-- **Compression saves arcs if the search proposes a useful hub.** -/
theorem ncard_compressJoined_lt
    {search : (n : ℕ) → (d A : Fin n → Fin n → WithTop G) → List (Hub (Fin n) G)} {n : ℕ}
    {T : WeightTable n G} {d : Fin n → Fin n → WithTop G} (hd : IsShortestDistanceMatrix T.entry d)
    {h : Hub (Fin n) G} (hh : h ∈ search n d T.entry) (hu : h.IsUseful d T.entry) :
    {e : _ × _ | (compressJoined search T).table.entry e.1 e.2 ≠ ⊤}.ncard <
      {e : _ × _ | T.entry e.1 e.2 ≠ ⊤}.ncard := by
  obtain ⟨T', hT⟩ : ∃ T', joinBestHub search T = some T' := by
    unfold joinBestHub
    split
    · next k hk =>
      obtain ⟨p, hp, hneg⟩ := exists_isWalk_walkWeight_neg_of_close_eq_inl hk
      have := hd.le_walkWeight hp
      rw [hd.self] at this
      exact absurd hneg (not_lt.mpr (by exact_mod_cast this))
    · next c hc =>
      obtain rfl :=
        hd.unique (isShortestDistanceMatrix_zeroDiag_of_close_eq_inr List.mem_finRange hc)
      refine Option.isSome_iff_exists.mp ?_
      rw [Option.isSome_map, Option.isSome_iff_ne_none, ne_eq, List.argmin_eq_none,
        WeightTable.entry_ofFn]
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hh, by simpa using hu⟩)
  have h₁ := ncard_compressJoined_add_le search T'
  have h₂ := arcCount_lt_of_joinBestHub_eq_some hT
  simp only [ncard_eq_arcCount] at h₁ ⊢
  rw [compressJoined, hT]
  dsimp only
  omega

end Monoid

/-- Remove the arcs of a hub that do not pay for themselves: keep a source or sink only if at least
two arcs at it are replaced. Repeat this `k` times. -/
@[expose] def Hub.trim [Add G] [LE G] [DecidableEq G] [DecidableLE G] {n : ℕ}
    (A : Fin n → Fin n → WithTop G) : ℕ → Hub (Fin n) G → Hub (Fin n) G
  | 0, h => h
  | k + 1, h =>
    let x : Vector (WithTop G) n := .ofFn h.into
    let y : Vector (WithTop G) n := .ofFn h.out
    let replaces i j : Bool := A i j ≠ ⊤ ∧ x[i] + y[j] ≤ A i j
    let x' : Vector (WithTop G) n := .ofFn fun i =>
      if 1 < (List.finRange n).countP (replaces i) then x[i] else ⊤
    let y' : Vector (WithTop G) n := .ofFn fun j =>
      if 1 < (List.finRange n).countP fun i => x'[i] ≠ ⊤ && replaces i j then y[j] else ⊤
    trim A k ⟨fun i => x'[i], fun j => y'[j]⟩

/-- The hubs of `modularHubs`, without the arcs that do not pay for themselves. -/
@[expose] def trimmedModularHubs [AddCommGroup G] [LinearOrder G] (n : ℕ)
    (d A : Fin n → Fin n → WithTop G) : List (Hub (Fin n) G) :=
  (modularHubs (List.finRange n) d).map (Hub.trim A 3)

end Cslib.Algorithms.ShortestPaths
