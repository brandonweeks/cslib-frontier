/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Distances
import Mathlib.Tactic.Push
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# One entry of the tables of the entry-removal program

The loops that compute one distance (`stepN_loop`, `stepW_loop`) and one wait (`stepQ_loop`) from
the rows of the finished time-points.
-/

public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top encodeDist_coe)
variable {n m w ws M b : ℕ} {σ : St n m} {s : Memory.State}

@[simp] theorem set2_self {α β γ : Type*} [DecidableEq α] [DecidableEq β] (f : α → β → γ) (x : α)
    (y : β) (v : γ) : set2 f x y v x y = v := by simp [set2]

@[simp] theorem set2_set2 {α β γ : Type*} [DecidableEq α] [DecidableEq β] (f : α → β → γ) (x : α)
    (y : β) (u v : γ) : set2 (set2 f x y u) x y v = set2 f x y v := by
  funext i j; unfold set2; split_ifs <;> rfl

theorem set2_eq_self {α β γ : Type*} [DecidableEq α] [DecidableEq β] (f : α → β → γ) (x : α)
    (y : β) : set2 f x y (f x y) = f := by
  funext i j; unfold set2; split_ifs with h; exacts [by rw [h.1, h.2], rfl]

theorem set2_ne {α β γ : Type*} [DecidableEq α] [DecidableEq β] (f : α → β → γ) {x i : α}
    (y j : β) (v : γ) (h : i ≠ x) : set2 f x y v i j = f i j := by simp [set2, h]

/-! ### One entry of the table of distances -/

theorem stepN_loop (h : Holds w ws σ s) (hw : Room w (M + b)) (x y : Fin n)
    {f : Fin n → WithTop ℤ} (hf : ∀ z, z ≠ x → σ.T z y = f z) (hx : σ.rN x = ⊤)
    (hr : ∀ z, Bd M (σ.rN z)) (hb : ∀ z, Bd b (f z)) (hc : Bd (M + b) (σ.T x y)) :
    HT w s (forRangeProg stepN (⟨n, m, ws⟩, x, y) n) (5 * n) fun _ t =>
      Holds w ws { σ with
        T := set2 σ.T x y (σ.T x y ⊓ Finset.univ.inf fun z => σ.rN z + f z) } t := by
  rw [← pre_all]
  have hs : ∀ z, Bd (M + b) (σ.rN z + f z) := fun z => (hr z).add (hb z)
  refine loop (fun k t => Holds w ws { σ with
    T := set2 σ.T x y (σ.T x y ⊓ pre (fun z => σ.rN z + f z) k) } t)
    (h.cast (by simp [set2_eq_self])) (fun z t ht => ?_) fun _ ht => ht
  set R := σ.T x y ⊓ pre (fun z => σ.rN z + f z) z
  have hR : Bd (M + b) R := hc.inf (Bd.pre hs _)
  obtain ⟨v, hv, hvb, hvs⟩ : ∃ v, set2 σ.T x y R z y = v ∧ Bd (M + b) v ∧
      σ.rN z + v = σ.rN z + f z := by
    refine ⟨_, rfl, ?_⟩
    by_cases hz : z = x
    · subst hz; rw [set2_self, hx, top_add, top_add]; exact ⟨hR, rfl⟩
    · rw [set2_ne _ _ _ _ hz, hf z hz]; exact ⟨(hb z).mono (by omega), rfl⟩
  have hadd := hw.add ((hr z).mono (by omega : M ≤ M + b)) hvb
  unfold stepN
  refine rd (ht.lt_rN z) (ht.rN z) ?_
  refine rd (ht.lt_T z y) ((ht.T z y).trans (congrArg _ hv)) ?_
  refine cl (ht.addT hadd) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine (h₁.min_T x y (fit_add hadd)).mono (by omega) fun _ _ h₂ => h₂.cast ?_
  simp only [set2_self, set2_set2, hvs, pre_succ _ z.isLt, R, inf_assoc]

theorem stepW_loop (h : Holds w ws σ s) (hw : Room w (M + b)) (x y : Fin n)
    {f : Fin n → WithTop ℤ} (hf : ∀ z, z ≠ x → σ.T z y = f z)
    (hx : ∀ k, σ.net.wait x k ≠ ⊤ → σ.net.act k ≠ x)
    (hr : ∀ k, Bd M (σ.net.wait x k)) (hb : ∀ z, Bd b (f z)) (hP : ∀ z, Bd (M + b) (σ.P z y))
    (hc : Bd (M + b) (σ.T x y)) :
    HT w s (forRangeProg stepW (⟨n, m, ws⟩, x, y) m) (8 * m) fun _ t =>
      Holds w ws { σ with T := set2 σ.T x y (σ.T x y ⊓ Finset.univ.inf fun k =>
        σ.P (σ.net.tgt k) y ⊔ (σ.net.wait x k + f (σ.net.act k))) } t := by
  rw [← pre_all]
  set g : Fin m → WithTop ℤ := fun k =>
    σ.P (σ.net.tgt k) y ⊔ (σ.net.wait x k + f (σ.net.act k)) with hg
  have hs : ∀ k, Bd (M + b) (g k) := fun k => (hP _).sup ((hr k).add (hb _))
  refine loop (fun k t => Holds w ws { σ with T := set2 σ.T x y (σ.T x y ⊓ pre g k) } t)
    (h.cast (by simp [set2_eq_self])) (fun k t ht => ?_) fun _ ht => ht
  set R := σ.T x y ⊓ pre g k
  have hR : Bd (M + b) R := hc.inf (Bd.pre hs _)
  obtain ⟨v, hv, hvb, hvs⟩ : ∃ v, set2 σ.T x y R (σ.net.act k) y = v ∧ Bd (M + b) v ∧
      σ.net.wait x k + v = σ.net.wait x k + f (σ.net.act k) := by
    refine ⟨_, rfl, ?_⟩
    by_cases hz : σ.net.act k = x
    · rw [hz, set2_self, not_not.mp fun h => hx k h hz, top_add, top_add]; exact ⟨hR, rfl⟩
    · rw [set2_ne _ _ _ _ hz, hf _ hz]; exact ⟨(hb _).mono (by omega), rfl⟩
  have hadd := hw.add ((hr k).mono (by omega : M ≤ M + b)) hvb
  unfold stepW
  refine rd (ht.lt_act k) (ht.act k) <| rd (ht.lt_tgt k) (ht.tgt k) <|
    rd (ht.lt_wait x k) (ht.wait x k) <| rd (ht.lt_P _ y) (ht.P _ y) <|
    rd (ht.lt_T _ y) ((ht.T _ y).trans (congrArg _ hv)) ?_
  refine cl (ht.addT hadd) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine cl (maxT h₁) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine (h₁.min_T x y (fit_sup (hw.code (hP _)) (fit_add hadd))).mono (by omega)
    fun _ _ h₂ => h₂.cast ?_
  simp only [set2_self, set2_set2, hvs, pre_succ _ k.isLt, R, inf_assoc, hg]

/-! ### One entry of the table of waits -/

theorem stepQ_loop (h : Holds w ws σ s) (hw : Room w (M + b)) (x : Fin n) (k : Fin m)
    {f : Fin n → WithTop ℤ} (hf : ∀ z, z ≠ x → σ.Q z k = f z) (hx : σ.rN x = ⊤)
    (hr : ∀ z, Bd M (σ.rN z)) (hb : ∀ z, Bd b (f z)) (hc : Bd (M + b) (σ.Q x k)) :
    HT w s (forRangeProg stepQ (⟨n, m, ws⟩, x, k) n) (5 * n) fun _ t =>
      Holds w ws { σ with
        Q := set2 σ.Q x k (σ.Q x k ⊓ Finset.univ.inf fun z => σ.rN z + f z) } t := by
  rw [← pre_all]
  have hs : ∀ z, Bd (M + b) (σ.rN z + f z) := fun z => (hr z).add (hb z)
  refine loop (fun i t => Holds w ws { σ with
    Q := set2 σ.Q x k (σ.Q x k ⊓ pre (fun z => σ.rN z + f z) i) } t)
    (h.cast (by simp [set2_eq_self])) (fun z t ht => ?_) fun _ ht => ht
  set R := σ.Q x k ⊓ pre (fun z => σ.rN z + f z) z
  have hR : Bd (M + b) R := hc.inf (Bd.pre hs _)
  obtain ⟨v, hv, hvb, hvs⟩ : ∃ v, set2 σ.Q x k R z k = v ∧ Bd (M + b) v ∧
      σ.rN z + v = σ.rN z + f z := by
    refine ⟨_, rfl, ?_⟩
    by_cases hz : z = x
    · subst hz; rw [set2_self, hx, top_add, top_add]; exact ⟨hR, rfl⟩
    · rw [set2_ne _ _ _ _ hz, hf z hz]; exact ⟨(hb z).mono (by omega), rfl⟩
  have hadd := hw.add ((hr z).mono (by omega : M ≤ M + b)) hvb
  unfold stepQ
  refine rd (ht.lt_rN z) (ht.rN z) ?_
  refine rd (ht.lt_Q z k) ((ht.Q z k).trans (congrArg _ hv)) ?_
  refine cl (ht.addT hadd) fun _ _ h₁ => ?_
  obtain ⟨rfl, h₁⟩ := h₁
  refine (h₁.min_Q x k (fit_add hadd)).mono (by omega) fun _ _ h₂ => h₂.cast ?_
  simp only [set2_self, set2_set2, hvs, pre_succ _ z.isLt, R, inf_assoc]
end Cslib.Algorithms.WordRAM.EntryRemoval
