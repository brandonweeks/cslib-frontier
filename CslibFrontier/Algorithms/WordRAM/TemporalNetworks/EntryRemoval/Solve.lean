/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Tests
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# Correctness and cost of the entry-removal program

On a network in memory, `shrinkProg` writes the entries of `ExtendedSTNU.shrink` within
`150 (n + 1)³` memory operations (`shrinkProg_triple`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top encodeDist_coe)
variable {n m w ws M b : ℕ} {σ : St n m} {s : Memory.State}
variable {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {T : Fin n → Fin n → WithTop ℤ}
  {Q : Fin n → Fin m → WithTop ℤ}

/-! ### The tests of all entries -/

theorem Fine.foldl {ι : Type*} (g : ι → Entry (Fin n) (Fin m)) (l : List ι) (h : Fine N T Q M b) :
    Fine (l.foldl (fun N j => EntryRemoval.step T Q N (g j)) N) T Q M b := by
  induction l generalizing N with
  | nil => exact h
  | cons a l ih => exact ih (h.step _)

/-- The network after the tests of one row of requirements, and of one row of waits. -/
def reqRow (T : Fin n → Fin n → WithTop ℤ) (Q : Fin n → Fin m → WithTop ℤ)
    (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (i : Fin n) : ExtendedSTNU (Fin n) (Fin m) ℤ :=
  (List.finRange n).foldl (fun N j => step T Q N (.inl (i, j))) N

@[inherit_doc reqRow]
def waitRow (T : Fin n → Fin n → WithTop ℤ) (Q : Fin n → Fin m → WithTop ℤ)
    (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (x : Fin n) : ExtendedSTNU (Fin n) (Fin m) ℤ :=
  (List.finRange m).foldl (fun N k => step T Q N (.inr (x, k))) N

theorem Fine.rows {f : ExtendedSTNU (Fin n) (Fin m) ℤ → Fin n → ExtendedSTNU (Fin n) (Fin m) ℤ}
    (hf : ∀ N i, Fine N T Q M b → Fine (f N i) T Q M b) (l : List (Fin n)) (h : Fine N T Q M b) :
    Fine (l.foldl f N) T Q M b := by
  induction l generalizing N with
  | nil => exact h
  | cons a l ih => exact ih (hf _ _ h)

theorem Has.pos (h : Has w ws N T Q s) : 0 < s.frontier := by
  obtain ⟨σ, -, -, -, h⟩ := h; exact h.pos

private theorem testReqRows_loop (h : Has w ws N T Q s) (hw : Room w b) (hF : Fine N T Q M b) :
    HT w s (forRangeProg testReqRow ⟨n, m, ws⟩ n) (((12 * n + 27 * m + 5) * n + 1) * n) fun _ t =>
      Has w ws ((List.finRange n).foldl (reqRow T Q) N) T Q t := by
  refine loop (fun i t => Has w ws (((List.finRange n).take i).foldl (reqRow T Q) N) T Q t)
    (by simpa using h) (fun i t ht => ?_)
    fun t ht => by rwa [List.take_of_length_le (by simp)] at ht
  have hF₁ := hF.rows (f := reqRow T Q) (fun _ _ h => h.foldl _ _) ((List.finRange n).take i)
  rw [List.take_succ_finRange (Fin.isLt _), List.foldl_concat]
  generalize ((List.finRange n).take i).foldl (reqRow T Q) N = N₁ at *
  unfold testReqRow
  refine rd ht.pos rfl ?_
  refine (loop (c := 12 * n + 27 * m + 5) (fun j t => Has w ws
    (((List.finRange n).take j).foldl (fun N j => step T Q N (.inl (i, j))) N₁) T Q t)
    (by simpa using ht) (fun j t ht => ?_)
    fun t ht => by rwa [List.take_of_length_le (by simp)] at ht).mono
      (show (12 * n + 27 * m + 5) * n ≤ _ by omega) fun _ _ h => h
  rw [List.take_succ_finRange (Fin.isLt _), List.foldl_concat]
  exact testReq_triple ht hw (hF₁.foldl _ _) i j

private theorem testWaitRows_loop (h : Has w ws N T Q s) (hw : Room w b) (hF : Fine N T Q M b) :
    HT w s (forRangeProg testWaitRow ⟨n, m, ws⟩ n) (((11 * n + 21 * m + 10) * m + 1) * n) fun _ t =>
      Has w ws ((List.finRange n).foldl (waitRow T Q) N) T Q t := by
  refine loop (fun i t => Has w ws (((List.finRange n).take i).foldl (waitRow T Q) N) T Q t)
    (by simpa using h) (fun x t ht => ?_)
    fun t ht => by rwa [List.take_of_length_le (by simp)] at ht
  have hF₁ := hF.rows (f := waitRow T Q) (fun _ _ h => h.foldl _ _) ((List.finRange n).take x)
  rw [List.take_succ_finRange (Fin.isLt _), List.foldl_concat]
  generalize ((List.finRange n).take x).foldl (waitRow T Q) N = N₁ at *
  unfold testWaitRow
  refine rd ht.pos rfl ?_
  refine (loop (c := 11 * n + 21 * m + 10) (fun k t => Has w ws
    (((List.finRange m).take k).foldl (fun N k => step T Q N (.inr (x, k))) N₁) T Q t)
    (by simpa using ht) (fun k t ht => ?_)
    fun t ht => by rwa [List.take_of_length_le (by simp)] at ht).mono
      (show (11 * n + 21 * m + 10) * m ≤ _ by omega) fun _ _ h => h
  rw [List.take_succ_finRange (Fin.isLt _), List.foldl_concat]
  exact testWait_triple ht hw (hF₁.foldl _ _) x k

/-- The order of the tests: the requirements row by row, then the waits row by row. -/
def entries (n m : ℕ) : List (Entry (Fin n) (Fin m)) :=
  ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => .inl (i, j)) ++
    (List.finRange n).flatMap fun x => (List.finRange m).map fun k => .inr (x, k)

theorem mem_entries (e : Entry (Fin n) (Fin m)) : e ∈ entries n m := by
  rcases e with ⟨i, j⟩ | ⟨x, k⟩ <;> simp [entries]

private theorem foldl_rows (N : ExtendedSTNU (Fin n) (Fin m) ℤ) :
    (List.finRange n).foldl (waitRow T Q) ((List.finRange n).foldl (reqRow T Q) N) =
      ExtendedSTNU.quickShrink T Q (entries n m) N := by
  rw [quickShrink_eq_foldl, entries, List.foldl_append, List.foldl_flatMap, List.foldl_flatMap]
  simp only [List.foldl_map]
  rfl

/-! ### The whole computation -/

/-- The conditions under which the program removes the right entries. -/
structure Good (N : ExtendedSTNU (Fin n) (Fin m) ℤ) : Prop where
  dispatchable : N.IsDispatchable
  wellFormed : N.WellFormed
  lower_lt_upper k : N.lower k < N.upper k
  onlyLinksFix : N.OnlyLinksFix

/-- The state after the workspace has been cleared. -/
def cleared (N : ExtendedSTNU (Fin n) (Fin m) ℤ) : St n m :=
  ⟨N, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => false, fun _ => 0, fun _ => 0⟩

/-- A bound for the memory operations of `solve`. -/
def solveCost (n m : ℕ) : ℕ :=
  1 + (9 * n + 21 * m + 2) * n + n + ((5 * n + 1) * n + 1) * n +
    ((9 * n + 21 * m + 2) * n + (5 * n + 8 * m + 2) * n + (5 * n + 5) * m + 7 * n + 21 * m + 3) * n
    + ((12 * n + 27 * m + 5) * n + 1) * n + ((11 * n + 21 * m + 10) * m + 1) * n

private theorem solve_triple (h : Holds w ws (cleared N) s) (hw : Room w (2 * (n * M) + M))
    (hbd : NetBd N M) (hN : Good N) :
    HT w s (solve ⟨n, m, ws⟩) (solveCost n m) fun _ t =>
      ∃ σ : St n m, σ.net = ExtendedSTNU.shrink (List.finRange n) (entries n m) N ∧
        Holds w ws σ t := by
  have hlo := hN.wellFormed.lower_pos
  have hup : ∀ k, 0 < N.upper k := fun k => (hlo k).trans (hN.lower_lt_upper k)
  have h0 : ∀ x y, 0 ≤ zeroDiag N.nonnegPart x y := fun x y => by
    unfold zeroDiag; split_ifs; exacts [le_rfl, nonnegPart_nonneg _ _ _]
  unfold solve solveCost
  refine rd h.pos rfl ?_
  refine cl (initP_loop h (hw.mono (by omega)) hbd hlo hup) fun _ _ ⟨rN, rP, h₁⟩ => ?_
  refine cl (diag_loop h₁ (hw.fits.of_le (by omega))) fun _ _ h₂ => ?_
  refine cl (fwPivot_loop h₂ (hw.mono (b := n * M) (by omega)) h0 fun k hk x y => bd_fw hbd hk x y)
    fun _ _ h₃ => ?_
  refine cl (rounds_loop h₃ hw hbd hN.dispatchable hN.wellFormed
    ⟨rfl, fw_eq_nonnegDist N, ∅, by simp [cleared], ⟨by simp, by simp, fun _ _ => bd_zero,
      fun _ _ => bd_zero⟩, by simp⟩) fun _ _ ⟨σ, hnet, hT, hQ, hbT, hbQ, h₄⟩ => ?_
  have hF : Fine N σ.T σ.Q M (2 * (n * M) + M) :=
    ⟨hbd, hlo, hup, by omega, fun i j => (hbT i j).mono (by omega),
      fun i k => (hbQ i k).mono (by omega)⟩
  refine cl (testReqRows_loop ⟨σ, hnet, rfl, rfl, h₄⟩ hw hF) fun _ _ h₅ => ?_
  refine (testWaitRows_loop h₅ hw (hF.rows (f := reqRow σ.T σ.Q)
    (fun _ _ h => h.foldl _ _) _)).mono (by omega) fun _ _ ⟨σ', h₆, _, _, h₇⟩ => ⟨σ', ?_, h₇⟩
  rw [h₆, foldl_rows, hT, hQ]
  exact hN.dispatchable.quickShrink_eq hN.wellFormed (List.mem_finRange ·) hN.lower_lt_upper
    hN.onlyLinksFix _

/-! ### Clearing the workspace and writing the output -/

/-- `s` after `k` cells from `src` on have been copied to `dst`. -/
def copied (s : Memory.State) (src dst k : ℕ) : Memory.State :=
  ⟨fun a => if dst ≤ a ∧ a < dst + k then s.mem (src + (a - dst)) else s.mem a, s.frontier⟩

private theorem copyCell_loop (hs : ∀ a, Fits w (s.mem a)) {src dst k : ℕ} (h₁ : src + k ≤ dst)
    (h₂ : dst + k ≤ s.frontier) :
    HT w s (forRangeProg copyCell (src, dst) k) (2 * k) fun _ t => t = copied s src dst k := by
  refine loop (c := 2) (fun i t => t = copied s src dst i)
    (by unfold copied; simp [show ∀ a, ¬ (dst ≤ a ∧ a < dst) by omega]) ?_ fun _ h => h
  rintro i _ rfl
  have hi := i.isLt
  have hr : (copied s src dst i).mem (src + i) = s.mem (src + i) :=
    ite_eq_right (by omega)
  unfold copyCell
  refine rd (show src + i.val < s.frontier by omega) hr ?_
  refine Memory.FramedTriple.write (show dst + i.val < s.frontier by omega) (hs _) trivial ?_
  unfold copied
  congr 1
  funext a
  rw [Function.update_apply]
  by_cases ha : a = dst + i
  · subst ha; simp
  · simp only [ha, ite_false]; congr 1; exact propext (by omega)

/-- `s` after `k` cells from `a` on have been cleared. -/
def clear (s : Memory.State) (a k : ℕ) : Memory.State :=
  ⟨fun c => if a ≤ c ∧ c < a + k then 0 else s.mem c, s.frontier⟩

private theorem clearCell_loop {a k : ℕ} (h : a + k ≤ s.frontier) :
    HT w s (forRangeProg clearCell a k) (1 * k) fun _ t => t = clear s a k := by
  refine loop (fun i t => t = clear s a i)
    (by unfold clear; simp [show ∀ c, ¬ (a ≤ c ∧ c < a) by omega]) ?_ fun _ h => h
  rintro i _ rfl
  have hi := i.isLt
  unfold clearCell
  refine Memory.FramedTriple.write (show a + i.val < s.frontier by omega) (Nat.two_pow_pos w)
    trivial ?_
  unfold clear
  congr 1
  funext c
  rw [Function.update_apply]
  by_cases hc : c = a + i
  · subst hc; simp
  · simp only [hc, ite_false]; congr 1; exact propext (by omega)

/-- A matrix row by row. -/
def grid {p q : ℕ} (f : Fin p → Fin q → ℕ) : List ℕ :=
  (List.finRange p).flatMap fun i => (List.finRange q).map fun j => f i j

theorem length_grid {p q : ℕ} (f : Fin p → Fin q → ℕ) : (grid f).length = p * q := by
  simp [grid, List.length_flatMap]

/-- An array that agrees with a matrix holds it row by row. -/
private theorem holds_grid {p q : ℕ} {f : Fin p → Fin q → ℕ} {g : ℕ → ℕ} {a : ℕ}
    (h : ∀ (i : Fin p) (j : Fin q), g (a + (i * q + j)) = f i j) :
    Block.HoldsList a (grid f) g := by
  rintro ⟨c, hc⟩
  rw [length_grid] at hc
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hc
  have e : c / q * q + c % q = c := by rw [mul_comm]; exact Nat.div_add_mod c q
  have h₁ := h ⟨c / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨c % q, Nat.mod_lt _ hq⟩
  have h₂ := List.getD_flatMap_ofFn f 0 ⟨c / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    ⟨c % q, Nat.mod_lt _ hq⟩
  simp only [e] at h₁ h₂
  change g (a + c) = (grid f)[c]
  rw [h₁, ← h₂, List.getElem_eq_getD 0]
  simp only [grid, List.ofFn_eq_map]

/-- The entries of a network as words: the requirements row by row, then the waits. -/
def netWords (N : ExtendedSTNU (Fin n) (Fin m) ℤ) : List ℕ :=
  grid (fun i j => encodeDist (N.req i j)) ++ grid fun i k => encodeDist (N.wait i k)

private theorem length_netWords (N : ExtendedSTNU (Fin n) (Fin m) ℤ) :
    (netWords N).length = n * n + n * m := by
  simp [netWords, length_grid]

private theorem writeOut_triple (h : Holds w ws σ s) (hf : Fits w (ws + wsSize n m)) :
    HT w s (writeOut ⟨n, m, ws⟩) (1 + 2 * (n * n) + 2 * (n * m)) fun r t =>
      outputList t.mem r = netWords σ.net ∧ r + (netWords σ.net).length < ws + wsSize n m := by
  have hfr := h.fr
  have hb := h.base
  have ho : Lay.out ⟨n, m, ws⟩ = ws + n * n + n * n + n * m + n + n + n := rfl
  have hl : n * n + n * m < wsSize n m := by unfold wsSize; omega
  set o := Lay.out ⟨n, m, ws⟩
  have hsz : o + 1 + n * n + n * m = ws + wsSize n m := by unfold wsSize; omega
  have h₁ := h.setOut (v := n * n + n * m) (hf.of_le (by omega))
  unfold writeOut
  refine Memory.FramedTriple.mono (c := (1 + 2 * (n * n) + 2 * (n * m) - 1) + 1)
    (Memory.FramedTriple.write_bind_of_mem h.lt_out (hf.of_le (show n * n + n * m ≤ _ by omega))
      trivial ?_) (by omega) fun _ _ h => h
  refine cl (copyCell_loop h₁.fit (src := 3) (dst := o + 1) (k := n * n) (by omega)
    (show o + 1 + n * n ≤ s.frontier by omega)) fun _ t ht => ?_
  subst ht
  refine cl (copyCell_loop (k := n * m) (dst := o + 1 + n * n)
    (src := 3 + n * n + m + m + m + m) (fun a => ?_) (by omega)
    (show o + 1 + n * n + n * m ≤ s.frontier by omega)) fun _ t ht => ?_
  · unfold copied; dsimp only; split_ifs <;> exact h₁.fit _
  subst ht
  refine .pure ⟨outputList_eq_iff.mpr ⟨?_, Block.HoldsList.append (holds_grid fun i j => ?_)
    (holds_grid fun i k => ?_)⟩, by rw [length_netWords]; omega⟩
  · rw [length_netWords]
    unfold copied
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Function.update_self]
  · have := cell_lt i.isLt j.isLt
    unfold copied
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Function.update_of_ne (by omega), ← h.req]
    congr 1; omega
  · have := cell_lt i.isLt k.isLt
    rw [length_grid]
    unfold copied
    dsimp only
    rw [ite_eq_left (by omega), ite_eq_right (by omega), Function.update_of_ne (by omega),
      ← h.wait]
    congr 1; omega

/-- The memory holds the network `N` as the input, and nothing else is allocated. -/
structure Input (w : ℕ) (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (s : Memory.State) : Prop where
  fit a : Fits w (s.mem a)
  fr : s.frontier = 3 + n * n + 4 * m + n * m
  req (i j : Fin n) : s.mem (3 + i * n + j) = encodeDist (N.req i j)
  act (k : Fin m) : s.mem (3 + n * n + k) = N.act k
  tgt (k : Fin m) : s.mem (3 + n * n + m + k) = N.tgt k
  low (k : Fin m) : s.mem (3 + n * n + m + m + k) = encodeDist (N.lower k)
  upp (k : Fin m) : s.mem (3 + n * n + m + m + m + k) = encodeDist (N.upper k)
  wait (i : Fin n) (k : Fin m) :
    s.mem (3 + n * n + m + m + m + m + i * m + k) = encodeDist (N.wait i k)

theorem Input.holds (h : Input w N s) :
    Holds w s.frontier (cleared N)
      (clear ⟨s.mem, s.frontier + wsSize n m⟩ s.frontier (wsSize n m)) := by
  have hfr := h.fr
  have lo {a : ℕ} (ha : a < s.frontier) :
      (clear ⟨s.mem, s.frontier + wsSize n m⟩ s.frontier (wsSize n m)).mem a = s.mem a :=
    ite_eq_right (by omega)
  have hi {a : ℕ} (ha : s.frontier ≤ a) (ha' : a < s.frontier + wsSize n m) :
      (clear ⟨s.mem, s.frontier + wsSize n m⟩ s.frontier (wsSize n m)).mem a = 0 :=
    ite_eq_left ⟨ha, ha'⟩
  have hsz : wsSize n m = 3 * (n * n) + 2 * (n * m) + 3 * n + 1 := rfl
  exact
  { fit a := by
      unfold clear; dsimp only; split_ifs
      exacts [Nat.two_pow_pos w, h.fit a]
    fr := le_rfl
    base := by omega
    req i j := by have := cell_lt i.isLt j.isLt; exact (lo (by omega)).trans (h.req i j)
    act k := by have := k.isLt; exact (lo (by omega)).trans (h.act k)
    tgt k := by have := k.isLt; exact (lo (by omega)).trans (h.tgt k)
    low k := by have := k.isLt; exact (lo (by omega)).trans (h.low k)
    upp k := by have := k.isLt; exact (lo (by omega)).trans (h.upp k)
    wait i j := by have := cell_lt i.isLt j.isLt; exact (lo (by omega)).trans (h.wait i j)
    P i j := by have := cell_lt i.isLt j.isLt; exact hi (by omega) (by omega)
    T i j := by have := cell_lt i.isLt j.isLt; exact hi (by omega) (by omega)
    Q i j := by have := cell_lt i.isLt j.isLt; exact hi (by omega) (by omega)
    done k := by have := k.isLt; exact hi (by omega) (by omega)
    rN k := by have := k.isLt; exact hi (by omega) (by omega)
    rP k := by have := k.isLt; exact hi (by omega) (by omega) }

/-- The cost of the program in memory operations is cubic. -/
private theorem cost_le (hmn : m ≤ n) :
    1 * wsSize n m + (solveCost n m + (1 + 2 * (n * n) + 2 * (n * m))) + 1 ≤ 150 * (n + 1) ^ 3 := by
  have h₁ : n * m ≤ n * n := Nat.mul_le_mul_left n hmn
  have h₂ : m * m ≤ n * n := Nat.mul_le_mul hmn hmn
  have h₃ : n * (n * m) ≤ n * (n * n) := Nat.mul_le_mul_left n h₁
  have h₄ : n * (m * m) ≤ n * (n * n) := Nat.mul_le_mul_left n h₂
  unfold wsSize solveCost
  nlinarith only [h₁, h₂, h₃, h₄, hmn]

theorem shrinkProg_triple (h : Input w N s) (hw : Room w (2 * (n * M) + M))
    (hf : Fits w (s.frontier + wsSize n m)) (hbd : NetBd N M) (hN : Good N) :
    HT w s (shrinkProg (n, m)) (150 * (n + 1) ^ 3) fun r t =>
      outputList t.mem r = netWords (ExtendedSTNU.shrink (List.finRange n) (entries n m) N) ∧
        Fits w (r + (netWords (ExtendedSTNU.shrink (List.finRange n) (entries n m) N)).length) := by
  have hmn : m ≤ n := by
    simpa using Fintype.card_le_of_injective _ hN.wellFormed.tgt_injective
  refine Memory.FramedTriple.mono ?_ (cost_le hmn) fun _ _ h => h
  unfold shrinkProg
  refine Memory.FramedTriple.allocBlockDirty_bind hf ?_
  refine cl (c₁ := 1 * wsSize n m) (clearCell_loop le_rfl) fun _ t ht => ?_
  subst ht
  refine cl (c₁ := solveCost n m) (solve_triple h.holds hw hbd hN) fun _ t ⟨σ, hσ, h₁⟩ => ?_
  refine (writeOut_triple h₁ hf).mono (by dsimp only; omega) fun r t ⟨h₂, h₃⟩ => ?_
  rw [hσ] at h₂ h₃
  exact ⟨h₂, hf.of_le h₃.le⟩
end Cslib.Algorithms.WordRAM.EntryRemoval
