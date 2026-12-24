/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Horizon
public import CslibFrontier.Algorithms.TemporalNetworks.Store
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A checker for conditional temporal networks

`CSTN.check` decides whether a conditional network with whole numbers as bounds has a viable dynamic
strategy that ends within a given horizon, and `CSTN.isConsistent` whether it has one at all. The
answers also hold for other time domains, such as the real numbers, if the bounds are multiples of
one positive number. This covers rational bounds (`CSTN.exists_eq_scale`).

The program keeps a table with the largest lower bound found so far for every time-point and
q-label. In each round it applies the three rules of `Conditional.Propagation` to all of them. It
stops when a bound cannot hold, or when nothing changes.

## Proof

Every entry of the table is a bound that the rules derive. So a positive one for the time-point at
`0`, under a label without `unknown`, is a contradiction. One above the horizon implies that there
is a contradiction, by `CSTN.Bound.le_horizon`. If a round
changes nothing, then the table contains every bound that the rules derive, or a greater one, by
induction on the derivation. In every other round an entry rises, and none can rise above the
horizon. As the entries are whole numbers, the program stops.

For the answer without a horizon, the one of `Conditional.Horizon` is used.

## Relation to the source

The program follows Algorithm 1 of [HunsbergerPosenato2018Simpler][HunsbergerPosenato2018Simpler],
and `CSTN.isConsistent_iff_scale` is Theorem 1 there, for the definitions of `Conditional.Basic`.
These have no times before that of `zero`, as the algorithm of the source requires but not its
definition. The program differs as follows.

* A round applies the rules to all bounds, and `qR3*` to all pairs of them. In the source a round
  starts from the bounds that the last one found.
* A bound is only compared with those for the same time-point and q-label. The source also drops one
  that follows from a bound with another label.
* It also stops when a bound is above the horizon. The source would find the contradiction later.
* The horizon is `(n - 1) * M`, for the number `n` of time-points and the longest delay `M` that a
  constraint requires. In the source it is `n * M`.
* The source has rational bounds and notes that they can be put over a common denominator. Here the
  program has whole numbers, and `CSTN.scale` gives the network with the denominator.
* The source has real times. Here they lie in any linearly ordered commutative group.
* There is no claim about the running time. The table has `n * 4 ^ k` entries for `k` propositions,
  and the program is written for a short proof and not for speed.

## Main definitions

* `CSTN.check`: the program for a given horizon.
* `CSTN.isConsistent`: the program without one.
* `CSTN.scale`: the network with the bounds as multiples of one element.

## Main results

* `CSTN.check_iff_not_hasContradiction`: `check` answers whether the rules give a contradiction.
* `CSTN.check_iff`: it answers whether there is a viable dynamic strategy within the horizon.
* `CSTN.isConsistent_iff`, `CSTN.isConsistent_iff_scale`: `isConsistent` answers whether there is a
  viable dynamic strategy, for whole numbers as times and in general.
* `CSTN.exists_eq_scale`: every finite network with rational bounds is a scaled one.

## References

* [Hunsberger and Posenato, *Simpler and Faster Algorithm for Checking the Dynamic Consistency of
  Conditional Simple Temporal Networks*][HunsbergerPosenato2018Simpler], Algorithm 1 and Theorem 1.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.CSTN

variable {n k c : ℕ}

/-! ### The program -/

/-- The entries of a q-label, numbered. -/
private def litEquiv : QLit ≃ Fin 4 where
  toFun | .none => 0 | .is true => 1 | .is false => 2 | .unknown => 3
  invFun | 0 => .none | 1 => .is true | 2 => .is false | 3 => .unknown
  left_inv := by rintro (_ | (_ | _) | _) <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The entries of a label, numbered. -/
private def optEquiv : Option Bool ≃ Fin 3 where
  toFun | none => 0 | some true => 1 | some false => 2
  invFun | 0 => none | 1 => some true | 2 => some false
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- All q-labels, numbered. -/
private def qlabelEquiv (k : ℕ) : (Fin k → QLit) ≃ Fin (4 ^ k) :=
  (Equiv.arrowCongr (.refl _) litEquiv).trans finFunctionFinEquiv

/-- All labels, numbered. -/
private def labelEquiv (k : ℕ) : (Fin k → Option Bool) ≃ Fin (3 ^ k) :=
  (Equiv.arrowCongr (.refl _) optEquiv).trans finFunctionFinEquiv

/-- The entries of the table: one for every time-point and q-label. -/
private def cellEquiv (n k : ℕ) : Fin n × (Fin k → QLit) ≃ Fin (n * 4 ^ k) :=
  (Equiv.prodCongr (.refl _) (qlabelEquiv k)).trans finProdFinEquiv

/-- All elements of a numbered type. -/
private def listAll {α : Type*} (e : α ≃ Fin c) : List α := (List.finRange c).map e.symm

private theorem mem_listAll {α : Type*} (e : α ≃ Fin c) (a : α) : a ∈ listAll e := by
  simp only [listAll, List.mem_map, List.mem_finRange, true_and]
  exact ⟨e a, e.symm_apply_apply a⟩

/-- The largest bound found so far for a time-point and a q-label, or `⊥`. -/
private abbrev Table (n k : ℕ) := Fin n × (Fin k → QLit) → WithBot ℤ

/-- A label as a q-label. -/
private abbrev toQ (l : Fin k → Option Bool) : Fin k → QLit := fun p => .ofOption (l p)

/-- What the rule `LP` gives for the bound `d` of `y` under the label `m`. -/
private def viaLP (N : CSTN (Fin n) (Fin k) ℤ) (h : ℤ) (y : Fin n) (m : Fin k → Option Bool)
    (d : ℤ) : List ((Fin n × (Fin k → QLit)) × ℤ) :=
  ((N.zero, toQ m), d - h) ::
    (List.finRange n).flatMap fun x => (listAll (labelEquiv k)).flatMap fun l =>
      match N.con x y l with
      | ⊤ => []
      | (w : ℤ) => if ∀ p, l p = none ∨ m p = none ∨ l p = m p then
          [((x, toQ fun p => (l p).or (m p)), d - w)] else []

/-- What the rules `qR0` and `qR3*` give for the bound `e` of `y` under the q-label `b`. -/
private def viaR (N : CSTN (Fin n) (Fin k) ℤ) (T : Table n k) (y : Fin n) (b : Fin k → QLit)
    (e : ℤ) : List ((Fin n × (Fin k → QLit)) × ℤ) :=
  (List.finRange k).flatMap fun p => if b p = .none then [] else
    (if N.obs p = y ∧ 0 < e then [((y, Function.update b p .none), e)] else []) ++
    (listAll (qlabelEquiv k)).flatMap fun a => if a p = .none then
      match T (N.obs p, a) with
      | ⊥ => []
      | (d : ℤ) => if 0 < d then
          [((y, fun q => (a q).star (Function.update b p .none q)), min d e)] else []
    else []

/-- Everything that one use of a rule gives for the bounds in `T`. -/
private def conclusions (N : CSTN (Fin n) (Fin k) ℤ) (h : ℤ) (T : Table n k) :
    List ((Fin n × (Fin k → QLit)) × ℤ) :=
  ((List.finRange n).map fun x => ((x, fun _ : Fin k => QLit.none), (0 : ℤ))) ++
  (List.finRange n).flatMap fun y =>
    ((listAll (labelEquiv k)).flatMap fun (m : Fin k → Option Bool) => match T (y, toQ m) with
      | ⊥ => []
      | (d : ℤ) => viaLP N h y m d) ++
    (listAll (qlabelEquiv k)).flatMap fun (b : Fin k → QLit) => match T (y, b) with
      | ⊥ => []
      | (e : ℤ) => viaR N T y b e

/-- Raise the entries of the stored table to the given bounds. -/
private def raise {α : Type*} (e : α ≃ Fin c) (v : Vector (WithBot ℤ) c) (l : List (α × ℤ)) :
    Vector (WithBot ℤ) c :=
  l.foldl (fun v q => v.set (e q.1) (max (fetch e v q.1) q.2)) v

section Raise

variable {α : Type*} {e : α ≃ Fin c}

private theorem le_raise (l : List (α × ℤ)) (v : Vector (WithBot ℤ) c) :
    fetch e v ≤ fetch e (raise e v l) := by
  classical
  induction l generalizing v with
  | nil => exact le_rfl
  | cons q l ih =>
    refine le_trans (fun a => ?_) (ih _)
    rw [fetch_set, Function.update_apply]
    split_ifs with h
    exacts [h ▸ le_max_left _ _, le_rfl]

private theorem le_raise_of_mem {l : List (α × ℤ)} {q : α × ℤ} (hq : q ∈ l)
    (v : Vector (WithBot ℤ) c) : (q.2 : WithBot ℤ) ≤ fetch e (raise e v l) q.1 := by
  classical
  induction l generalizing v with
  | nil => simp at hq
  | cons r l ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · refine le_trans ?_ (le_raise l _ q.1)
      rw [fetch_set, Function.update_self]
      exact le_max_right _ _
    · exact ih hq _

/-- An entry is an old one, or one of the given bounds. -/
private theorem raise_induction {R : α → ℤ → Prop} {l : List (α × ℤ)}
    {v : Vector (WithBot ℤ) c} (hv : ∀ a d, fetch e v a = (d : ℤ) → R a d)
    (hl : ∀ q ∈ l, R q.1 q.2) {a : α} {d : ℤ} (h : fetch e (raise e v l) a = d) : R a d := by
  classical
  induction l generalizing v with
  | nil => exact hv a d h
  | cons q l ih =>
    refine ih (fun b d hb => ?_) (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h
    rw [fetch_set, Function.update_apply] at hb
    split_ifs at hb with hbq
    · subst hbq
      rcases max_choice (fetch e v q.1) (q.2 : WithBot ℤ) with hm | hm <;> rw [hm] at hb
      · exact hv _ _ hb
      · exact WithBot.coe_injective hb ▸ hl q List.mem_cons_self
    · exact hv b d hb

end Raise

/-- Some bound cannot hold: a positive one for the time-point at `0`, under a label without
`unknown`, or one above the horizon. -/
private def Fails (N : CSTN (Fin n) (Fin k) ℤ) (h : ℤ) (T : Table n k) : Prop :=
  (∃ l ∈ listAll (labelEquiv k), 0 < T (N.zero, toQ l)) ∨ ∃ i ∈ listAll (cellEquiv n k), h < T i

private instance (N : CSTN (Fin n) (Fin k) ℤ) (h : ℤ) (T : Table n k) : Decidable (N.Fails h T) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- How far a bound can still rise. -/
private def room (h : ℤ) : WithBot ℤ → ℕ∞
  | ⊥ => ⊤
  | (d : ℤ) => (h + 1 - d).toNat

private theorem room_lt {h : ℤ} {a b : WithBot ℤ} (hab : a < b) (hb : b ≤ h) :
    room h b < room h a := by
  induction b with
  | bot => simp at hab
  | coe b =>
    induction a with
    | bot => exact ENat.natCast_lt_top _
    | coe a =>
      have h₁ : a < b := by exact_mod_cast hab
      have h₂ : b ≤ h := by exact_mod_cast hb
      simp only [room, Nat.cast_lt]
      omega

/-- One round: use every rule on every bound. -/
private def round (N : CSTN (Fin n) (Fin k) ℤ) (h : ℤ) (v : Vector (WithBot ℤ) (n * 4 ^ k)) :
    Vector (WithBot ℤ) (n * 4 ^ k) :=
  raise (cellEquiv n k) v (N.conclusions h (fetch (cellEquiv n k) v))

/-- How far the entries of the table can still rise. It decreases in every round. -/
private def potential (h : ℤ) (v : Vector (WithBot ℤ) (n * 4 ^ k)) :
    Fin n × (Fin k → QLit) → ℕ∞ :=
  fun i => room h (fetch (cellEquiv n k) v i)

private theorem potential_round_lt {N : CSTN (Fin n) (Fin k) ℤ} {h : ℤ}
    {v : Vector (WithBot ℤ) (n * 4 ^ k)}
    (hf : ¬ N.Fails h (fetch (cellEquiv n k) (N.round h v))) (hv : N.round h v ≠ v) :
    potential h (N.round h v) < potential h v := by
  have hle : fetch (cellEquiv n k) v ≤ fetch (cellEquiv n k) (N.round h v) := le_raise _ _
  have hh : ∀ i, fetch (cellEquiv n k) (N.round h v) i ≤ h := fun i =>
    not_lt.mp fun hi => hf (.inr ⟨i, mem_listAll _ i, hi⟩)
  refine lt_of_le_not_ge (fun i => ?_) fun hc => hv (Vector.ext fun i hi => ?_)
  · rcases (hle i).eq_or_lt with h' | h'
    exacts [(congrArg (room h) h').ge, (room_lt h' (hh i)).le]
  · have := (hle ((cellEquiv n k).symm ⟨i, hi⟩)).eq_or_lt.resolve_right fun h' =>
      absurd (room_lt h' (hh _)) (not_lt.mpr (hc _))
    simpa [fetch] using this.symm

/-- Rounds, until a bound fails or nothing changes. -/
private def saturate (N : CSTN (Fin n) (Fin k) ℤ) (h : ℤ) (v : Vector (WithBot ℤ) (n * 4 ^ k)) :
    Bool :=
  let v' := N.round h v
  if _ : N.Fails h (fetch (cellEquiv n k) v') then false
  else if _ : v' = v then true
  else saturate N h v'
termination_by wellFounded_lt.wrap (potential h v)
decreasing_by exact potential_round_lt ‹_› ‹_›

/-- Decides whether a network with whole numbers as bounds has a viable dynamic strategy that ends
within the horizon `h` (`check_iff`). -/
def check (N : CSTN (Fin n) (Fin k) ℤ) (h : ℤ) : Bool :=
  N.saturate h (store (cellEquiv n k) fun _ => ⊥)

/-- The longest delay that a constraint requires, or `0`. -/
private def maxDelay (N : CSTN (Fin n) (Fin k) ℤ) : ℕ :=
  Finset.univ.sup fun x => Finset.univ.sup fun y => Finset.univ.sup fun l =>
    match N.con x y l with
    | ⊤ => 0
    | (w : ℤ) => (-w).toNat

/-- Decides whether a network with whole numbers as bounds has a viable dynamic strategy
(`isConsistent_iff`). -/
def isConsistent (N : CSTN (Fin n) (Fin k) ℤ) : Bool :=
  N.check ((n - 1 : ℕ) * N.maxDelay)

/-! ### Correctness -/

variable {N : CSTN (Fin n) (Fin k) ℤ} {h : ℤ}

/-- All entries of the table are derived bounds. -/
private def Sound (N : CSTN (Fin n) (Fin k) ℤ) (h : ℤ) (T : Table n k) : Prop :=
  ∀ i d, T i = (d : ℤ) → N.Bound h i.1 i.2 d

private theorem Sound.conclusions {T : Table n k} (hT : N.Sound h T) :
    ∀ q ∈ N.conclusions h T, N.Bound h q.1.1 q.1.2 q.2 := by
  intro q hq
  simp only [CSTN.conclusions, List.mem_append, List.mem_map, List.mem_flatMap] at hq
  rcases hq with ⟨x, -, rfl⟩ | ⟨y, -, ⟨m, -, hq⟩ | ⟨b, -, hq⟩⟩
  · exact .init x
  · split at hq
    · simp at hq
    rename_i d hd
    have hd := hT _ _ hd
    simp only [viaLP, List.mem_cons, List.mem_flatMap] at hq
    rcases hq with rfl | ⟨x, -, l, -, hq⟩
    · exact .horizon hd
    split at hq
    · simp at hq
    rename_i w hw
    split_ifs at hq with hlm
    · rw [List.mem_singleton] at hq
      subst hq
      refine .lp hw hd (fun _ => rfl) fun p b b' hl hm => ?_
      simpa [hl, hm] using hlm p
    · simp at hq
  · split at hq
    · simp at hq
    rename_i e he
    have he := hT _ _ he
    simp only [viaR, List.mem_flatMap] at hq
    obtain ⟨p, -, hq⟩ := hq
    by_cases hb : b p = .none
    · simp [hb] at hq
    rw [ite_eq_right hb] at hq
    rcases List.mem_append.mp hq with hq | hq
    · split_ifs at hq with ho
      · rw [List.mem_singleton] at hq
        subst hq
        obtain ⟨rfl, h0⟩ := ho
        exact .r0 h0 he
      · simp at hq
    · obtain ⟨a, -, hq⟩ := List.mem_flatMap.mp hq
      split_ifs at hq with ha
      · split at hq
        · simp at hq
        rename_i d hd
        split_ifs at hq with h0
        · rw [List.mem_singleton] at hq
          subst hq
          exact .r3 h0 ha hb (hT _ _ hd) he
        · simp at hq
      · simp at hq

/-- A table that no rule can raise contains all bounds. -/
private theorem Bound.le_table {T : Table n k}
    (hT : ∀ q ∈ N.conclusions h T, (q.2 : WithBot ℤ) ≤ T q.1) {x : Fin n} {a : Fin k → QLit}
    {d : ℤ} (hb : N.Bound h x a d) : (d : WithBot ℤ) ≤ T (x, a) := by
  have coe : ∀ {d : ℤ} {t : WithBot ℤ}, (d : WithBot ℤ) ≤ t → ∃ d' : ℤ, t = d' ∧ d ≤ d' := by
    intro d t ht
    obtain ⟨d', rfl, h'⟩ := WithBot.coe_le_iff.mp ht
    exact ⟨d', rfl, h'⟩
  have lp : ∀ y m d q, T (y, toQ m) = (d : ℤ) → q ∈ viaLP N h y m d → q ∈ N.conclusions h T := by
    intro y m d q hd hq
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨y, List.mem_finRange y, ?_⟩)
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨m, mem_listAll _ m, ?_⟩)
    rw [hd]
    exact hq
  have rr : ∀ y b d q, T (y, b) = (d : ℤ) → q ∈ viaR N T y b d → q ∈ N.conclusions h T := by
    intro y b d q hd hq
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨y, List.mem_finRange y, ?_⟩)
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, mem_listAll _ b, ?_⟩)
    rw [hd]
    exact hq
  induction hb with
  | init x =>
    exact hT ((x, fun _ => .none), 0) (List.mem_append_left _
      (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩))
  | @horizon x l d _ ih =>
    obtain ⟨d', hd, hle⟩ := coe ih
    refine le_trans ?_ (hT ((N.zero, toQ l), d' - h) (lp x l d' _ hd List.mem_cons_self))
    exact_mod_cast sub_le_sub_right hle h
  | @lp x y l m c w d hc _ hk hlm ih =>
    obtain ⟨d', hd, hle⟩ := coe ih
    obtain rfl : c = fun p => (l p).or (m p) := funext hk
    refine le_trans ?_ (hT ((x, toQ fun p => (l p).or (m p)), d' - w) (lp y m d' _ hd ?_))
    · exact_mod_cast sub_le_sub_right hle w
    · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, List.mem_finRange x,
        List.mem_flatMap.mpr ⟨l, mem_listAll _ l, ?_⟩⟩)
      rw [hc]
      have : ∀ p, l p = none ∨ m p = none ∨ l p = m p := fun p => by
        cases hl : l p with
        | none => exact .inl rfl
        | some b => cases hm : m p with
          | none => exact .inr (.inl rfl)
          | some b' => rw [hlm p b b' hl hm]; exact .inr (.inr rfl)
      simp only [ite_eq_left this, List.mem_singleton]
  | @r0 p a d h0 _ ih =>
    by_cases ha : a p = .none
    · rwa [← ha, Function.update_eq_self]
    obtain ⟨d', hd, hle⟩ := coe ih
    refine le_trans (WithBot.coe_le_coe.mpr hle) (hT ((N.obs p, Function.update a p .none), d')
      (rr _ a d' _ hd (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, ?_⟩)))
    rw [ite_eq_right ha, ite_eq_left ⟨rfl, h0.trans_le hle⟩]
    exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
  | @r3 p y a b d e h0 ha hb _ _ ih₁ ih₂ =>
    obtain ⟨d', hd, hle⟩ := coe ih₁
    obtain ⟨e', he, hle'⟩ := coe ih₂
    refine le_trans (WithBot.coe_le_coe.mpr (min_le_min hle hle'))
      (hT ((y, fun q => (a q).star (Function.update b p .none q)), min d' e')
      (rr _ b e' _ he (List.mem_flatMap.mpr ⟨p, List.mem_finRange p, ?_⟩)))
    rw [ite_eq_right hb]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, mem_listAll _ a, ?_⟩)
    rw [ite_eq_left ha, hd]
    simp only [ite_eq_left (h0.trans_le hle), List.mem_singleton]

private theorem saturate_iff {v : Vector (WithBot ℤ) (n * 4 ^ k)}
    (hv : N.Sound h (fetch (cellEquiv n k) v)) :
    N.saturate h v = true ↔ ¬ N.HasContradiction h := by
  have hs : N.Sound h (fetch (cellEquiv n k) (N.round h v)) := fun i d hd =>
    raise_induction (R := fun (i : Fin n × (Fin k → QLit)) d => N.Bound h i.1 i.2 d) hv
      hv.conclusions hd
  rw [saturate]
  dsimp only
  split_ifs with hf he
  · refine iff_of_false (by simp) (not_not.mpr ?_)
    rcases hf with ⟨l, -, hl⟩ | ⟨i, -, hi⟩
    · obtain ⟨d, hd, h0⟩ := WithBot.lt_iff_exists_coe.mp hl
      exact ⟨l, d, by exact_mod_cast h0, hs _ _ hd⟩
    · obtain ⟨d, hd, h0⟩ := WithBot.lt_iff_exists_coe.mp hi
      by_contra hc
      exact absurd ((hs _ _ hd).le_horizon hc) (not_le.mpr (by exact_mod_cast h0))
  · refine iff_of_true rfl ?_
    rintro ⟨l, d, h0, hb⟩
    rw [he] at hf
    refine hf (.inl ⟨l, mem_listAll _ l, lt_of_lt_of_le (by exact_mod_cast h0) (hb.le_table ?_)⟩)
    intro q hq
    have := le_raise_of_mem (e := cellEquiv n k) hq v
    rwa [show raise (cellEquiv n k) v _ = v from he] at this
  · exact saturate_iff hs
termination_by wellFounded_lt.wrap (potential h v)
decreasing_by exact potential_round_lt hf he

/-- The program answers `true` exactly when the rules give no contradiction. -/
theorem check_iff_not_hasContradiction : N.check h = true ↔ ¬ N.HasContradiction h :=
  saturate_iff fun i d hd => by simp at hd

/-- **The program is correct for a horizon**: it answers `true` exactly when there is a viable
dynamic strategy that ends by then. -/
theorem check_iff (hN : Function.Injective N.obs) :
    N.check h = true ↔ N.IsDynamicallyConsistent h :=
  check_iff_not_hasContradiction.trans (isDynamicallyConsistent_iff hN).symm

private theorem neg_maxDelay_le {x y : Fin n} {l : Fin k → Option Bool} {w : ℤ}
    (hw : N.con x y l = w) : -(N.maxDelay : ℤ) ≤ w := by
  have : (-w).toNat ≤ N.maxDelay := by
    refine le_trans ?_ (Finset.le_sup (f := fun x => Finset.univ.sup fun y =>
      Finset.univ.sup fun l => _) (Finset.mem_univ x))
    refine le_trans ?_ (Finset.le_sup (f := fun y => Finset.univ.sup fun l => _)
      (Finset.mem_univ y))
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ l))
    rw [hw]
  omega

private theorem maxDelay_le_con (x y : Fin n) (l : Fin k → Option Bool) :
    ((-N.maxDelay : ℤ) : WithTop ℤ) ≤ N.con x y l := by
  cases hw : N.con x y l with
  | top => exact le_top
  | coe w => exact WithTop.coe_le_coe.mpr (neg_maxDelay_le hw)

/-- **The program is correct**: it answers `true` exactly when there is a viable dynamic strategy
with whole numbers as times. -/
theorem isConsistent_iff (hN : Function.Injective N.obs) :
    N.isConsistent = true ↔ ∃ h, N.IsDynamicallyConsistent h := by
  rw [isConsistent, check_iff_not_hasContradiction]
  refine (exists_isDynamicallyConsistent_iff hN (Int.natCast_nonneg N.maxDelay) maxDelay_le_con
    ?_).symm
  rw [Nat.card_fin, nsmul_eq_mul]

/-! ### Other time domains -/

section Scale

variable {V P G : Type*} [AddCommGroup G]

/-- The network with the bounds of `N` as multiples of `g`. Every finite network with rational
bounds has this form (`exists_eq_scale`). -/
@[expose] def scale (N : CSTN V P ℤ) (g : G) : CSTN V P G where
  zero := N.zero
  obs := N.obs
  con x y l := (N.con x y l).map (· • g)

variable [LinearOrder G] [IsOrderedAddMonoid G] {N : CSTN V P ℤ} {h : ℤ} {g : G}

/-- A strategy for `N` gives one for the scaled network, with its times as multiples of `g`. -/
theorem IsDynamicallyConsistent.scale (hg : 0 < g) (hc : N.IsDynamicallyConsistent h) :
    (N.scale g).IsDynamicallyConsistent (h • g) := by
  obtain ⟨σ, hv, hσ⟩ := hc
  have hm : StrictMono fun z : ℤ => z • g := zsmul_left_strictMono hg
  have le : ∀ {a b : ℤ}, a • g ≤ b • g ↔ a ≤ b := hm.le_iff_le
  have hist : ∀ t d s, (N.scale g).history ⟨fun s x => σ.time s x • g, σ.order⟩ (t • g) d s =
      N.history σ t d s := by
    intro t d s
    ext q
    simp only [history, Before, CSTN.scale, Set.mem_ofPred_eq, le]
  refine ⟨⟨fun s x => σ.time s x • g, σ.order⟩, ⟨fun s => ?_, fun s x => ?_,
    fun s x => le.mpr (hv.le s x), fun s x y l hl => ?_⟩, ⟨hσ.injective,
    fun s p q h => hσ.coherent s p q (hm.lt_iff_lt.mp h), fun s₁ s₂ x h => ?_⟩⟩
  · simp [CSTN.scale, hv.zero]
  · exact zsmul_nonneg hg.le (hv.nonneg s x)
  · have := hv.meets s x y l hl
    cases hw : N.con x y l with
    | top => simp [CSTN.scale, hw]
    | coe w =>
      rw [hw] at this
      have := le.mpr (show σ.time s y ≤ σ.time s x + w by exact_mod_cast this)
      rw [add_smul] at this
      simp only [CSTN.scale, hw, WithTop.map_coe]
      exact_mod_cast this
  · have := hσ.dynamic s₁ s₂ x ((hist _ _ _).symm.trans (h.trans (hist _ _ _)))
    exact ⟨congrArg (· • g) this.1, this.2⟩

private theorem Bound.scale [DecidableEq P] (hg : 0 < g) {x : V} {a : P → QLit} {d : ℤ}
    (hb : N.Bound h x a d) : (N.scale g).Bound (h • g) x a (d • g) := by
  have hm : StrictMono fun z : ℤ => z • g := zsmul_left_strictMono hg
  induction hb with
  | init x => rw [zero_smul]; exact .init x
  | horizon _ ih => rw [sub_smul]; exact .horizon ih
  | lp hc _ hk hlm ih => rw [sub_smul]; exact .lp (by simp [CSTN.scale, hc]) ih hk hlm
  | r0 h0 _ ih => exact .r0 (zsmul_pos hg h0) ih
  | @r3 p y a b d e h0 ha hb _ _ ih₁ ih₂ =>
    rw [show min d e • g = min (d • g) (e • g) from hm.monotone.map_min]
    exact .r3 (zsmul_pos hg h0) ha hb ih₁ ih₂

end Scale

/-- **The program is correct** for times in any linearly ordered commutative group, and bounds that
are multiples of one `g`: it answers `true` exactly when there is a viable dynamic strategy. -/
theorem isConsistent_iff_scale {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {g : G} (hN : Function.Injective N.obs) (hg : 0 < g) :
    N.isConsistent = true ↔ ∃ h, (N.scale g).IsDynamicallyConsistent h := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h, hc⟩ := (isConsistent_iff hN).mp h
    exact ⟨_, hc.scale hg⟩
  have h₁ := (isDynamicallyConsistent_iff_exists (M := (N.maxDelay : ℤ) • g)
    (H := ((n - 1 : ℕ) * N.maxDelay : ℤ) • g) (N := N.scale g) hN
    (zsmul_nonneg hg.le (Int.natCast_nonneg _)) (fun x y l => ?_)
    (by rw [Nat.card_fin, mul_smul, natCast_zsmul _ (n - 1)])).mpr h
  · refine check_iff_not_hasContradiction.mpr fun ⟨l, d, h0, hb⟩ => ?_
    exact IsDynamicallyConsistent.not_hasContradiction (N := N.scale g) hN h₁
      ⟨l, d • g, zsmul_pos hg h0, hb.scale hg⟩
  · cases hw : N.con x y l with
    | top => simp [scale, hw]
    | coe w =>
      simp only [scale, hw, WithTop.map_coe, WithTop.coe_le_coe, ← neg_smul]
      exact zsmul_le_zsmul_left hg.le (neg_maxDelay_le hw)

/-- Rational bounds of a finite network have a common denominator `D`. So `isConsistent_iff_scale`
is about all such networks, also with real times. -/
theorem exists_eq_scale {V P K : Type*} [Finite V] [Finite P] [Field K] [CharZero K]
    (N : CSTN V P K) (hN : ∀ x y l (w : K), N.con x y l = w → ∃ q : ℚ, w = q) :
    ∃ D : ℕ, 0 < D ∧ ∃ N' : CSTN V P ℤ, N = N'.scale (1 / D : K) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite P
  have h₁ : ∀ i : V × V × (P → Option Bool), ∃ q : ℚ, ∀ w : K, N.con i.1 i.2.1 i.2.2 = w →
      w = q := fun i => by
    cases hw : N.con i.1 i.2.1 i.2.2 with
    | top => exact ⟨0, by simp⟩
    | coe w =>
      obtain ⟨q, hq⟩ := hN _ _ _ w hw
      exact ⟨q, fun w' h => WithTop.coe_injective h ▸ hq⟩
  choose q hq using h₁
  have hD : 0 < ∏ i, (q i).den := Finset.prod_pos fun i _ => (q i).den_pos
  refine ⟨_, hD, ⟨N.zero, N.obs, fun x y l => (N.con x y l).map fun _ =>
    (q (x, y, l)).num * ((∏ i, (q i).den) / (q (x, y, l)).den : ℕ)⟩, ?_⟩
  obtain ⟨z, o, c⟩ := N
  simp only [scale, mk.injEq, true_and]
  funext x y l
  cases hw : c x y l with
  | top => rfl
  | coe w =>
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ (x, y, l))
    have hd : ((q (x, y, l)).den : K) ≠ 0 := by exact_mod_cast (q (x, y, l)).den_nz
    have hm0 : (m : K) ≠ 0 := by
      rintro h
      rw [hm, Nat.cast_eq_zero.mp h] at hD
      simp at hD
    simp only [WithTop.map_coe, WithTop.coe_inj]
    rw [hq (x, y, l) w hw, hm, Nat.mul_div_cancel_left _ (q (x, y, l)).den_pos]
    conv_lhs => rw [← Rat.num_div_den (q (x, y, l))]
    push_cast
    rw [zsmul_eq_mul]
    push_cast
    field_simp

/-! ### Examples -/

/-- `saturate` for at most a given number of rounds. The kernel can evaluate it. -/
private def saturateFor (N : CSTN (Fin n) (Fin k) ℤ) (h : ℤ) :
    ℕ → Vector (WithBot ℤ) (n * 4 ^ k) → Option Bool
  | 0, _ => none
  | r + 1, v =>
    let v' := N.round h v
    if N.Fails h (fetch (cellEquiv n k) v') then some false
    else if v' = v then some true else saturateFor N h r v'

private theorem check_eq {b : Bool} (r : ℕ)
    (hb : N.saturateFor h r (store (cellEquiv n k) fun _ => ⊥) = some b) : N.check h = b := by
  rw [check]
  generalize store (cellEquiv n k) (fun _ => (⊥ : WithBot ℤ)) = v at hb ⊢
  induction r generalizing v with
  | zero => simp [saturateFor] at hb
  | succ r ih =>
    rw [saturate]
    simp only [saturateFor] at hb
    dsimp only
    split_ifs at hb ⊢
    exacts [Option.some_injective _ hb, Option.some_injective _ hb, ih _ hb]

/-- `0` observes. `1` comes at `a` or later if the result is `true`, and at `b` or earlier
otherwise. -/
private def react (a b : ℤ) : CSTN (Fin 2) (Fin 1) ℤ where
  zero := 0
  obs _ := 0
  con x y l := if x = 1 ∧ y = 0 ∧ l 0 = some true then (-a : ℤ)
    else if x = 0 ∧ y = 1 ∧ l 0 = some false then (b : ℤ) else ⊤

/-- Observe at `0`, then decide. -/
private example : (react 2 1).IsDynamicallyConsistent 2 :=
  (check_iff (Function.injective_of_subsingleton _)).mp (check_eq 9 (by decide +kernel))

/-- The horizon can be too short. -/
private example : ¬ (react 2 1).IsDynamicallyConsistent 1 := fun h =>
  absurd ((check_iff (Function.injective_of_subsingleton _)).mpr h)
    (by rw [check_eq 9 (b := false) (by decide +kernel)]; simp)

/-- With a longer one there is a strategy, and the program finds the horizon itself. -/
private example : (react 2 1).isConsistent = true :=
  (isConsistent_iff (Function.injective_of_subsingleton _)).mpr
    ⟨2, (check_iff (Function.injective_of_subsingleton _)).mp (check_eq 9 (by decide +kernel))⟩

/-- A constraint from a time-point to itself that cannot be met. -/
private example : ¬ (⟨0, Fin.elim0, fun _ _ _ => (-1 : ℤ)⟩ :
    CSTN (Fin 1) (Fin 0) ℤ).IsDynamicallyConsistent 5 := fun h =>
  absurd ((check_iff (Function.injective_of_subsingleton _)).mpr h)
    (by rw [check_eq 9 (b := false) (by decide +kernel)]; simp)

/-- `1` observes. `2` comes at least `1` before it if the result is `true`, and at least `1` after
it otherwise. -/
private def guess : CSTN (Fin 3) (Fin 1) ℤ where
  zero := 0
  obs _ := 1
  con x y l := if x = 1 ∧ y = 2 ∧ l 0 = some true then (-1 : ℤ)
    else if x = 2 ∧ y = 1 ∧ l 0 = some false then (-1 : ℤ) else ⊤

/-- Each result alone can be met, but `2` would have to know it in advance. No horizon helps, also
when times are rational and the bounds are half as large. -/
private example : ¬ ∃ h, (guess.scale (1 / 2 : ℚ)).IsDynamicallyConsistent h := fun h => by
  have := (isConsistent_iff_scale (Function.injective_of_subsingleton _) (by norm_num)).mpr h
  rw [isConsistent, check_eq 20 (b := false) (by decide +kernel)] at this
  simp at this

end Cslib.Algorithms.TemporalNetworks.CSTN
