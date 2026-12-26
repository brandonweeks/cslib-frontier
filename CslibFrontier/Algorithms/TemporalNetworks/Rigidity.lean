/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.LessGreedyDecoupling
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# How rigid a simple temporal network is

In a consistent simple temporal network with distances `d`, the time between `i` and `j` can take
any value from `- d j i` to `d i j`. The length `d i j + d j i` of this interval is the
*flexibility* of the pair, and `1 / (1 + d i j + d j i)` is its *rigidity*. The rigidity of the
network is the root mean square over all pairs. [Hunsberger2002] uses it to compare the results of
the decoupling algorithm, and to choose the edge for the next pass.

* **Both numbers lie in `[0, 1]`.** A pair has rigidity `1` exactly when the time between its
  time-points is fixed, and `0` exactly when it is not bounded on both sides. The network has
  rigidity `1` exactly when this time is fixed for all pairs, and `0` exactly when it is not bounded
  on both sides for any pair. The first needs at least two time-points.
* **Tighter networks are at least as rigid** (`rmsRigidity_le_of_le`). So no pass of the decoupling
  algorithm lowers the rigidity (`SplitStep.rmsRigidity_le`).
* **The rule for choosing an edge** takes, from a set of candidates, one whose pass changes the
  rigidity least. It always finds one (`exists_isLeastRigidStep`). Its pass is an ordinary pass, so
  the results in `LessGreedyDecoupling.lean` hold for runs with this rule.

## Relation to the source

* The source sums over the pairs `i < j` of numbered time-points. `rmsRigidity_eq` gives this form.
  With `N + 1` time-points, the reference time-point included, there are `N (N + 1) / 2` pairs.
* The source states the values `1` and `0` in one direction: rigidity is `1` in rigid networks, and
  `0` in networks without constraints. Monotonicity is not in the source.
* The source draws the candidates at random: a set of 2, 4 or 8 edges, or one edge, for which the
  rule has nothing to choose. Here the set is any nonempty finite set of edges between different
  agents, and no probabilities appear. The source's candidates are also tight and have a shortfall,
  which is not needed. It also draws at random how a reduction is divided between two entries. Here
  `a` and `b` are the new entries for each candidate, and may be any that the pass allows.

## Main definitions

* `Cslib.Algorithms.TemporalNetworks.flexibility`, `Cslib.Algorithms.TemporalNetworks.rigidity`,
  `Cslib.Algorithms.TemporalNetworks.rmsRigidity`: the measures.
* `Cslib.Algorithms.TemporalNetworks.IsLeastRigidStep`: a pass chosen by the rule.

## References

* [Hunsberger, *Algorithms for a temporal decoupling problem in multi-agent
  planning*][Hunsberger2002]: Definition 6 and Figure 4.
* [Hunsberger, *Group decision making and temporal reasoning*][Hunsberger2002Thesis]: Definitions
  4.37 and 4.38.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

variable {V ι : Type*} {D E : V → V → WithTop ℝ} {i j : V}

/-! ### Pairs of time-points -/

/-- The flexibility of two time-points: the length of the interval of possible times between
them. -/
@[expose] def flexibility (D : V → V → WithTop ℝ) (i j : V) : WithTop ℝ := D i j + D j i

/-- The rigidity of two time-points, `1 / (1 + flexibility)`, which is `0` for infinite
flexibility. -/
@[expose] noncomputable def rigidity (D : V → V → WithTop ℝ) (i j : V) : ℝ :=
  WithTop.recTopCoe 0 (fun f : ℝ => 1 / (1 + f)) (flexibility D i j)

theorem flexibility_comm (D : V → V → WithTop ℝ) (i j : V) :
    flexibility D i j = flexibility D j i :=
  add_comm _ _

theorem rigidity_comm (D : V → V → WithTop ℝ) (i j : V) : rigidity D i j = rigidity D j i := by
  rw [rigidity, flexibility_comm, rigidity]

theorem rigidity_of_eq_top (h : flexibility D i j = ⊤) : rigidity D i j = 0 := by
  rw [rigidity, h, WithTop.recTopCoe_top]

theorem rigidity_of_eq_coe {f : ℝ} (h : flexibility D i j = f) : rigidity D i j = 1 / (1 + f) := by
  rw [rigidity, h, WithTop.recTopCoe_coe]

/-- Entries that satisfy the triangle inequality have nonnegative flexibility. -/
theorem flexibility_nonneg (tri : ∀ i j k, D i j ≤ D i k + D k j) (i j : V) :
    0 ≤ flexibility D i j :=
  (zero_le_diag tri i).trans (tri i i j)

theorem rigidity_nonneg (h : 0 ≤ flexibility D i j) : 0 ≤ rigidity D i j := by
  cases hf : flexibility D i j with
  | top => exact (rigidity_of_eq_top hf).ge
  | coe f =>
    rw [hf] at h
    have : 0 ≤ f := by exact_mod_cast h
    rw [rigidity_of_eq_coe hf]
    positivity

theorem rigidity_le_one (h : 0 ≤ flexibility D i j) : rigidity D i j ≤ 1 := by
  cases hf : flexibility D i j with
  | top => exact (rigidity_of_eq_top hf).trans_le zero_le_one
  | coe f =>
    rw [hf] at h
    have : 0 ≤ f := by exact_mod_cast h
    rw [rigidity_of_eq_coe hf, div_le_one (by positivity)]
    linarith

/-- Two time-points have rigidity `1` exactly when they are rigidly connected: the time between them
is fixed. -/
theorem rigidity_eq_one_iff (h : 0 ≤ flexibility D i j) :
    rigidity D i j = 1 ↔ flexibility D i j = 0 := by
  cases hf : flexibility D i j with
  | top => simp [rigidity_of_eq_top hf]
  | coe f =>
    rw [hf] at h
    have h₀ : 0 ≤ f := by exact_mod_cast h
    rw [rigidity_of_eq_coe hf, div_eq_one_iff_eq (by positivity)]
    norm_cast
    constructor <;> intro <;> linarith

/-- Two time-points have rigidity `0` exactly when the time between them is not bounded on both
sides. -/
theorem rigidity_eq_zero_iff (h : 0 ≤ flexibility D i j) :
    rigidity D i j = 0 ↔ flexibility D i j = ⊤ := by
  cases hf : flexibility D i j with
  | top => simp [rigidity_of_eq_top hf]
  | coe f =>
    rw [hf] at h
    have h₀ : 0 ≤ f := by exact_mod_cast h
    rw [rigidity_of_eq_coe hf]
    simp only [WithTop.coe_ne_top, iff_false]
    positivity

/-- Lower entries give a higher rigidity. -/
theorem rigidity_le_of_le (h : 0 ≤ flexibility E i j) (hij : E i j ≤ D i j) (hji : E j i ≤ D j i) :
    rigidity D i j ≤ rigidity E i j := by
  have hle : flexibility E i j ≤ flexibility D i j := add_le_add hij hji
  cases hf : flexibility D i j with
  | top => exact (rigidity_of_eq_top hf).trans_le (rigidity_nonneg h)
  | coe f =>
    obtain ⟨e, he, hef⟩ := WithTop.le_coe_iff.mp (hf ▸ hle)
    rw [he] at h
    have h₀ : 0 ≤ e := by exact_mod_cast h
    rw [rigidity_of_eq_coe hf, rigidity_of_eq_coe he]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-! ### The whole network -/

section Rms

variable [Fintype V]

/-- The rigidity of a network with the distances `D`: the root mean square of the rigidity of its
pairs. It is `0` if there is only one time-point. -/
@[expose] noncomputable def rmsRigidity (D : V → V → WithTop ℝ) : ℝ :=
  √((∑ p ∈ (Finset.univ : Finset V).offDiag, rigidity D p.1 p.2 ^ 2) /
    (Finset.univ : Finset V).offDiag.card)

/-- The rigidity as the source writes it, for `n` time-points in some order. -/
theorem rmsRigidity_eq {V : Type*} [Fintype V] [LinearOrder V] (D : V → V → WithTop ℝ) :
    rmsRigidity D = √(2 / (Fintype.card V * (Fintype.card V - 1)) *
      ∑ p : V × V with p.1 < p.2, rigidity D p.1 p.2 ^ 2) := by
  have h : ∑ p ∈ (Finset.univ : Finset V).offDiag, rigidity D p.1 p.2 ^ 2 =
      2 * ∑ p : V × V with p.1 < p.2, rigidity D p.1 p.2 ^ 2 := by
    have hs : (Finset.univ : Finset V).offDiag =
        (Finset.univ.filter fun p : V × V => p.1 < p.2) ∪
          Finset.univ.filter fun p : V × V => p.2 < p.1 := by
      ext p
      simp [lt_or_lt_iff_ne]
    rw [hs, Finset.sum_union (Finset.disjoint_filter.mpr fun p _ h => h.not_gt), two_mul]
    congr 1
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp [rigidity_comm]
  have hc : ((Finset.univ : Finset V).offDiag.card : ℝ) =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  rw [rmsRigidity, h, hc]
  congr 1
  ring

theorem rmsRigidity_nonneg (D : V → V → WithTop ℝ) : 0 ≤ rmsRigidity D := Real.sqrt_nonneg _

omit [Fintype V] in
private theorem sq_le_one (h : ∀ i j, 0 ≤ flexibility D i j) (p : V × V) :
    rigidity D p.1 p.2 ^ 2 ≤ 1 :=
  pow_le_one₀ (rigidity_nonneg (h _ _)) (rigidity_le_one (h _ _))

theorem rmsRigidity_le_one (h : ∀ i j, 0 ≤ flexibility D i j) : rmsRigidity D ≤ 1 := by
  refine Real.sqrt_le_one.mpr (div_le_one_of_le₀ ?_ (Nat.cast_nonneg _))
  simpa using Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset V).offDiag) => sq_le_one h p

/-- A network has rigidity `1` exactly when all its time-points are rigidly connected. -/
theorem rmsRigidity_eq_one_iff [Nontrivial V] (h : ∀ i j, 0 ≤ flexibility D i j) :
    rmsRigidity D = 1 ↔ ∀ i j, i ≠ j → flexibility D i j = 0 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  have hc : (0 : ℝ) < (Finset.univ : Finset V).offDiag.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(x, y), by simpa using hxy⟩)
  have hs : (((Finset.univ : Finset V).offDiag.card : ℕ) : ℝ) =
      ∑ p ∈ (Finset.univ : Finset V).offDiag, 1 := by simp
  rw [rmsRigidity, Real.sqrt_eq_one, div_eq_one_iff_eq hc.ne', hs,
    Finset.sum_eq_sum_iff_of_le fun p _ => sq_le_one h p]
  simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Prod.forall]
  refine forall₃_congr fun i j _ => ?_
  rw [pow_eq_one_iff_of_nonneg (rigidity_nonneg (h i j)) two_ne_zero, rigidity_eq_one_iff (h i j)]

/-- A network has rigidity `0` exactly when the time between any two time-points is not bounded on
both sides. -/
theorem rmsRigidity_eq_zero_iff (h : ∀ i j, 0 ≤ flexibility D i j) :
    rmsRigidity D = 0 ↔ ∀ i j, i ≠ j → flexibility D i j = ⊤ := by
  have hn : 0 ≤ ∑ p ∈ (Finset.univ : Finset V).offDiag, rigidity D p.1 p.2 ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : ∑ p ∈ (Finset.univ : Finset V).offDiag, rigidity D p.1 p.2 ^ 2 = 0 ↔
      ∀ i j, i ≠ j → flexibility D i j = ⊤ := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Prod.forall]
    refine forall₃_congr fun i j _ => ?_
    rw [pow_eq_zero_iff two_ne_zero, rigidity_eq_zero_iff (h i j)]
  rw [rmsRigidity, Real.sqrt_eq_zero (div_nonneg hn (Nat.cast_nonneg _)), div_eq_zero_iff, ← hz,
    or_iff_left_iff_imp]
  intro hc
  rw [Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hc), Finset.sum_empty]

/-- **Tightening does not lower the rigidity.** -/
theorem rmsRigidity_le_of_le (hE : ∀ i j, 0 ≤ flexibility E i j) (h : ∀ i j, E i j ≤ D i j) :
    rmsRigidity D ≤ rmsRigidity E :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ =>
    pow_le_pow_left₀ (rigidity_nonneg ((hE _ _).trans (add_le_add (h _ _) (h _ _))))
      (rigidity_le_of_le (hE _ _) (h _ _) (h _ _)) 2) (Nat.cast_nonneg _))

/-- A network without constraints between different time-points has rigidity `0`. -/
theorem rmsRigidity_of_eq_top (h : ∀ i j, i ≠ j → D i j = ⊤) : rmsRigidity D = 0 := by
  rw [rmsRigidity, Finset.sum_eq_zero, zero_div, Real.sqrt_zero]
  rintro ⟨i, j⟩ hp
  rw [rigidity_of_eq_top (by rw [flexibility, h i j (by simpa using hp), top_add]), sq, zero_mul]

/-! ### Choosing the edge for a pass -/

variable [DecidableEq V] {z : V} {owner : V → ι} {ks : List V} {E₀ E' : V → V → WithTop ℝ}

/-- **A pass does not lower the rigidity.** -/
theorem SplitStep.rmsRigidity_le (hks : ∀ v, v ∈ ks) (h : SplitStep z owner ks D E E') :
    rmsRigidity E ≤ rmsRigidity E' := by
  obtain ⟨i, j, a, b, hs⟩ := h
  exact rmsRigidity_le_of_le
    (flexibility_nonneg fun x y k => le_add_of_close_eq_inr hs.close_eq (hks k) x y)
    fun x y => (le_of_close_eq_inr hs.close_eq x y).trans ((lowerRef_le E i j a b).1 x y)

/-- The rigidity does not go down during a run. -/
theorem rmsRigidity_le_of_reflTransGen (hks : ∀ v, v ∈ ks)
    (h : Relation.ReflTransGen (SplitStep z owner ks D) E₀ E) :
    rmsRigidity E₀ ≤ rmsRigidity E := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (hs.rmsRigidity_le hks)

/-- A pass for the edge `e` from the candidates `K`, such that no other candidate's pass leads to a
smaller change of the rigidity. For a candidate `e'`, the pass takes the new entries `a e'` and
`b e'`. -/
structure IsLeastRigidStep (z : V) (owner : V → ι) (ks : List V) (D : V → V → WithTop ℝ)
    (K : Finset (V × V)) (a b : V × V → ℝ) (e : V × V) (E E' : V → V → WithTop ℝ) : Prop where
  /-- The edge is a candidate. -/
  mem : e ∈ K
  /-- `E'` is the result of the pass for this edge. -/
  isSplitStep : IsSplitStep z owner ks D e.1 e.2 (a e) (b e) E E'
  /-- The passes for the other candidates change the rigidity at least as much. -/
  le : ∀ e' ∈ K, ∀ F, IsSplitStep z owner ks D e'.1 e'.2 (a e') (b e') E F →
    |rmsRigidity E' - rmsRigidity E| ≤ |rmsRigidity F - rmsRigidity E|

/-- **The rule finds an edge**, at any time in a run and for every nonempty set of candidates. If
the new entries follow the greedy or the less greedy strategy for every candidate, so does the
pass that is found. -/
theorem exists_isLeastRigidStep (hks : ∀ v, v ∈ ks) (h₀ : close D ks = .inr E₀)
    (h : Relation.ReflTransGen (SplitStep z owner ks D) E₀ E) {K : Finset (V × V)}
    (hK : K.Nonempty) {a b : V × V → ℝ} (hl : ∀ e ∈ K, ¬ IsLocalPair z owner e.1 e.2)
    (ha : ∀ e ∈ K, (a e : WithTop ℝ) ≤ E e.1 z) (hb : ∀ e ∈ K, (b e : WithTop ℝ) ≤ E z e.2)
    (hab : ∀ e ∈ K, D e.1 e.2 ≤ ((a e + b e : ℝ) : WithTop ℝ)) :
    ∃ e E', IsLeastRigidStep z owner ks D K a b e E E' := by
  have ex : ∀ e : K, ∃ F, IsSplitStep z owner ks D e.val.1 e.val.2 (a e) (b e) E F := fun e =>
    exists_isSplitStep hks h₀ h (hl e e.property) (ha e e.property) (hb e e.property)
      (hab e e.property)
  choose F hF using ex
  have := hK.to_subtype
  obtain ⟨e, he⟩ := Finite.exists_min fun e => |rmsRigidity (F e) - rmsRigidity E|
  refine ⟨e, F e, e.property, hF e, fun e' he' F' hF' => ?_⟩
  obtain rfl : F ⟨e', he'⟩ = F' := Sum.inr.inj ((hF ⟨e', he'⟩).close_eq.symm.trans hF'.close_eq)
  exact he ⟨e', he'⟩

end Rms

/-! ### Examples -/

/-- Three time-points, where the time from `0` to `1` is fixed at `5`, and the time from `0` to `2`
is between `0` and `1`. -/
private noncomputable def threePoints : Fin 3 → Fin 3 → WithTop ℝ :=
  ![![0, (5 : ℝ), (1 : ℝ)], ![(-5 : ℝ), 0, (-4 : ℝ)], ![0, (5 : ℝ), 0]]

/-- The pairs of the example have the rigidities `1`, `1 / 2` and `1 / 2`. -/
private example : rigidity threePoints 0 1 = 1 ∧ rigidity threePoints 0 2 = 1 / 2 ∧
    rigidity threePoints 1 2 = 1 / 2 := by
  have h₁ : flexibility threePoints 0 1 = ((0 : ℝ) : WithTop ℝ) := by
    change ((5 : ℝ) : WithTop ℝ) + ((-5 : ℝ) : WithTop ℝ) = _
    rw [← WithTop.coe_add]
    norm_num
  have h₂ : flexibility threePoints 0 2 = ((1 : ℝ) : WithTop ℝ) := add_zero _
  have h₃ : flexibility threePoints 1 2 = ((1 : ℝ) : WithTop ℝ) := by
    change ((-4 : ℝ) : WithTop ℝ) + ((5 : ℝ) : WithTop ℝ) = _
    rw [← WithTop.coe_add]
    norm_num
  rw [rigidity_of_eq_coe h₁, rigidity_of_eq_coe h₂, rigidity_of_eq_coe h₃]
  norm_num

end Cslib.Algorithms.TemporalNetworks
