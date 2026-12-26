/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Concatenation
public import CslibFrontier.Foundations.Data.Code.LinearStateMachine
public import CslibFrontier.Probability.Coding.Bhattacharyya

/-!
# Error probability of maximum-likelihood decoding of a convolutional code

A linear state machine generates a path from a stream of tags, and the labels of the path are sent
over a memoryless channel. The decoder returns a likeliest path. This file bounds the probability
that the decoded path is off the sent one at a given time. The bound does not grow with the length
of the transmission.

If the decoded path is off at time `i`, its difference from the sent path contains a fundamental
cycle around `i`: a path that leaves the zero state and returns to it for the first time at its end.
A likeliest path is at least as likely with this detour as without it, so the detour alone already
makes the sent path no less likely. The Bhattacharyya bound limits the probability of that for each
detour, and a cycle of length `h` has at most `h` places around `i`.

The source sends a cycle at the zero state over the `q`-ary symmetric channel and first reduces to
the zero word by symmetry of the channel. Here the channel is any memoryless channel with finitely
many outputs, `γ` bounds the Bhattacharyya coefficients of distinct inputs, and the sent path is
arbitrary: it may start in any state, and the decoder knows its first and last state. The labels lie
in any finite ring, and the machine need not be lossless.

## Main definitions

* `Cslib.Code.LinearStateMachine.IsFundamental`: the fundamental cycles.
* `Cslib.Code.LinearStateMachine.cycleSum`: the coefficients of the length–weight enumerator in the
  length, with a number substituted for the weight variable.

## Main results

* `Cslib.Code.LinearStateMachine.off_path_le`: the probability of being off the sent path at a given
  time is at most the derivative of the length–weight enumerator in the length, at `(1, γ)`.
* `Cslib.Code.LinearStateMachine.tsum_cycleSum_le`: an upper bound on that derivative from two
  functions on the states, with one inequality for each at every nonzero state. The source
  inverts a matrix instead.

`CslibFrontier.Probability.Coding.TrellisErrorBoundSevenFive` applies both to a four-state code.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §§14.7.1–14.7.2, pp. 486–494][Roth2006]
-/

public section

namespace Cslib.Code.LinearStateMachine

open Matrix Finset Cslib.Probability MeasureTheory
open scoped ENNReal

variable {F : Type*} [Ring F] {k n m : ℕ} (G : LinearStateMachine F k n m)

/-! ### Differences of paths -/

/-- The tags `c`, sent from time `a` on, with zero tags before and after. -/
@[expose] def burst {h : ℕ} (a : ℕ) (c : Fin h → Fin k → F) (t : ℕ) : Fin k → F :=
  if ht : a ≤ t ∧ t < a + h then c ⟨t - a, by omega⟩ else 0

private theorem state_zero_of_zero {v : ℕ → Fin k → F} {a b : ℕ} (hab : a ≤ b)
    (h0 : G.state 0 v a = 0) (hv : ∀ t, a ≤ t → t < b → v t = 0) : G.state 0 v b = 0 := by
  induction b, hab using Nat.le_induction with
  | base => exact h0
  | succ b hb ih =>
    rw [state, ih fun t h₁ h₂ => hv t h₁ (by omega), hv b hb (by omega)]
    simp

private theorem state_burst {h : ℕ} (a : ℕ) (c : Fin h → Fin k → F) (t : ℕ) :
    G.state 0 (burst a c) (a + t) = G.state 0 (burst 0 c) t := by
  rw [← G.state_shift,
    G.state_zero_of_zero (Nat.zero_le a) rfl fun t _ ht => by simp [burst]; omega]
  congr 1
  funext j
  simp [burst]

private theorem output_burst {h : ℕ} (a : ℕ) (c : Fin h → Fin k → F) (t : ℕ) :
    G.output 0 (burst a c) (a + t) = G.output 0 (burst 0 c) t := by
  rw [output, output, state_burst]
  congr 2
  simp [burst]

private theorem output_zero_of_zero {v : ℕ → Fin k → F} {t : ℕ} (hs : G.state 0 v t = 0)
    (hv : v t = 0) : G.output 0 v t = 0 := by
  rw [output, hs, hv]
  simp

/-! ### Fundamental cycles -/

/-- The tags `c` leave the zero state by a nonzero tag and return to it for the first time at the
end: a fundamental cycle of [Roth2006], §14.7.1. -/
@[expose] def IsFundamental {h : ℕ} (c : Fin h → Fin k → F) : Prop :=
  burst 0 c 0 ≠ 0 ∧ (∀ t, 0 < t → t < h → G.state 0 (burst 0 c) t ≠ 0) ∧
    G.state 0 (burst 0 c) h = 0

variable [DecidableEq F]

/-- The Hamming weight of the word generated along `c`. -/
@[expose] def cycleWeight {h : ℕ} (c : Fin h → Fin k → F) : ℕ :=
  ∑ t ∈ range h, hammingNorm (G.output 0 (burst 0 c) t)

open scoped Classical in
/-- The fundamental cycles of length `h`, each counted with weight `γ` to the power of its Hamming
weight: the coefficient of `x ^ h` in the length–weight enumerator `W(x, γ)` of [Roth2006],
§14.7.1. -/
@[expose] noncomputable def cycleSum [Fintype F] (γ : ℝ≥0∞) (h : ℕ) : ℝ≥0∞ :=
  ∑ c : Fin h → Fin k → F with G.IsFundamental c, γ ^ G.cycleWeight c

private theorem sum_burst {h : ℕ} {a N : ℕ} (c : Fin h → Fin k → F) (hN : a + h ≤ N)
    (hc : G.IsFundamental c) :
    ∑ t ∈ range N, hammingNorm (G.output 0 (burst a c) t) = G.cycleWeight c := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  have before (t : ℕ) (ht : t < a) : G.output 0 (burst a c) t = 0 := by
    have hz (t : ℕ) (ht : t < a) : burst a c t = 0 := by
      simp only [burst]
      exact dite_eq_right (by omega)
    exact G.output_zero_of_zero
      (G.state_zero_of_zero (Nat.zero_le t) rfl fun q _ hq => hz q (by omega)) (hz t ht)
  have after (t : ℕ) : G.output 0 (burst a c) (a + h + t) = 0 := by
    have hz (t : ℕ) (ht : a + h ≤ t) : burst a c t = 0 := by
      simp only [burst]
      exact dite_eq_right (by omega)
    exact G.output_zero_of_zero (G.state_zero_of_zero (Nat.le_add_right _ t)
      ((G.state_burst a c h).trans hc.2.2) fun q hq _ => hz q hq) (hz _ (by omega))
  rw [sum_range_add, sum_range_add, sum_eq_zero fun t ht => by
      rw [before t (mem_range.mp ht), hammingNorm_zero],
    sum_eq_zero (s := range r) fun t _ => by rw [after, hammingNorm_zero], zero_add, add_zero]
  simp only [output_burst, cycleWeight]

/-! ### The decoder -/

/-- The word generated in the first `N` steps. -/
local notation "word[" G ", " s ", " u ", " N "]" =>
  concat id (fun t : Fin N => LinearStateMachine.output G s u t)

variable {Y : Type*} [Finite Y] (W : F → PMF Y) (s : Fin m → F) (u : ℕ → Fin k → F) {N : ℕ}

/-- The received word makes the sent path with the detour `c` at time `a` at least as likely as
the sent path. -/
private def Prefers {h : ℕ} (a : ℕ) (c : Fin h → Fin k → F) : Set (Fin N × Fin n → Y) :=
  {y | PMF.pi (W ∘ word[G, s, u, N]) y ≤ PMF.pi (W ∘ word[G, s, u + burst a c, N]) y}

private theorem prefers_le {γ : ℝ≥0∞}
    (hγ : ∀ x x', x ≠ x' → ENNReal.ofReal (PMF.bhattacharyya (W x) (W x')) ≤ γ)
    {h a : ℕ} (c : Fin h → Fin k → F) (hN : a + h ≤ N) (hc : G.IsFundamental c) :
    (PMF.pi (W ∘ word[G, s, u, N])).toOuterMeasure (G.Prefers W s u a c) ≤
      γ ^ G.cycleWeight c := by
  have hb := memoryless_likelihood_le_bhattacharyya W (word[G, s, u, N])
    (word[G, s, u + burst a c, N])
  have hcard : (univ.filter fun p =>
      word[G, s, u, N] p ≠ word[G, s, u + burst a c, N] p).card = G.cycleWeight c := by
    refine (hammingDist_concat id _ _).trans ?_
    rw [← G.sum_burst c hN hc, sum_range]
    refine sum_congr rfl fun t _ => ?_
    have := G.output_add s 0 u (burst a c) t
    rw [add_zero] at this
    rw [id, id, this, hammingDist_eq_hammingNorm, neg_add_cancel_left]
  rw [← hcard, ← prod_const]
  refine (ENNReal.le_ofReal_iff_toReal_le ?_ ?_).mpr hb |>.trans ?_
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top ((OuterMeasure.mono _ (Set.subset_univ _)).trans
      ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).le)
  · exact prod_nonneg fun _ _ => PMF.bhattacharyya_nonneg _ _
  · rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => PMF.bhattacharyya_nonneg _ _]
    exact prod_le_prod fun p hp => hγ _ _ (mem_filter.mp hp).2

omit [DecidableEq F] in
/-- A path `e` from zero to zero that is not at rest at time `i` contains a fundamental cycle
around that time. -/
private theorem exists_cycle {e : ℕ → Fin k → F} {i : ℕ} (hi : i < N)
    (hend : G.state 0 e N = 0) (hne : (G.state 0 e i, e i) ≠ (0, 0)) :
    ∃ a h, ∃ c : Fin h → Fin k → F, a ≤ i ∧ i < a + h ∧ a + h ≤ N ∧ G.IsFundamental c ∧
      (∀ t, G.output 0 (burst a c) t = if a ≤ t ∧ t < a + h then G.output 0 e t else 0) ∧
      G.state 0 (burst a c) N = 0 := by
  classical
  let a := Nat.findGreatest (fun t => G.state 0 e t = 0) i
  have ha : G.state 0 e a = 0 := Nat.findGreatest_spec (P := fun t => G.state 0 e t = 0)
    (Nat.zero_le i) rfl
  have hai : a ≤ i := Nat.findGreatest_le i
  have hleft (t : ℕ) (h₁ : a < t) (h₂ : t ≤ i) : G.state 0 e t ≠ 0 :=
    Nat.findGreatest_is_greatest h₁ h₂
  have hex : ∃ b, i < b ∧ G.state 0 e b = 0 := ⟨N, hi, hend⟩
  obtain ⟨hib, hb⟩ := Nat.find_spec hex
  have hbN : Nat.find hex ≤ N := Nat.find_min' hex ⟨hi, hend⟩
  have hright (t : ℕ) (h₁ : i < t) (h₂ : t < Nat.find hex) : G.state 0 e t ≠ 0 :=
    fun h => Nat.find_min hex h₂ ⟨h₁, h⟩
  generalize Nat.find hex = b at hib hb hbN hright
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (hai.trans hib.le)
  let c : Fin h → Fin k → F := fun j => e (a + j)
  have hc {t : ℕ} (h₁ : a ≤ t) (h₂ : t < a + h) : burst a c t = e t := by
    simp only [burst, c, h₁, h₂, and_self, dite_true, Nat.add_sub_cancel' h₁]
  have hout {t : ℕ} (ht : ¬ (a ≤ t ∧ t < a + h)) : burst a c t = 0 := by
    simp only [burst]
    exact dite_eq_right ht
  have hs₀ : G.state 0 (burst a c) a = 0 :=
    G.state_zero_of_zero (Nat.zero_le a) rfl fun t _ ht => hout (by omega)
  have hs (t : ℕ) (ht : t ≤ h) : G.state 0 (burst a c) (a + t) = G.state 0 e (a + t) := by
    induction t with
    | zero => exact hs₀.trans ha.symm
    | succ t ih =>
      rw [← add_assoc, state, state, ih (by omega), hc (by omega) (by omega)]
  have hs' (t : ℕ) (ht : t ≤ h) : G.state 0 (burst 0 c) t = G.state 0 e (a + t) :=
    (G.state_burst a c t).symm.trans (hs t ht)
  have hafter (t : ℕ) (ht : a + h ≤ t) : G.state 0 (burst a c) t = 0 :=
    G.state_zero_of_zero ht ((hs h le_rfl).trans hb) fun q hq _ => hout (by omega)
  refine ⟨a, h, c, hai, hib, hbN, ⟨?_, fun t h₁ h₂ => ?_, (hs' h le_rfl).trans hb⟩, fun t => ?_,
    hafter N hbN⟩
  · have h0 : burst 0 c 0 = e a := by simp [burst, c, show 0 < h by omega]
    rw [h0]
    intro h0
    rcases hai.eq_or_lt with h | h
    · rw [← h] at hne
      exact hne (by rw [ha, h0])
    · exact hleft (a + 1) (Nat.lt_succ_self a) h (by rw [state, ha, h0]; simp)
  · rw [hs' t h₂.le]
    rcases le_or_gt (a + t) i with h | h
    · exact hleft _ (by omega) h
    · exact hright _ h (by omega)
  · split_ifs with ht
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le ht.1
      rw [output, output, hs q (by omega), hc ht.1 ht.2]
    · refine G.output_zero_of_zero ?_ (hout ht)
      rcases lt_or_ge t a with h' | h'
      · exact G.state_zero_of_zero (Nat.zero_le t) rfl fun q _ hq => hout (by omega)
      · exact hafter t (by omega)

omit [DecidableEq F] in
/-- If the received word `y` is possible and `v` is a likeliest path for it, the sent path is no
likelier than its variant with one detour of `v`. -/
private theorem prefers_of_max {v ψ : ℕ → Fin k → F} {S : ℕ → Prop} [DecidablePred S]
    (hψ : ∀ t, G.output 0 ψ t = if S t then G.output 0 (v - u) t else 0)
    {y : Fin N × Fin n → Y} (hy : PMF.pi (W ∘ word[G, s, u, N]) y ≠ 0)
    (hu : PMF.pi (W ∘ word[G, s, u, N]) y ≤ PMF.pi (W ∘ word[G, s, v, N]) y)
    (hv : PMF.pi (W ∘ word[G, s, v - ψ, N]) y ≤ PMF.pi (W ∘ word[G, s, v, N]) y) :
    PMF.pi (W ∘ word[G, s, u, N]) y ≤ PMF.pi (W ∘ word[G, s, u + ψ, N]) y := by
  have ho (t : ℕ) : G.output s v t = G.output s u t + G.output 0 (v - u) t := by
    rw [← sub_self s, G.output_sub, add_sub_cancel]
  have h₁ (t : ℕ) : G.output s (u + ψ) t = if S t then G.output s v t else G.output s u t := by
    have := G.output_add s 0 u ψ t
    rw [add_zero] at this
    rw [this, hψ, ho]
    split_ifs <;> simp
  have h₂ (t : ℕ) : G.output s (v - ψ) t = if S t then G.output s u t else G.output s v t := by
    have := G.output_sub s 0 v ψ t
    rw [sub_zero] at this
    rw [this, hψ, ho]
    split_ifs <;> simp
  let f (w : ℕ → Fin k → F) (p : Fin N × Fin n) : ℝ≥0∞ := W (word[G, s, w, N] p) (y p)
  have split (w : ℕ → Fin k → F) : PMF.pi (W ∘ word[G, s, w, N]) y =
      (∏ p with S (p : Fin N × Fin n).1, f w p) * ∏ p with ¬ S (p : Fin N × Fin n).1, f w p := by
    rw [prod_filter_mul_prod_filter_not, PMF.pi_apply]
    rfl
  have on₁ : ∏ p with S (p : Fin N × Fin n).1, f (u + ψ) p =
      ∏ p with S (p : Fin N × Fin n).1, f v p := prod_congr rfl fun p hp => by
    simp only [f, concat, id, h₁, (mem_filter.mp hp).2, ite_true]
  have off₁ : ∏ p with ¬ S (p : Fin N × Fin n).1, f (u + ψ) p =
      ∏ p with ¬ S (p : Fin N × Fin n).1, f u p := prod_congr rfl fun p hp => by
    simp only [f, concat, id, h₁, (mem_filter.mp hp).2, ite_false]
  have on₂ : ∏ p with S (p : Fin N × Fin n).1, f (v - ψ) p =
      ∏ p with S (p : Fin N × Fin n).1, f u p := prod_congr rfl fun p hp => by
    simp only [f, concat, id, h₂, (mem_filter.mp hp).2, ite_true]
  have off₂ : ∏ p with ¬ S (p : Fin N × Fin n).1, f (v - ψ) p =
      ∏ p with ¬ S (p : Fin N × Fin n).1, f v p := prod_congr rfl fun p hp => by
    simp only [f, concat, id, h₂, (mem_filter.mp hp).2, ite_false]
  have hpos : PMF.pi (W ∘ word[G, s, v, N]) y ≠ 0 := fun h => hy (nonpos_iff_eq_zero.mp (h ▸ hu))
  rw [split] at hpos
  have htop : ∏ p with ¬ S (p : Fin N × Fin n).1, f v p ≠ ∞ :=
    ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top _ _
  rw [split, split v, on₂, off₂] at hv
  rw [split, split (u + ψ), on₁, off₁]
  exact mul_le_mul_left ((ENNReal.mul_le_mul_iff_left (right_ne_zero_of_mul hpos) htop).mp hv) _

/-- **Off the sent path.** The tags `u` are sent from state `s` for `N` steps over a memoryless
channel on which distinct inputs have Bhattacharyya coefficient at most `γ`. A decoder `d` returns a
likeliest path among those with the same end. At any one time, the probability that its state or tag
is wrong is at most the sum over all fundamental cycles of their length times `γ` to the power of
their weight, [Roth2006], §14.7.2, (14.39)–(14.43). The tag alone is wrong at most as often. -/
theorem off_path_le [Fintype F] {γ : ℝ≥0∞}
    (hγ : ∀ x x', x ≠ x' → ENNReal.ofReal (PMF.bhattacharyya (W x) (W x')) ≤ γ)
    (d : (Fin N × Fin n → Y) → ℕ → Fin k → F)
    (hend : ∀ y, G.state s (d y) N = G.state s u N)
    (hd : ∀ y v, G.state s v N = G.state s u N →
      PMF.pi (W ∘ concat id fun t : Fin N => G.output s v t) y ≤
        PMF.pi (W ∘ concat id fun t : Fin N => G.output s (d y) t) y) {i : ℕ} (hi : i < N) :
    (PMF.pi (W ∘ concat id fun t : Fin N => G.output s u t)).toOuterMeasure
        {y | (G.state s (d y) i, d y i) ≠ (G.state s u i, u i)} ≤
      ∑' h, h * G.cycleSum γ h := by
  classical
  let E (h j : ℕ) (c : Fin h → Fin k → F) : Set (Fin N × Fin n → Y) :=
    if j ≤ i ∧ i - j + h ≤ N then G.Prefers W s u (i - j) c else ∅
  have sub : {y | (G.state s (d y) i, d y i) ≠ (G.state s u i, u i)} ∩
      (PMF.pi (W ∘ word[G, s, u, N])).support ⊆
      ⋃ h ∈ range (N + 1), ⋃ j ∈ range h, ⋃ c ∈ univ.filter (G.IsFundamental (h := h)),
        E h j c := by
    rintro y ⟨hy, hsupp⟩
    have hst (t : ℕ) : G.state s (d y) t = G.state s u t + G.state 0 (d y - u) t := by
      rw [← sub_self s, G.state_sub, add_sub_cancel]
    obtain ⟨a, h, c, hai, hib, hbN, hc, ho, hz⟩ := G.exists_cycle (e := d y - u) hi
      (by simpa [hend y] using hst N) (by
        intro h0
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h0
        exact hy (Prod.ext (by rw [hst, h₁, add_zero]) (sub_eq_zero.mp h₂)))
    have hv : G.state s (d y - burst a c) N = G.state s u N := by
      have := G.state_sub s 0 (d y) (burst a c) N
      rwa [sub_zero, hz, sub_zero, hend y] at this
    simp only [Set.mem_iUnion]
    refine ⟨h, mem_range.mpr (by omega), i - a, mem_range.mpr (by omega), c,
      mem_filter.mpr ⟨mem_univ _, hc⟩, ?_⟩
    simp only [E, Nat.sub_sub_self hai, show i - a ≤ i ∧ a + h ≤ N from ⟨Nat.sub_le _ _, hbN⟩,
      and_self, ite_true]
    exact G.prefers_of_max W s u ho hsupp (hd y u rfl) (hd y _ hv)
  refine ((PMF.pi _).toOuterMeasure_mono sub).trans ?_
  calc
    _ ≤ ∑ h ∈ range (N + 1), ∑ j ∈ range h, ∑ c ∈ univ.filter (G.IsFundamental (h := h)),
        (PMF.pi (W ∘ word[G, s, u, N])).toOuterMeasure (E h j c) :=
      (measure_biUnion_finset_le _ _).trans (sum_le_sum fun h _ =>
        (measure_biUnion_finset_le _ _).trans (sum_le_sum fun j _ =>
          measure_biUnion_finset_le _ _))
    _ ≤ ∑ h ∈ range (N + 1), ∑ j ∈ range h, G.cycleSum γ h := by
      refine sum_le_sum fun h _ => sum_le_sum fun j _ => ?_
      rw [cycleSum]
      refine sum_le_sum fun c hc => ?_
      simp only [E]
      split_ifs with hj
      · exact G.prefers_le W s u hγ c hj.2 (mem_filter.mp hc).2
      · simp
    _ = ∑ h ∈ range (N + 1), h * G.cycleSum γ h := by simp
    _ ≤ _ := sum_le_tsum _

/-- A decoder as in `off_path_le` exists. -/
private example [Finite F] : ∃ d : (Fin N × Fin n → Y) → ℕ → Fin k → F,
    (∀ y, G.state s (d y) N = G.state s u N) ∧
      ∀ y v, G.state s v N = G.state s u N →
        PMF.pi (W ∘ word[G, s, v, N]) y ≤ PMF.pi (W ∘ word[G, s, d y, N]) y := by
  have h (y : Fin N × Fin n → Y) : ∃ v, G.state s v N = G.state s u N ∧
      ∀ w, G.state s w N = G.state s u N →
        PMF.pi (W ∘ word[G, s, w, N]) y ≤ PMF.pi (W ∘ word[G, s, v, N]) y := by
    obtain ⟨_, ⟨v, hv, rfl⟩, hmax⟩ := Set.exists_max_image
      ((fun v => word[G, s, v, N]) '' {v | G.state s v N = G.state s u N})
      (fun w => PMF.pi (W ∘ w) y)
      (Set.toFinite _) ⟨_, u, rfl, rfl⟩
    exact ⟨v, hv, fun w hw => hmax _ ⟨w, hw, rfl⟩⟩
  choose d hd using h
  exact ⟨d, fun y => (hd y).1, fun y => (hd y).2⟩

/-! ### Summing over the fundamental cycles -/

omit [DecidableEq F] in
private theorem state_cons {h : ℕ} (a : Fin k → F) (c : Fin h → Fin k → F) (t : ℕ) :
    G.state s (burst 0 (Fin.cons a c : Fin (h + 1) → Fin k → F)) (t + 1) =
      G.state (s ᵥ* G.P + a ᵥ* G.B) (burst 0 c) t := by
  rw [add_comm t, ← G.state_shift]
  congr 1
  funext j
  simp only [burst, Nat.zero_le, true_and, zero_add, Nat.sub_zero, add_comm 1 j,
    Nat.add_lt_add_iff_right]
  split_ifs with hj
  · exact Fin.cons_succ (α := fun _ => Fin k → F) a c ⟨j, hj⟩
  · rfl

/-- The weight of the edge with tag `a` out of state `s`. -/
@[expose] noncomputable def edgeWeight (γ : ℝ≥0∞) (s : Fin m → F) (a : Fin k → F) : ℝ≥0∞ :=
  γ ^ hammingNorm (s ᵥ* G.Q + a ᵥ* G.D)

open scoped Classical in
/-- Paths of length `h` from `s` that reach zero for the first time at their end. -/
private noncomputable def homeSum [Fintype F] (γ : ℝ≥0∞) (s : Fin m → F) (h : ℕ) : ℝ≥0∞ :=
  ∑ c : Fin h → Fin k → F with (∀ t < h, G.state s (burst 0 c) t ≠ 0) ∧
    G.state s (burst 0 c) h = 0, γ ^ ∑ t ∈ range h, hammingNorm (G.output s (burst 0 c) t)

omit [DecidableEq F] in
private theorem burst_cons_zero {h : ℕ} (a : Fin k → F) (c : Fin h → Fin k → F) :
    burst 0 (Fin.cons a c : Fin (h + 1) → Fin k → F) 0 = a := by simp [burst]

private theorem weight_cons {h : ℕ} (γ : ℝ≥0∞) (a : Fin k → F) (c : Fin h → Fin k → F) :
    γ ^ ∑ t ∈ range (h + 1), hammingNorm
        (G.output s (burst 0 (Fin.cons a c : Fin (h + 1) → Fin k → F)) t) =
      G.edgeWeight γ s a * γ ^ ∑ t ∈ range h, hammingNorm
        (G.output (s ᵥ* G.P + a ᵥ* G.B) (burst 0 c) t) := by
  have ht (t : ℕ) : G.output s (burst 0 (Fin.cons a c : Fin (h + 1) → Fin k → F)) (t + 1) =
      G.output (s ᵥ* G.P + a ᵥ* G.B) (burst 0 c) t := by
    rw [output, state_cons, output]
    congr 2
    simp only [burst, Nat.zero_le, true_and, zero_add, Nat.sub_zero, Nat.add_lt_add_iff_right]
    split_ifs with ht
    · exact Fin.cons_succ (α := fun _ => Fin k → F) a c ⟨t, ht⟩
    · rfl
  rw [sum_range_succ', pow_add, mul_comm]
  simp only [ht]
  rw [output, burst_cons_zero, edgeWeight]
  rfl

open scoped Classical in
private theorem homeSum_succ [Fintype F] (γ : ℝ≥0∞) {s : Fin m → F} (hs : s ≠ 0) (h : ℕ) :
    G.homeSum γ s (h + 1) =
      ∑ a, G.edgeWeight γ s a * G.homeSum γ (s ᵥ* G.P + a ᵥ* G.B) h := by
  simp only [homeSum, sum_filter, mul_sum]
  rw [← (Fin.consEquiv fun _ : Fin (h + 1) => Fin k → F).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  have e : (∀ t < h + 1, G.state s (burst 0 (Fin.cons a c : Fin (h + 1) → Fin k → F)) t ≠ 0) ↔
      ∀ t < h, G.state (s ᵥ* G.P + a ᵥ* G.B) (burst 0 c) t ≠ 0 := by
    refine ⟨fun H t ht => by rw [← state_cons]; exact H _ (by omega), fun H t ht => ?_⟩
    cases t with
    | zero => exact hs
    | succ t => rw [state_cons]; exact H t (by omega)
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, e, state_cons, weight_cons]
  split_ifs <;> simp

private theorem homeSum_zero_right [Fintype F] (γ : ℝ≥0∞) {s : Fin m → F} (hs : s ≠ 0) :
    G.homeSum γ s 0 = 0 := by
  classical
  simp [homeSum, state, hs]

private theorem homeSum_zero_left [Fintype F] (γ : ℝ≥0∞) (h : ℕ) :
    G.homeSum γ 0 h = if h = 0 then 1 else 0 := by
  classical
  split_ifs with hh
  · subst hh
    simp [homeSum, state]
  · refine sum_eq_zero fun c hc => ?_
    exact absurd rfl ((mem_filter.mp hc).2.1 0 (Nat.pos_of_ne_zero hh))

open scoped Classical in
private theorem cycleSum_succ [Fintype F] (γ : ℝ≥0∞) (h : ℕ) :
    G.cycleSum γ (h + 1) = ∑ a with a ≠ 0, G.edgeWeight γ 0 a * G.homeSum γ (a ᵥ* G.B) h := by
  simp only [cycleSum, homeSum, sum_filter, mul_sum]
  rw [← (Fin.consEquiv fun _ : Fin (h + 1) => Fin k → F).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have z : (0 : Fin m → F) ᵥ* G.P + a ᵥ* G.B = a ᵥ* G.B := by simp
  have e (c : Fin h → Fin k → F) :
      G.IsFundamental (Fin.cons a c : Fin (h + 1) → Fin k → F) ↔ a ≠ 0 ∧
        (∀ t < h, G.state (a ᵥ* G.B) (burst 0 c) t ≠ 0) ∧ G.state (a ᵥ* G.B) (burst 0 c) h = 0 := by
    rw [IsFundamental, burst_cons_zero, state_cons, z]
    refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun H t ht => ?_, fun H t h₀ ht => ?_⟩
    · have := H (t + 1) (by omega) (by omega)
      rwa [state_cons, z] at this
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
      rw [Nat.succ_eq_add_one, state_cons, z]
      exact H t (by omega)
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, e, cycleWeight, weight_cons, z]
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ne_eq, ha, not_false_eq_true, true_and, ite_true]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp

/-- **A finite certificate for the enumerator.** `V` bounds the weight of the paths from a state to
zero and `L` the same sum with each path counted once for every edge. It is enough that `V` is
at least one at zero and that each satisfies one inequality at every nonzero state. -/
theorem tsum_cycleSum_le [Fintype F] (γ : ℝ≥0∞) (V L : (Fin m → F) → ℝ≥0∞)
    (hV₀ : 1 ≤ V 0)
    (hV : ∀ s ≠ 0, ∑ a, G.edgeWeight γ s a * V (s ᵥ* G.P + a ᵥ* G.B) ≤ V s)
    (hL : ∀ s ≠ 0, ∑ a, G.edgeWeight γ s a *
      (V (s ᵥ* G.P + a ᵥ* G.B) + L (s ᵥ* G.P + a ᵥ* G.B)) ≤ L s) :
    ∑' h, h * G.cycleSum γ h ≤
      ∑ a : Fin k → F with a ≠ 0, G.edgeWeight γ 0 a * (V (a ᵥ* G.B) + L (a ᵥ* G.B)) := by
  classical
  have zeroV (H : ℕ) : ∑ h ∈ range (H + 1), G.homeSum γ 0 h = 1 := by
    simp [homeSum_zero_left]
  have zeroL (H : ℕ) : ∑ h ∈ range (H + 1), (h : ℝ≥0∞) * G.homeSum γ 0 h = 0 := by
    refine sum_eq_zero fun h _ => ?_
    rw [homeSum_zero_left]
    split_ifs with hh <;> simp [hh]
  have boundV (H : ℕ) (s : Fin m → F) : ∑ h ∈ range (H + 1), G.homeSum γ s h ≤ V s := by
    induction H generalizing s with
    | zero =>
      by_cases hs : s = 0
      · rw [hs, zeroV]; exact hV₀
      · simp [homeSum_zero_right, hs]
    | succ H ih =>
      by_cases hs : s = 0
      · rw [hs, zeroV]; exact hV₀
      · rw [sum_range_succ', G.homeSum_zero_right γ hs, add_zero]
        simp only [G.homeSum_succ γ hs]
        rw [sum_comm]
        simp only [← mul_sum]
        exact (sum_le_sum fun a _ => mul_le_mul_right (ih _) _).trans (hV s hs)
  have boundL (H : ℕ) (s : Fin m → F) :
      ∑ h ∈ range (H + 1), (h : ℝ≥0∞) * G.homeSum γ s h ≤ L s := by
    induction H generalizing s with
    | zero => simp
    | succ H ih =>
      by_cases hs : s = 0
      · rw [hs, zeroL]; exact zero_le
      · rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
        simp only [G.homeSum_succ γ hs, mul_sum]
        rw [sum_comm]
        refine (sum_le_sum fun a _ => ?_).trans (hL s hs)
        simp only [mul_left_comm _ (G.edgeWeight γ s a), ← mul_sum, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul, sum_add_distrib]
        rw [add_comm]
        exact mul_le_mul_right (add_le_add (boundV H _) (ih _)) _
  refine ENNReal.tsum_le_of_sum_range_le fun H => ?_
  refine (sum_le_sum_of_subset (range_mono (by omega : H ≤ H + 1 + 1))).trans ?_
  rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
  simp only [cycleSum_succ, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  simp only [mul_left_comm _ (G.edgeWeight γ 0 a), ← mul_sum, Nat.cast_add, Nat.cast_one,
    add_mul, one_mul, sum_add_distrib]
  rw [add_comm]
  exact mul_le_mul_right (add_le_add (boundV H _) (boundL H _)) _

end Cslib.Code.LinearStateMachine
