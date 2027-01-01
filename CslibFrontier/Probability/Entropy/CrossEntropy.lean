/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy

/-!
# Cross-entropy for arbitrary discrete laws

Logarithmic loss is infinite when a model gives zero mass to an observed outcome.
A pointwise logarithm bound proves optimality of the true law without subtracting two
possibly infinite entropies.

## Main results

* `Cslib.Probability.PMF.extendedEntropy_le_crossEntropy` gives the lower bound.
* `Cslib.Probability.PMF.crossEntropy_eq_iff` characterizes all minimizers.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 24, Corollary 2.4 and p. 100, Example 5.2.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {α : Type*}

/-- Expected logarithmic loss in bits of the model `q` on data from `p`. A null outcome under
both laws contributes zero by the extended nonnegative convention `0 * ⊤ = 0`. -/
noncomputable def crossEntropy (p q : PMF α) : ℝ≥0∞ :=
  ∑' a, p a * (if q a = 0 then ⊤ else ENNReal.ofReal (surprisal q a))

/-- The true law achieves its own entropy as expected logarithmic loss. -/
@[simp] theorem crossEntropy_self (p : PMF α) : crossEntropy p p = extendedEntropy p := by
  rw [crossEntropy, extendedEntropy_eq_tsum]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0 <;> simp [ha]

/-- When the model covers the data and the weighted surprisals are summable,
their sum computes the extended log loss. -/
theorem crossEntropy_eq_of_hasSum {p q : PMF α} (h : p.support ⊆ q.support)
    {L : ℝ} (hs : HasSum (fun a => (p a).toReal * surprisal q a) L) :
    crossEntropy p q = ENNReal.ofReal L := by
  rw [crossEntropy, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun a =>
    mul_nonneg ENNReal.toReal_nonneg (surprisal_nonneg q a)) hs.summable]
  refine tsum_congr fun a => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top a)]
  by_cases ha : p a = 0
  · simp [ha]
  rw [ite_eq_right (show q a ≠ 0 from h ha)]

/-- If the model covers the support, the finite loss sum uses the ordinary information
content even at outcomes of probability zero. -/
theorem crossEntropy_eq_ofReal [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    crossEntropy p q = ENNReal.ofReal (∑ a, (p a).toReal * surprisal q a) :=
  crossEntropy_eq_of_hasSum h (hasSum_fintype _)

private lemma strict_log_loss (p q : PMF α) (a : α) (hne : p a ≠ q a) :
    p a * ENNReal.ofReal (surprisal p a) + p a / ENNReal.ofReal (Real.log 2) <
      p a * (if q a = 0 then ⊤ else ENNReal.ofReal (surprisal q a)) +
        q a / ENNReal.ofReal (Real.log 2) := by
  have hl := Real.log_pos one_lt_two
  have hn := (ENNReal.ofReal_pos.mpr hl).ne'
  have hf (r : PMF α) : r a / ENNReal.ofReal (Real.log 2) ≠ ⊤ :=
    ENNReal.div_ne_top (r.apply_ne_top a) hn
  by_cases hq : q a = 0
  · rw [ite_eq_left hq, ENNReal.mul_top (hne.trans_eq hq), top_add]
    exact lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top, hf p⟩)
  rw [ite_eq_right hq]
  by_cases hp : p a = 0
  · simpa only [hp, zero_mul, ENNReal.zero_div, zero_add] using
      ENNReal.div_pos hq (ENNReal.ofReal_ne_top (r := Real.log 2))
  have hx := ENNReal.toReal_pos hp (p.apply_ne_top a)
  have hy := ENNReal.toReal_pos hq (q.apply_ne_top a)
  have hxy : (q a).toReal ≠ (p a).toReal :=
    fun h => hne ((ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (q.apply_ne_top a)).mp h.symm)
  have h := mul_lt_mul_of_pos_right
    (Real.log_lt_sub_one_of_pos (div_pos hy hx) (fun h => hxy ((div_eq_one_iff_eq hx.ne').mp h))) hx
  rw [Real.log_div hy.ne' hx.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne', one_mul] at h
  rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top, hf p⟩)
      (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top, hf q⟩),
    ENNReal.toReal_add (ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top) (hf p),
    ENNReal.toReal_add (ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top) (hf q)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal hl.le,
    ENNReal.toReal_ofReal (surprisal_nonneg _ _)]
  simp only [surprisal, Real.logb]
  field_simp
  linarith

private lemma log_loss_sum (p q : PMF α) :
    extendedEntropy p ≤ crossEntropy p q ∧
    (extendedEntropy p ≠ ⊤ → crossEntropy p q = extendedEntropy p → p = q) := by
  let c := ENNReal.ofReal (Real.log 2)
  have hc : 1 / c ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'
  let f (a : α) := p a * ENNReal.ofReal (surprisal p a) + p a / c
  let g (a : α) := p a * (if q a = 0 then ⊤ else ENNReal.ofReal (surprisal q a)) + q a / c
  have hfg (a) : f a ≤ g a := by
    by_cases h : p a = q a
    · unfold f g surprisal
      rw [h]
      split
      · rename_i hz
        simp [hz]
      · exact le_rfl
    exact (strict_log_loss p q a h).le
  have hf : ∑' a, f a = extendedEntropy p + 1 / c := by
    simp only [f, extendedEntropy_eq_tsum, tsum_add, div_eq_mul_inv, ENNReal.tsum_mul_right,
      PMF.tsum_coe]
  have hg : ∑' a, g a = crossEntropy p q + 1 / c := by
    simp only [g, crossEntropy, tsum_add, div_eq_mul_inv, ENNReal.tsum_mul_right, PMF.tsum_coe]
  constructor
  · apply ENNReal.le_of_add_le_add_right hc
    rw [← hf, ← hg]
    exact tsum_le_tsum hfg
  · intro hp he
    ext a
    by_contra h
    have hl := ENNReal.tsum_lt_tsum (i := a) (hf ▸ ENNReal.add_ne_top.mpr ⟨hp, hc⟩)
      hfg (strict_log_loss p q a h)
    rw [hf, hg, he] at hl
    exact lt_irrefl _ hl

/-- No discrete model achieves lower expected log loss than the true law. -/
theorem extendedEntropy_le_crossEntropy (p q : PMF α) :
    extendedEntropy p ≤ crossEntropy p q :=
  (log_loss_sum p q).1

/-- For finite entropy the true law uniquely minimizes expected log loss
([PolyanskiyWu2025], Corollary 2.4). For infinite entropy every law attains infinite loss. -/
theorem crossEntropy_eq_iff (p q : PMF α) :
    crossEntropy p q = extendedEntropy p ↔ extendedEntropy p = ⊤ ∨ p = q := by
  refine ⟨fun he => or_iff_not_imp_left.mpr fun hp => (log_loss_sum p q).2 hp he, ?_⟩
  rintro (ht | rfl)
  · exact le_antisymm (ht ▸ le_top) (extendedEntropy_le_crossEntropy p q)
  exact crossEntropy_self p

private lemma crossEntropy_gibbs (p q : PMF α) (f : α → ℝ) {t m Z : ℝ}
    (hm : HasSum (fun x => (p x).toReal * f x) m) (hZ : 0 < Z)
    (hq : ∀ y, (q y).toReal = Real.exp (-t * f y) / Z) :
    crossEntropy p q * ENNReal.ofReal (Real.log 2) = ENNReal.ofReal (t * m + Real.log Z) := by
  have hs : p.support ⊆ q.support := by
    intro y _ hy
    have h : 0 < (q y).toReal := (hq y).symm ▸ div_pos (Real.exp_pos _) hZ
    simp [hy] at h
  have hl := Real.log_pos one_lt_two
  have hsum : HasSum (fun y => (p y).toReal * surprisal q y)
      ((t * m + Real.log Z) / Real.log 2) := by
    have h := ((hm.mul_left t).add
      ((summable_toReal p).hasSum.mul_right (Real.log Z))).div_const (Real.log 2)
    rw [tsum_toReal, one_mul] at h
    refine h.congr_fun fun y => ?_
    rw [surprisal, Real.logb, hq, Real.log_div (Real.exp_pos _).ne' hZ.ne']
    rw [Real.log_exp]
    ring
  rw [crossEntropy_eq_of_hasSum hs hsum, ← ENNReal.ofReal_mul' hl.le, div_mul_cancel₀ _ hl.ne']

/-- The Gibbs bound for discrete entropy (Example 5.2). The mean energy is
at most `a` and the partition sum converges at every positive inverse
temperature. Entropy on the left is converted from bits to nats. -/
theorem extendedEntropy_le_iInf_log_partition (p : PMF α) (f : α → ℝ) {m a : ℝ}
    (hm : HasSum (fun x => (p x).toReal * f x) m) (ha : m ≤ a)
    (hz : ∀ t : ℝ, 0 < t → Summable fun x => Real.exp (-t * f x)) :
    extendedEntropy p * ENNReal.ofReal (Real.log 2) ≤
      ⨅ t : ℝ, ⨅ _ : 0 < t, ENNReal.ofReal (t * a + Real.log (∑' x, Real.exp (-t * f x))) := by
  refine le_iInf fun t => le_iInf fun ht => ?_
  let w := fun x => Real.exp (-t * f x)
  let Z := ∑' x, w x
  obtain ⟨x, _⟩ := p.support_nonempty
  have hZ : 0 < Z := (hz t ht).tsum_pos (fun _ => (Real.exp_pos _).le) x (Real.exp_pos _)
  have he : (∑' x, ENNReal.ofReal (w x)) = ENNReal.ofReal Z :=
    (ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (hz t ht)).symm
  let q := PMF.normalize (fun x => ENNReal.ofReal (w x))
    (he.trans_ne (ENNReal.ofReal_pos.mpr hZ).ne') (he.trans_ne ENNReal.ofReal_ne_top)
  have hq (y : α) : (q y).toReal = w y / Z := by
    rw [PMF.normalize_apply, he, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal hZ.le, div_eq_mul_inv]
  apply le_trans (mul_le_mul_of_nonneg_right (extendedEntropy_le_crossEntropy p q) zero_le)
  rw [crossEntropy_gibbs p q f hm hZ hq]
  exact ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left ha ht.le) le_rfl)

/-- The Gibbs bound in Example 5.2 is attained when a positive inverse temperature
gives a Gibbs law whose mean energy saturates the constraint. This proves optimality
of that temperature without requiring a minimizer of the dual objective as input. -/
theorem extendedEntropy_eq_iInf_log_partition_of_gibbs (p : PMF α) (f : α → ℝ) {a t : ℝ}
    (ha : HasSum (fun x => (p x).toReal * f x) a)
    (hz : ∀ s : ℝ, 0 < s → Summable fun x => Real.exp (-s * f x)) (ht : 0 < t)
    (hp : ∀ x, (p x).toReal = Real.exp (-t * f x) / ∑' y, Real.exp (-t * f y)) :
    extendedEntropy p * ENNReal.ofReal (Real.log 2) =
      ⨅ s : ℝ, ⨅ _ : 0 < s, ENNReal.ofReal (s * a + Real.log (∑' x, Real.exp (-s * f x))) := by
  refine le_antisymm (extendedEntropy_le_iInf_log_partition p f ha le_rfl hz) ?_
  obtain ⟨x, _⟩ := p.support_nonempty
  have hZ := (hz t ht).tsum_pos (fun _ => (Real.exp_pos _).le) x (Real.exp_pos _)
  rw [← crossEntropy_self p, crossEntropy_gibbs p p f ha hZ hp]
  exact iInf_le_of_le t (iInf_le _ ht)

end Cslib.Probability.PMF
