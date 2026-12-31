/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.PMF.Geometric
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Probability.PMF.Map

/-!
# Infinite discrete entropy

A geometric choice of block length followed by a uniform word gives a discrete law of
infinite entropy. The construction below uses lengths `2^n` with probability `2^(-n-1)`.
It differs from the logarithmic tail in [PolyanskiyWu2025], prepublication 2024-08-16,
Example 1.3 (p. 10). Dropping an extra fair bit explains the finiteness hypothesis in
`extendedEntropy_map_eq_iff` and the issue with unrestricted equality in Theorem 1.4(f)
(p. 12).
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- The entropy in bits of the number of failures before a success, including the
deterministic case. The continuation probability is `r`, so the success probability is `1-r`.
This is [PolyanskiyWu2025], prepublication 2024-08-16, Example 1.2 (p. 10), using
symmetry of binary entropy and converting the natural logarithm to bits. -/
theorem extendedEntropy_geometric {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    extendedEntropy (geometric r h0 h1) =
      ENNReal.ofReal (Real.binEntropy r / Real.log 2 / (1 - r)) := by
  let p := geometric r h0 h1
  rcases h0.eq_or_lt with hr | hr
  · subst r
    rw [Real.binEntropy_zero, zero_div, zero_div, ENNReal.ofReal_zero, extendedEntropy_eq_zero_iff]
    have hp : p 0 = 1 := by simp [p, geometric_apply]
    rw [(p.apply_eq_one_iff _).mp hp]
    exact Set.subsingleton_singleton
  have hm : Summable fun n : ℕ => (p n).toReal * (n : ℝ) := by
    by_contra h
    have he := geometric_tsum_expect h0 h1
    exact (div_pos hr (sub_pos.mpr h1)).ne' (he.symm.trans (tsum_eq_zero_of_not_summable h))
  have hs := ((summable_toReal p).hasSum.mul_right (-Real.logb 2 (1-r))).add
    (hm.hasSum.mul_right (-Real.logb 2 r))
  have hterm (n : ℕ) : (p n).toReal * (-Real.logb 2 (1-r)) +
      (p n).toReal * n * (-Real.logb 2 r) = (p n).toReal * surprisal p n := by
    rw [surprisal, geometric_apply_toReal, Real.logb_mul (sub_pos.mpr h1).ne'
      (pow_pos hr n).ne', Real.logb_pow]
    ring
  simp only [hterm, tsum_toReal] at hs
  rw [extendedEntropy_eq_tsum]
  have he : (∑' n, (p n).toReal * surprisal p n) = Real.binEntropy r / Real.log 2 / (1-r) := by
    rw [hs.tsum_eq, geometric_tsum_expect, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.negMulLog, Real.negMulLog, Real.logb, Real.logb]
    field_simp [(sub_pos.mpr h1).ne', (Real.log_pos one_lt_two).ne']
    ring
  rw [← he, ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg ENNReal.toReal_nonneg (surprisal_nonneg p n)) hs.summable]
  simp only [p, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- Every infinite alphabet admits a discrete distribution of infinite entropy. -/
theorem exists_extendedEntropy_eq_top (α : Type*) [Infinite α] :
    ∃ p : PMF α, extendedEntropy p = ⊤ := by
  let p := geometric (1 / 2) (by norm_num) (by norm_num)
  let k (n : ℕ) := PMF.uniformOfFintype (Fin (2 ^ n) → Bool)
  let q := p.bind fun n => (k n).map (Sigma.mk n)
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Σ n : ℕ, Fin (2 ^ n) → Bool)
  refine ⟨q.map (Infinite.natEmbedding α ∘ e), ?_⟩
  rw [extendedEntropy_map_of_injOn _ ((Infinite.natEmbedding α).injective.comp he).injOn]
  have h (n : ℕ) : p n * extendedEntropy (k n) = ENNReal.ofReal (1 / 2) := by
    rw [extendedEntropy_eq_ofReal, entropy_uniform, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one
        (by norm_num), mul_one, geometric_apply,
      ← ENNReal.ofReal_mul (by positivity)]
    push_cast
    rw [mul_assoc, ← mul_pow]
    norm_num
  unfold q
  rw [extendedEntropy_bind_sigma]
  simp only [h, ENNReal.tsum_const_eq_top_of_ne_zero (by positivity :
    ENNReal.ofReal (1 / 2) ≠ 0), add_top]

/-- The first coordinate can retain all the entropy while forgetting a supported bit.
Thus equality alone does not characterize lossless observations at infinity. -/
theorem exists_extendedEntropy_map_eq_not_injOn :
    ∃ p : PMF (ℕ × Bool), extendedEntropy (p.map Prod.fst) = extendedEntropy p ∧
      ¬ Set.InjOn Prod.fst p.support := by
  obtain ⟨q, hq⟩ := exists_extendedEntropy_eq_top ℕ
  let p := q.bind fun n => (PMF.uniformOfFintype Bool).map (n, ·)
  have hm : p.map Prod.fst = q := map_fst_bind_pair _ _
  refine ⟨p, (extendedEntropy_map_le p Prod.fst).antisymm ?_, ?_⟩
  · rw [hm, hq]
    exact le_top
  obtain ⟨n, hn⟩ := q.support_nonempty
  have hs (b : Bool) : (n, b) ∈ p.support := by
    exact (PMF.mem_support_bind_iff ..).2 ⟨n, hn, (PMF.mem_support_map_iff ..).2
      ⟨b, by simp, rfl⟩⟩
  intro hi
  exact Bool.false_ne_true (congrArg Prod.snd (hi (hs false) (hs true) rfl))

end Cslib.Probability.PMF
