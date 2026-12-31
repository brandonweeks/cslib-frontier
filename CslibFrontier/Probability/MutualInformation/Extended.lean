/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.KLBridge
public import CslibFrontier.Probability.PMF.ExactCoupling
import CslibFrontier.Probability.PMF.Map

/-!
# Mutual information by discrete approximation

Using the divergence from the independent coupling avoids subtracting infinite
entropies. Finite observations that eventually isolate every atom recover the
full divergence in the limit, even when it is infinite.
-/

public section

namespace Cslib.Probability.PMF

open Filter Topology Cslib.Probability.MutualInformation
open scoped ENNReal

variable {α β : Type*}

/-- Mutual information in bits for discrete laws, including infinite values. -/
@[expose] noncomputable def extendedMutualInfo (P : PMF (α × β)) : ℝ≥0∞ :=
  klDivBits P (indepCoupling (P.map Prod.fst) (P.map Prod.snd))

/-- Divergence from the independent coupling agrees with the finite entropy formula. -/
theorem extendedMutualInfo_eq_ofReal [Finite α] [Finite β] (P : PMF (α × β)) :
    extendedMutualInfo P = ENNReal.ofReal (mutualInfo P) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have hs : P.support ⊆ (indepCoupling (P.map Prod.fst) (P.map Prod.snd)).support := by
    intro x hx
    rw [PMF.mem_support_iff, indepCoupling, bind_map_prodMk_apply]
    exact mul_ne_zero (ne_of_gt ((pos_of_ne_zero hx).trans_le (le_map_apply P Prod.fst x)))
      (ne_of_gt ((pos_of_ne_zero hx).trans_le (le_map_apply P Prod.snd x)))
  rw [extendedMutualInfo, ← ENNReal.ofReal_toReal (klDivBits_ne_top_iff.mpr hs),
    toReal_klDivBits_eq_sum hs,
    mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, conditionalEntropy,
    entropy_map_eq_sum, entropy_map_eq_sum,
    entropy_eq_sum_surprisal, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : P x = 0
  · simp [hx]
  have hn (p : PMF (α × β)) (h : p x ≠ 0) :=
    ENNReal.toReal_pos h (p.apply_ne_top x)
  have hq := hn _ (hs hx)
  rw [indepCoupling, bind_map_prodMk_apply, ENNReal.toReal_mul] at hq ⊢
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hq.ne'
  simp only [surprisal, Real.logb, Real.log_div (hn P hx).ne' hq.ne', Real.log_mul ha hb]
  ring

/-- Coordinatewise observations eventually isolating each atom recover discrete mutual
information, even if the marginal entropies are infinite. -/
theorem tendsto_extendedMutualInfo_map [Countable α] [Countable β] {ι : Type*} {l : Filter ι}
    {A B : ι → Type*} [∀ i, Countable (A i)] [∀ i, Countable (B i)]
    (P : PMF (α × β)) (f : ∀ i, α → A i) (g : ∀ i, β → B i)
    (hf : ∀ a, ∀ᶠ i in l, ∀ b, f i b = f i a → b = a)
    (hg : ∀ a, ∀ᶠ i in l, ∀ b, g i b = g i a → b = a) :
    Tendsto (fun i => extendedMutualInfo (P.map (Prod.map (f i) (g i)))) l
      (𝓝 (extendedMutualInfo P)) := by
  have h (x : α × β) : ∀ᶠ i in l, ∀ y, Prod.map (f i) (g i) y = Prod.map (f i) (g i) x → y = x := by
    filter_upwards [hf x.1, hg x.2] with i hi hj
    exact fun y hy => Prod.ext (hi _ (congrArg Prod.fst hy)) (hj _ (congrArg Prod.snd hy))
  refine (tendsto_klDivBits_map P (indepCoupling (P.map Prod.fst) (P.map Prod.snd))
    (fun i => Prod.map (f i) (g i)) h).congr fun i => ?_
  simp only [extendedMutualInfo, indepCoupling, PMF.map_bind, PMF.map_comp, Function.comp_def,
    Prod.map_apply, PMF.bind_map]
  rfl

end Cslib.Probability.PMF
