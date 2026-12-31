/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import CslibFrontier.Probability.Divergence.ChiSquareDensity
import CslibFrontier.Probability.ChiSquare
import CslibFrontier.Probability.Divergence.Coin
import CslibFrontier.Probability.Divergence.MixtureDerivative
import CslibFrontier.Probability.Divergence.Information
import CslibFrontier.Probability.SDPI.BinaryChannel
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.StatisticalDistance.ClosedForm

/-!
# Transferring divergence contraction to information

A contraction estimate for two input laws applies pointwise to the conditional
and unconditional input laws of a Markov chain. Integrating gives the same
coefficient for information, even with infinite initial divergence.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 53, Remarks 3.4–3.5,
  pp. 629–630, Definition 33.3 and Example 33.1, and p. 633, Example 33.2 (KL and χ²).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal unitInterval

variable {U X Y : Type*} [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]

/-- The supremum of output-to-input divergence ratios over probability pairs
with positive finite input divergence [PolyanskiyWu2025, Definition 33.3].
The two divergences can act on different measurable spaces. -/
noncomputable def divergenceContraction (D : Measure X → Measure X → ℝ≥0∞)
    (E : Measure Y → Measure Y → ℝ≥0∞) (K : Kernel X Y) : ℝ≥0∞ :=
  ⨆ (P : Measure X) (Q : Measure X) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
    (_ : 0 < D P Q) (_ : D P Q < ⊤), E (K ∘ₘ P) (K ∘ₘ Q) / D P Q

/-- A bound on the contraction coefficient is equivalent to a pointwise
inequality on the admissible pairs. -/
theorem divergenceContraction_le_iff {D : Measure X → Measure X → ℝ≥0∞}
    {E : Measure Y → Measure Y → ℝ≥0∞} {K : Kernel X Y} {c : ℝ≥0∞} :
    divergenceContraction D E K ≤ c ↔
      ∀ P Q : Measure X, IsProbabilityMeasure P → IsProbabilityMeasure Q →
        0 < D P Q → D P Q < ⊤ → E (K ∘ₘ P) (K ∘ₘ Q) ≤ c * D P Q := by
  simp only [divergenceContraction, iSup_le_iff]
  refine forall_congr' fun P => forall_congr' fun Q => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hp => forall_congr' fun ht => ?_
  exact ENNReal.div_le_iff hp.ne' ht.ne

private lemma klDiv_le_of_contraction {K : Kernel X Y} [IsMarkovKernel K]
    {c : ℝ≥0∞} (hc : 0 < c) (he : divergenceContraction klDiv klDiv K ≤ c)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (K ∘ₘ P) (K ∘ₘ Q) ≤ c * klDiv P Q := by
  rcases eq_or_ne (klDiv P Q) 0 with hz | hz
  · simp [klDiv_eq_zero_iff.mp hz]
  rcases eq_or_ne (klDiv P Q) ⊤ with ht | ht
  · rw [ht, ENNReal.mul_top hc.ne']
    exact le_top
  exact divergenceContraction_le_iff.mp he P Q inferInstance inferInstance
    (pos_iff_ne_zero.mpr hz) (lt_top_iff_ne_top.mpr ht)

/-- The Pearson contraction coefficient is bounded by the KL coefficient.
Testing all positive bounds also covers zero contraction and singular pairs. -/
theorem chiSquareDiv_contraction_le_klDiv (K : Kernel X Y) [IsMarkovKernel K] :
    divergenceContraction chiSquareDiv chiSquareDiv K ≤ divergenceContraction klDiv klDiv K := by
  by_contra! h
  obtain ⟨c, hc, hc'⟩ := exists_between h
  have ht := hc'.trans_le le_top
  refine hc'.not_ge (divergenceContraction_le_iff.mpr fun P Q _ _ _ _ => ?_)
  exact chiSquareDiv_comp_le_of_klDiv K ht.ne (fun M N _ _ =>
    klDiv_le_of_contraction (zero_le.trans_lt hc) hc.le M N) P Q

/-- A divergence contraction transfers to the average divergence of conditional
laws from their mixture. Take the coefficient one for ordinary data processing. -/
theorem lintegral_divergence_comp_le
    (D : Measure X → Measure X → ℝ≥0∞) (E : Measure Y → Measure Y → ℝ≥0∞)
    (K : Kernel X Y) [IsMarkovKernel K] {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ P Q : Measure X, IsProbabilityMeasure P → IsProbabilityMeasure Q →
      E (K ∘ₘ P) (K ∘ₘ Q) ≤ c * D P Q)
    (μ : Measure U) [IsProbabilityMeasure μ] (L : Kernel U X) [IsMarkovKernel L] :
    ∫⁻ u, E ((K ∘ₖ L) u) ((K ∘ₖ L) ∘ₘ μ) ∂μ ≤ c * ∫⁻ u, D (L u) (L ∘ₘ μ) ∂μ := by
  rw [← Measure.comp_assoc, ← lintegral_const_mul' _ _ hc]
  exact lintegral_mono fun u => h (L u) (L ∘ₘ μ) inferInstance inferInstance

/-- A channel contracting KL by a finite coefficient contracts information by
the same coefficient for every prior and every encoder. -/
theorem measureMutualInfo_comp_le [StandardBorelSpace X] [StandardBorelSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ P Q : Measure X, IsProbabilityMeasure P → IsProbabilityMeasure Q →
      klDiv (K ∘ₘ P) (K ∘ₘ Q) ≤ c * klDiv P Q)
    (μ : Measure U) [IsProbabilityMeasure μ] (L : Kernel U X) [IsMarkovKernel L] :
    measureMutualInfo (μ ⊗ₘ (K ∘ₖ L)) ≤ c * measureMutualInfo (μ ⊗ₘ L) := by
  simp only [measureMutualInfo, Measure.fst_compProd, Measure.snd_compProd,
    klDiv_compProd_prod_comp_eq_lintegral]
  exact lintegral_divergence_comp_le klDiv klDiv K hc h μ L

private lemma mass_false (P : Measure Bool) [IsProbabilityMeasure P] :
    P.real {false} = 1 - P.real {true} := by
  rw [show ({false} : Set Bool) = {true}ᶜ by ext b; cases b <;> simp]
  exact probReal_compl_eq_one_sub (measurableSet_singleton _)

private lemma klDiv_bool (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv P Q = if P.real {true} = Q.real {true} ∨ Q.real {true} ∈ Set.Ioo (0 : ℝ) 1
      then ENNReal.ofReal (binaryKL (P.real {true}) (Q.real {true})) else ⊤ := by
  have he (M : Measure Bool) [IsProbabilityMeasure M] :
      (PMF.coin ⟨M.real {true}, by simp⟩).toMeasure = M := by
    apply Measure.ext_of_singleton
    intro b
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.coin_apply_toReal,
      ← measureReal_def]
    cases b <;> simp [mass_false]
  simpa only [he, Subtype.ext_iff, Set.mem_Ioo] using
    PMF.klDiv_coin ⟨P.real {true}, by simp⟩ ⟨Q.real {true}, by simp⟩

private lemma binarySymmetric_mass (K : Kernel Bool Bool) [IsMarkovKernel K]
    (δ : I) (h₀ : (K false).real {true} = δ) (h₁ : (K true).real {true} = 1 - δ)
    (M : Measure Bool) [IsProbabilityMeasure M] :
    (K ∘ₘ M).real {true} = (1 - (1 - 2 * (δ : ℝ))) / 2 +
      (1 - 2 * (δ : ℝ)) * M.real {true} := by
  rw [measureReal_def, Measure.bind_apply (measurableSet_singleton _) K.aemeasurable,
    lintegral_fintype, Fintype.sum_bool, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ← measureReal_def, h₀, h₁, mass_false]
  ring

/-- KL contraction for a binary symmetric kernel with crossover probability
`δ`, including both deterministic channels and singular input pairs. -/
theorem klDiv_binarySymmetric_le (K : Kernel Bool Bool) [IsMarkovKernel K]
    (δ : I) (h₀ : (K false).real {true} = δ) (h₁ : (K true).real {true} = 1 - δ)
    (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (K ∘ₘ P) (K ∘ₘ Q) ≤ ENNReal.ofReal ((1 - 2 * (δ : ℝ)) ^ 2) * klDiv P Q := by
  let r := 1 - 2 * (δ : ℝ)
  let T (x : ℝ) := (1 - r) / 2 + r * x
  have hm (M : Measure Bool) [IsProbabilityMeasure M] :
      (K ∘ₘ M).real {true} = T (M.real {true}) := binarySymmetric_mass K δ h₀ h₁ M
  rw [klDiv_bool, klDiv_bool P Q, hm, hm]
  change _ ≤ ENNReal.ofReal (r ^ 2) * _
  have hr : -1 ≤ r ∧ r ≤ 1 := by
    unfold r
    constructor <;> linarith [δ.property.1, δ.property.2]
  by_cases he : P.real {true} = Q.real {true}
  · simp [he, binaryKL_self]
  by_cases hz : r = 0
  · simp [T, hz, binaryKL_self]
  by_cases hq : Q.real {true} ∈ Set.Ioo (0 : ℝ) 1
  · have ht : T (Q.real {true}) ∈ Set.Ioo (0 : ℝ) 1 := by
      obtain ⟨hl, hu⟩ := hq
      unfold T
      rcases le_total 0 r with h | h <;> constructor <;> nlinarith [hr.1, hr.2]
    rw [ite_eq_left (Or.inr ht), ite_eq_left (Or.inr hq), ← ENNReal.ofReal_mul (sq_nonneg r)]
    apply ENNReal.ofReal_le_ofReal
    have hp : P.real {true} ∈ Set.Icc (0 : ℝ) 1 := by simp
    rcases le_total 0 r with h | h
    · exact binaryKL_bsc_le hq.1 hq.2 hp h hr.2
    · have hc (x : ℝ) : T x = 1 - ((1 - -r) / 2 + -r * x) := by unfold T; ring
      rw [hc, hc, binaryKL_complement, ← neg_sq r]
      exact binaryKL_bsc_le hq.1 hq.2 hp (neg_nonneg.mpr h) (by linarith [hr.1])
  · rw [ite_eq_right (not_or.mpr ⟨he, hq⟩), ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hz)).ne']
    exact le_top

-- Apply the same coefficient to an arbitrary auxiliary variable and stochastic encoder.
private example (δ : I) (μ : Measure U) [IsProbabilityMeasure μ]
    (L : Kernel U Bool) [IsMarkovKernel L] :
    let K : Kernel Bool Bool := Kernel.ofFunOfCountable fun b =>
      (PMF.coin (if b then σ δ else δ)).toMeasure
    measureMutualInfo (μ ⊗ₘ (K ∘ₖ L)) ≤
      ENNReal.ofReal ((1 - 2 * (δ : ℝ)) ^ 2) * measureMutualInfo (μ ⊗ₘ L) := by
  intro K
  have : IsMarkovKernel K := ⟨fun b =>
    show IsProbabilityMeasure (PMF.coin (if b then σ δ else δ)).toMeasure from inferInstance⟩
  refine measureMutualInfo_comp_le K ENNReal.ofReal_ne_top (fun P Q _ _ =>
    klDiv_binarySymmetric_le K δ ?_ ?_ P Q) μ L
  all_goals
    simp [K, Kernel.ofFunOfCountable, measureReal_def,
      PMF.coin_apply_toReal, unitInterval.coe_symm_eq]

private lemma chiSquareDiv_fair (P Q : Measure Bool) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hq : Q.real {true} = 1 / 2) :
    chiSquareDiv P Q = ENNReal.ofReal ((1 - 2 * P.real {true}) ^ 2) := by
  have hf (b : Bool) : Q {b} = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q {b}), ← measureReal_def]
    cases b <;> norm_num [mass_false, hq]
  have he := PMF.chiSquareDiv_toMeasure P.toPMF Q.toPMF
  rw [Measure.toPMF_toMeasure, Measure.toPMF_toMeasure, PMF.echiSquare_eq_tsum, tsum_fintype,
    Fintype.sum_bool] at he
  rw [he]
  simp only [Measure.toPMF_apply, ← measureReal_def, mass_false, hf,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The binary symmetric channel contracts KL and Pearson divergence optimally
by its squared bias. A point mass against a fair reference attains the Pearson bound. -/
theorem divergenceContraction_binarySymmetric (K : Kernel Bool Bool) [IsMarkovKernel K]
    (δ : I) (h₀ : (K false).real {true} = δ) (h₁ : (K true).real {true} = 1 - δ) :
    let r := ENNReal.ofReal ((1 - 2 * (δ : ℝ)) ^ 2)
    divergenceContraction klDiv klDiv K = r ∧
      divergenceContraction chiSquareDiv chiSquareDiv K = r := by
  intro r
  have hu : divergenceContraction klDiv klDiv K ≤ r :=
    divergenceContraction_le_iff.mpr fun P Q _ _ _ _ => klDiv_binarySymmetric_le K δ h₀ h₁ P Q
  have hm' := chiSquareDiv_contraction_le_klDiv K
  suffices hl : r ≤ divergenceContraction chiSquareDiv chiSquareDiv K from
    ⟨hu.antisymm (hl.trans hm'), (hm'.trans hu).antisymm hl⟩
  let Q := (PMF.coin ⟨1 / 2, by norm_num⟩).toMeasure
  let P := Measure.dirac false
  have hq : Q.real {true} = 1 / 2 := by simp [Q, measureReal_def, PMF.coin_apply_toReal]
  have hp : P.real {true} = 0 := by simp [P, measureReal_def]
  have hm := binarySymmetric_mass K δ h₀ h₁
  have hk : (K ∘ₘ Q).real {true} = 1 / 2 := by rw [hm, hq]; ring
  have hi : chiSquareDiv P Q = 1 := by simp [chiSquareDiv_fair _ _ hq, hp]
  have hl := divergenceContraction_le_iff.mp
    (le_refl (divergenceContraction chiSquareDiv chiSquareDiv K)) P Q inferInstance
    inferInstance (by simp [hi]) (by simp [hi])
  have hd : (K ∘ₘ P).real {true} = δ := by rw [hm, hp]; ring
  simpa [r, chiSquareDiv_fair _ _ hk, hi, hd] using hl

private lemma etvDist_bool (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    etvDist P Q = 2 * ENNReal.ofReal |P.real {true} - Q.real {true}| := by
  have he := PMF.etvDist_toMeasure P.toPMF Q.toPMF
  rw [Measure.toPMF_toMeasure, Measure.toPMF_toMeasure, ← PMF.ofReal_dist, PMF.dist_bool,
    Measure.toPMF_apply, Measure.toPMF_apply] at he
  exact he

/-- Total variation contracts by the absolute bias. Mathlib uses the full
variation norm, whose factor of two cancels in the ratio. -/
theorem etvDist_contraction_binarySymmetric (K : Kernel Bool Bool) [IsMarkovKernel K]
    (δ : I) (h₀ : (K false).real {true} = δ) (h₁ : (K true).real {true} = 1 - δ) :
    divergenceContraction etvDist etvDist K = ENNReal.ofReal |1 - 2 * (δ : ℝ)| := by
  have he (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
      etvDist (K ∘ₘ P) (K ∘ₘ Q) = ENNReal.ofReal |1 - 2 * (δ : ℝ)| * etvDist P Q := by
    rw [etvDist_bool, etvDist_bool P Q, binarySymmetric_mass K δ h₀ h₁,
      binarySymmetric_mass K δ h₀ h₁, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg _), mul_left_comm]
  refine le_antisymm (divergenceContraction_le_iff.mpr fun P Q _ _ _ _ => (he P Q).le) ?_
  have ht : etvDist (Measure.dirac true) (Measure.dirac false) = 2 := by
    simp [etvDist_bool, measureReal_def]
  have hl := divergenceContraction_le_iff.mp
    (le_refl (divergenceContraction etvDist etvDist K)) (Measure.dirac true)
    (Measure.dirac false) inferInstance inferInstance (by simp [ht]) (by simp [ht])
  rw [he, ht] at hl
  exact (ENNReal.mul_le_mul_iff_left (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp hl

end Cslib.Probability
