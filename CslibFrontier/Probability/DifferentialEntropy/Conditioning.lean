/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.DifferentialEntropy.Extended
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Conditioning and differential entropy

For a joint law with a conditional density, the log-likelihood ratio against
the product of the marginals is the difference of two log densities.
Only the first coordinate requires a reference measure.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 2.7(c), p. 27.
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Real Cslib.ForMathlib.Analysis

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} [SigmaFinite μ] {P : Measure (α × β)} [IsProbabilityMeasure P]

/-- For two densities against a common reference, positivity of the second
almost everywhere under the first gives absolute continuity. -/
theorem absolutelyContinuous_of_rnDeriv_pos {M N ρ : Measure α}
    [SigmaFinite N] [SigmaFinite ρ] (hm : M ≪ ρ) (hn : N ≪ ρ)
    (hp : ∀ᵐ x ∂M, 0 < N.rnDeriv ρ x) : M ≪ N := by
  rw [← Measure.ae_le_iff_absolutelyContinuous]
  intro s hs
  change ∀ᵐ x ∂N, x ∈ s at hs
  rw [← Measure.withDensity_rnDeriv_eq N ρ hn,
    ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at hs
  change ∀ᵐ x ∂M, x ∈ s
  filter_upwards [hm.ae_le hs, hp] with x hx hpos
  exact hx hpos.ne'

/-- A joint density gives a conditional density with respect to the first
reference and the actual second marginal. -/
theorem absolutelyContinuous_prod_snd {P : Measure (α × β)} [SigmaFinite P.snd]
    {μ : Measure α} [SigmaFinite μ] {ν : Measure β} [SigmaFinite ν]
    (h : P ≪ μ.prod ν) : P.snd ≪ ν ∧ P ≪ μ.prod P.snd := by
  have hy : P.snd ≪ ν :=
    (h.map measurable_snd).trans Measure.quasiMeasurePreserving_snd.absolutelyContinuous
  refine ⟨hy, ?_⟩
  have hpos := Measure.rnDeriv_pos hy
  apply absolutelyContinuous_of_rnDeriv_pos h (Measure.AbsolutelyContinuous.rfl.prod hy)
  filter_upwards [h.ae_le (rnDeriv_prod_right μ hy),
    ae_of_ae_map (f := Prod.snd) (μ := P) measurable_snd.aemeasurable
      hpos] with z hz hz'
  rw [hz]
  exact hz'

/-- The log density of the joint law relative to independent marginals is
the conditional log density minus the first marginal log density. -/
theorem llr_prod_marginals (h : P ≪ μ.prod P.snd) :
    P.fst ≪ μ ∧ P ≪ P.fst.prod P.snd ∧
    llr P (P.fst.prod P.snd) =ᵐ[P]
      fun z => llr P (μ.prod P.snd) z - llr P.fst μ z.1 := by
  have hx : P.fst ≪ μ := by
    have ht : P.fst ≪ (μ.prod P.snd).fst := h.map measurable_fst
    rwa [Measure.fst_prod] at ht
  have he := rnDeriv_prod_left hx P.snd
  have hpos : ∀ᵐ z ∂P, 0 < P.fst.rnDeriv μ z.1 :=
    ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (Measure.rnDeriv_pos hx)
  have hac : P ≪ P.fst.prod P.snd := by
    apply absolutelyContinuous_of_rnDeriv_pos h (hx.prod .rfl)
    filter_upwards [h.ae_le he, hpos] with z hz hp
    rwa [hz]
  have hl : llr P (P.fst.prod P.snd) =ᵐ[P]
      fun z => llr P (μ.prod P.snd) z - llr P.fst μ z.1 := by
    filter_upwards [hac.ae_le (Measure.rnDeriv_eq_div h (hx.prod .rfl)), h.ae_le he,
      Measure.rnDeriv_pos h, hpos, h.ae_le (Measure.rnDeriv_ne_top P _),
      ae_of_ae_map (f := Prod.fst) (μ := P) measurable_fst.aemeasurable
        (hx.ae_le (Measure.rnDeriv_ne_top P.fst μ))] with z hz hz' h₁ h₂ h₃ h₄
    rw [llr, hz, hz', ENNReal.toReal_div, log_div (ENNReal.toReal_pos h₁.ne' h₃).ne'
      (ENNReal.toReal_pos h₂.ne' h₄).ne']
    rfl
  exact ⟨hx, hac, hl⟩

/-- Conditioning cannot increase finite differential entropy, in nats. The gap
is the divergence of the joint law from the product of its marginals.
The second coordinate may have any law. -/
theorem diffEntropy_sub_conditional_eq_klDiv (h : P ≪ μ.prod P.snd)
    (hi : Integrable (llr P (μ.prod P.snd)) P)
    (hj : Integrable (llr P.fst μ) P.fst) :
    klDiv P (P.fst.prod P.snd) ≠ ⊤ ∧
    diffEntropy μ (fun x => (P.fst.rnDeriv μ x).toReal) -
      diffEntropy (μ.prod P.snd) (fun z => (P.rnDeriv (μ.prod P.snd) z).toReal) =
        (klDiv P (P.fst.prod P.snd)).toReal := by
  obtain ⟨hx, hac, hl⟩ := llr_prod_marginals h
  refine ⟨klDiv_ne_top hac ((hi.sub (hj.comp_measurable measurable_fst)).congr hl.symm), ?_⟩
  rw [diffEntropy_eq_neg_log hx, diffEntropy_eq_neg_log h, integral_neg, integral_neg,
    toReal_klDiv_of_measure_eq hac (by simp),
    integral_congr_ae hl, integral_sub (g := fun z : α × β => llr P.fst μ z.1) hi
      (hj.comp_measurable measurable_fst),
    neg_sub_neg]
  exact congrArg (fun t => (∫ z, llr P (μ.prod P.snd) z ∂P) - t)
    (integral_map (μ := P) measurable_fst.aemeasurable hj.aestronglyMeasurable)

end Cslib.Probability
