/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import CslibFrontier.Probability.Divergence.Information
import CslibFrontier.Probability.Divergence.Product
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Mutual information of a joint law

Divergence from the product of the marginals works even when no joint density
exists. In particular, a noiseless copy of an atomless variable has infinite
information. A countably supported coordinate always gives absolute continuity.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 42, Definition 3.1,
  Example 3.1 and Theorem 3.2. See also p. 44, Theorem 3.4(a).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace W] (P : Measure (X × Y)) [IsProbabilityMeasure P]

/-- Mutual information in nats for a joint probability measure, possibly infinite. -/
@[expose] noncomputable def measureMutualInfo (P : Measure (X × Y)) : ℝ≥0∞ :=
  klDiv P (P.fst.prod P.snd)

/-- Information vanishes precisely for independent coordinates. -/
theorem measureMutualInfo_eq_zero_iff : measureMutualInfo P = 0 ↔ P = P.fst.prod P.snd :=
  klDiv_eq_zero_iff

/-- Interchanging the coordinates preserves information. -/
theorem measureMutualInfo_swap : measureMutualInfo (P.map Prod.swap) = measureMutualInfo P := by
  rw [measureMutualInfo, Measure.fst_map_swap, Measure.snd_map_swap, ← Measure.prod_swap]
  exact klDiv_map_measurableEmbedding MeasurableEquiv.prodComm.measurableEmbedding P _

/-- Disintegrating over the first coordinate expresses mutual information as
the mean divergence from the second marginal. -/
theorem measureMutualInfo_eq_lintegral [StandardBorelSpace Y] [Nonempty Y] :
    measureMutualInfo P = ∫⁻ x, klDiv (P.condKernel x) P.snd ∂P.fst := by
  have h := klDiv_compProd_prod_comp_eq_lintegral P.fst P.condKernel
  rw [← Measure.snd_compProd, Measure.disintegrate] at h
  exact h

private lemma prod_marginals_map {f : X → Z} {g : Y → W}
    (hf : Measurable f) (hg : Measurable g) :
    (P.map (Prod.map f g)).fst.prod (P.map (Prod.map f g)).snd =
      (P.fst.prod P.snd).map (Prod.map f g) := by
  rw [← Measure.map_prod_map _ _ hf hg]
  simp only [Measure.fst, Measure.snd, Measure.map_map measurable_fst (hf.prodMap hg),
    Measure.map_map measurable_snd (hf.prodMap hg), Measure.map_map hf measurable_fst,
    Measure.map_map hg measurable_snd]
  rfl

/-- Separate processing of the observations cannot increase information.
Projection to one component gives the more-data inequality. -/
theorem measureMutualInfo_map_le {f : X → Z} {g : Y → W}
    (hf : Measurable f) (hg : Measurable g) :
    measureMutualInfo (P.map (Prod.map f g)) ≤ measureMutualInfo P := by
  rw [measureMutualInfo, prod_marginals_map P hf hg]
  exact klDiv_map_le _ _ (hf.prodMap hg)

-- Theorem 3.2(e), forgetting the second observation.
private example (Q : Measure ((X × Z) × Y)) [IsProbabilityMeasure Q] :
    measureMutualInfo (Q.map (Prod.map Prod.fst id)) ≤ measureMutualInfo Q :=
  measureMutualInfo_map_le Q measurable_fst measurable_id

/-- Measurable embeddings on each side preserve mutual information. -/
theorem measureMutualInfo_map {f : X → Z} {g : Y → W}
    (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g) :
    measureMutualInfo (P.map (Prod.map f g)) = measureMutualInfo P := by
  rw [measureMutualInfo, prod_marginals_map P hf.measurable hg.measurable]
  exact klDiv_map_measurableEmbedding (hf.prodMap hg) _ _

/-- If one coordinate is supported on a countable set, the joint law admits a
density relative to the product of its marginals. No regular conditional law is needed. -/
theorem absolutelyContinuous_prod_marginals_of_countable {s : Set X} (hs : s.Countable)
    (hP : ∀ᵐ z ∂P, z.1 ∈ s) : P ≪ P.fst.prod P.snd := by
  refine Measure.AbsolutelyContinuous.mk fun E _ hE => ?_
  have ha : ∀ᵐ z ∂P, ∀ᵐ y ∂P.snd, (z.1, y) ∉ E :=
    ae_of_ae_map measurable_fst.aemeasurable (Measure.ae_ae_of_ae_prod
      (p := fun z => z ∉ E) (μ := P.fst) (ν := P.snd) (ae_iff.mpr (by simpa using hE)))
  have hb : ∀ᵐ z ∂P, ∀ x ∈ s, (∀ᵐ y ∂P.snd, (x, y) ∉ E) → (x, z.2) ∉ E := by
    rw [ae_ball_iff hs]
    intro x _
    by_cases h : ∀ᵐ y ∂P.snd, (x, y) ∉ E
    · exact (ae_of_ae_map measurable_snd.aemeasurable h).mono fun _ hy _ => hy
    · exact .of_forall fun _ hy => (h hy).elim
  have hn : ∀ᵐ z ∂P, z ∉ E := by
    filter_upwards [hP, ha, hb] with z hz hy hx using hx z.1 hz hy
  exact measure_mono_null (show E ⊆ {z | ¬ z ∉ E} from fun _ he => not_not_intro he) (ae_iff.mp hn)

/-- A noiseless copy has infinite information whenever the law is not concentrated
on a countable set, including mixtures with a continuous component. -/
theorem measureMutualInfo_diagonal [MeasurableEq X] (μ : Measure X)
    [IsProbabilityMeasure μ] (hd : ¬ ∃ s : Set X, s.Countable ∧ ∀ᵐ x ∂μ, x ∈ s) :
    ¬ μ.map (fun x => (x, x)) ≪ μ.prod μ ∧
      measureMutualInfo (μ.map fun x => (x, x)) = ⊤ := by
  suffices hn : ¬ μ.map (fun x => (x, x)) ≪ μ.prod μ by
    refine ⟨hn, ?_⟩
    change measureMutualInfo (μ.map fun x => (id x, id x)) = ⊤
    rw [measureMutualInfo, Measure.fst_map_prodMk measurable_id measurable_id,
      Measure.snd_map_prodMk measurable_id measurable_id, Measure.map_id]
    exact klDiv_of_not_ac hn
  intro h
  let s := {x | 0 < μ {x}}
  have hs : s.Countable := Measure.countable_meas_pos_of_disjoint_iUnion
    (fun x : X => measurableSet_singleton x) (fun _ _ h => Set.disjoint_singleton.mpr h)
  let E := Set.diagonal X ∩ Prod.fst ⁻¹' sᶜ
  have hE : MeasurableSet E := measurableSet_diagonal.inter
    (measurable_fst hs.measurableSet.compl)
  have hn : μ.prod μ E = 0 := by
    rw [Measure.prod_apply hE]
    rw [← lintegral_zero (μ := μ)]
    apply lintegral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ s
    · simp [E, Set.preimage, hx]
    · have hz : μ {x} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hx)
      simpa [E, Set.diagonal, Set.preimage, hx, eq_comm] using hz
  have he := h hn
  rw [Measure.map_apply (by fun_prop) hE] at he
  exact hd ⟨s, hs, ae_iff.mpr (by simpa [E, Set.diagonal, Set.preimage] using he)⟩

-- Example 3.1, including the standard normal law.
private example :
    measureMutualInfo ((gaussianReal 0 1).map fun x => (x, x)) = ⊤ := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  refine (measureMutualInfo_diagonal _ ?_).2
  rintro ⟨s, hs, h⟩
  have he := (ae_iff.mp h)
  change gaussianReal 0 1 sᶜ = 0 at he
  simp [prob_compl_eq_one_sub hs.measurableSet, hs.measure_zero] at he

end Cslib.Probability
