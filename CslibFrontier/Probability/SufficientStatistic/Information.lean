/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SufficientStatistic
public import CslibFrontier.Probability.MutualInformation.Conditional
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Information preserved by a sufficient statistic

Conditional independence under a prior characterizes existence of a single
reverse kernel for almost every parameter under that prior.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 54, Theorem 3.9.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Θ X T : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace T]
    [StandardBorelSpace Θ] [Nonempty Θ] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace T] [Nonempty T]

omit [StandardBorelSpace Θ] [Nonempty Θ] [Nonempty T] [Nonempty X] in
private lemma reverse_joint (μ : Measure Θ) [IsProbabilityMeasure μ]
    (J : Kernel Θ (T × X)) [IsMarkovKernel J] (R : Kernel T X) [IsMarkovKernel R] :
    (let P := μ ⊗ₘ J
     P.map (fun p => ((p.2.1, p.1), p.2.2)) =
       P.map (fun p => (p.2.1, p.1)) ⊗ₘ R.prodMkRight Θ) ↔
      ∀ᵐ θ ∂μ, J θ = (J θ).fst ⊗ₘ R := by
  let e : Θ × T × X ≃ᵐ (T × Θ) × X := MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl X))
  let U := fun p : Θ × T × X => (p.2.1, p.1)
  have hu : Measurable U := by unfold U; fun_prop
  have he : (μ ⊗ₘ (J.fst ⊗ₖ R.prodMkLeft Θ)).map e =
      (μ ⊗ₘ J).map U ⊗ₘ R.prodMkRight Θ := by
    refine Measure.ext_of_lintegral _ fun l hl => ?_
    rw [lintegral_map hl e.measurable, Measure.lintegral_compProd (by fun_prop),
      Measure.lintegral_compProd hl, lintegral_map (by fun_prop) hu,
      Measure.lintegral_compProd (by
        exact (hl.lintegral_kernel_prod_right' (κ := R.prodMkRight Θ)).comp hu)]
    refine lintegral_congr fun θ => ?_
    rw [Kernel.compProd_apply_eq_compProd_sectR, Measure.lintegral_compProd (by fun_prop),
      Kernel.fst_apply,
      lintegral_map (by apply Measurable.lintegral_kernel_prod_right; fun_prop) measurable_fst]
    rfl
  change (μ ⊗ₘ J).map e = (μ ⊗ₘ J).map U ⊗ₘ R.prodMkRight Θ ↔ _
  rw [← he, e.map_measurableEquiv_injective.eq_iff, Kernel.compProd_eq_iff]
  simp only [Filter.EventuallyEq, Kernel.compProd_apply_eq_compProd_sectR, Kernel.fst_apply]
  rfl

omit [Nonempty T] in
private lemma condIndep_iff_reverse (μ : Measure Θ) [IsProbabilityMeasure μ]
    (J : Kernel Θ (T × X)) [IsMarkovKernel J] :
    let P := μ ⊗ₘ J
    Prod.fst ⟂ᵢ[(fun p : Θ × T × X => p.2.1), measurable_fst.comp measurable_snd; P]
      (fun p => p.2.2) ↔
      ∃ R : Kernel T X, IsMarkovKernel R ∧ ∀ᵐ θ ∂μ, J θ = (J θ).fst ⊗ₘ R := by
  intro P
  let u := fun p : Θ × T × X => p.2.1
  let v := fun p : Θ × T × X => p.2.2
  have hu : Measurable u := measurable_fst.comp measurable_snd
  have hv : Measurable v := measurable_snd.comp measurable_snd
  rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hv measurable_fst hu,
    condDistrib_ae_eq_iff_measure_eq_compProd (hu.prodMk measurable_fst).aemeasurable
      hv.aemeasurable]
  constructor
  · exact fun h => ⟨condDistrib v u P, inferInstance, (reverse_joint μ J _).mp h⟩
  rintro ⟨R, hR, hr⟩
  have he := (reverse_joint μ J R).mpr hr
  have hm : P.map (fun p => (u p, v p)) = P.map u ⊗ₘ R := by
    refine Measure.ext_of_lintegral _ fun l hl => ?_
    have h := congrArg (fun M => ∫⁻ z, l (z.1.1, z.2) ∂M) he
    rw [Measure.lintegral_compProd (by fun_prop), lintegral_map (by fun_prop) (by fun_prop),
      lintegral_map (by fun_prop) (by fun_prop)] at h
    rw [lintegral_map hl (by fun_prop), Measure.lintegral_compProd hl,
      lintegral_map (by fun_prop) hu]
    exact h
  have hr' := condDistrib_ae_eq_of_measure_eq_compProd hu.aemeasurable hv.aemeasurable hm
  refine he.trans (Measure.compProd_congr ?_)
  refine ae_of_ae_map (μ := P.map (fun p => (u p, p.1))) (f := Prod.fst)
    (p := fun t => R t = condDistrib v u P t) measurable_fst.aemeasurable ?_
  rw [Measure.map_map measurable_fst (hu.prodMk measurable_fst)]
  exact hr'.symm

omit [Nonempty T] in
/-- Discarding the second observation preserves information about the
parameter exactly when the retained information is infinite or one reverse
channel works for almost every parameter under the prior. -/
theorem measureMutualInfo_fst_eq_iff (μ : Measure Θ) [IsProbabilityMeasure μ]
    (J : Kernel Θ (T × X)) [IsMarkovKernel J] :
    measureMutualInfo (μ ⊗ₘ J) = measureMutualInfo (μ ⊗ₘ J.fst) ↔
      measureMutualInfo (μ ⊗ₘ J.fst) = ⊤ ∨
        ∃ R : Kernel T X, IsMarkovKernel R ∧ ∀ᵐ θ ∂μ, J θ = (J θ).fst ⊗ₘ R := by
  let P := μ ⊗ₘ J
  let u := fun p : Θ × T × X => p.2.1
  let v := fun p : Θ × T × X => p.2.2
  have hu : Measurable u := measurable_fst.comp measurable_snd
  have hv : Measurable v := measurable_snd.comp measurable_snd
  have h := measureMutualInfo_chain_map (P := P) hu hv measurable_fst
  have he : (μ ⊗ₘ J.fst).map Prod.swap = P.map fun p => (u p, p.1) := by
    rw [Kernel.fst_eq, Measure.compProd_map measurable_fst,
      Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst)]
    rfl
  change measureMutualInfo (P.map Prod.swap) = _ at h
  rw [measureMutualInfo_swap, ← he, measureMutualInfo_swap] at h
  have hz := measureCondMutualInfo_eq_zero_iff_condIndepFun (P := P) hu hv measurable_fst
  have heq := hz.trans (Iff.trans ⟨fun h => h.symm, fun h => h.symm⟩ (condIndep_iff_reverse μ J))
  rw [← heq, show measureMutualInfo (μ ⊗ₘ J) = _ from h]
  by_cases ht : measureMutualInfo (μ ⊗ₘ J.fst) = ⊤
  · simp [ht]
  rw [or_iff_right ht]
  simpa only [add_zero] using (ENNReal.add_right_inj ht (c := 0)
    (b := measureCondMutualInfo (P.map u) (condDistrib (fun p => (v p, p.1)) u P)))

/-- A fixed prior can only detect the need for a common reverse kernel
almost everywhere. Infinite output information gives equality automatically. -/
theorem measureMutualInfo_statistic_eq_iff (μ : Measure Θ) [IsProbabilityMeasure μ]
    (P : Kernel Θ X) [IsMarkovKernel P] (K : Kernel X T) [IsMarkovKernel K] :
    measureMutualInfo (μ ⊗ₘ P) = measureMutualInfo (μ ⊗ₘ (K ∘ₖ P)) ↔
      measureMutualInfo (μ ⊗ₘ (K ∘ₖ P)) = ⊤ ∨
        ∃ R : Kernel T X, IsMarkovKernel R ∧
          ∀ᵐ θ ∂μ, (K ∘ₘ P θ) ⊗ₘ R = (P θ ⊗ₘ K).map Prod.swap := by
  let J := P ⊗ₖ K.prodMkLeft Θ
  have hj (θ) : J θ = P θ ⊗ₘ K := by
    unfold J
    rw [Kernel.compProd_apply_eq_compProd_sectR]
    rfl
  have he : measureMutualInfo (μ ⊗ₘ J) = measureMutualInfo (μ ⊗ₘ P) := by
    have hf : J.fst = P := by
      ext θ : 1
      rw [Kernel.fst_apply, hj]
      exact Measure.fst_compProd _ _
    rw [← hf]
    apply (measureMutualInfo_fst_eq_iff μ J).mpr
    refine Or.inr ⟨K, inferInstance, Filter.Eventually.of_forall fun θ => ?_⟩
    rw [hj, Measure.fst_compProd]
  have : IsMarkovKernel (J.map Prod.swap) := Kernel.IsMarkovKernel.map _ measurable_swap
  have hm := measureMutualInfo_fst_eq_iff μ (J.map Prod.swap)
  have hf : (J.map Prod.swap).fst = K ∘ₖ P := by
    ext θ : 1
    change ((J.map Prod.swap) θ).fst = _
    rw [Kernel.map_apply _ measurable_swap, hj, Measure.fst_map_swap, Measure.snd_compProd]
    rfl
  have hswap : measureMutualInfo (μ ⊗ₘ J.map Prod.swap) = measureMutualInfo (μ ⊗ₘ P) := by
    rw [Measure.compProd_map measurable_swap]
    exact (measureMutualInfo_map (μ ⊗ₘ J) MeasurableEmbedding.id
      MeasurableEquiv.prodComm.measurableEmbedding).trans he
  simp only [hswap, hf, Kernel.map_apply _ measurable_swap, hj, Measure.fst_map_swap,
    Measure.snd_compProd] at hm
  simpa only [eq_comm] using hm

end Cslib.Probability
