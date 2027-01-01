/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import CslibFrontier.Probability.Divergence.Mixture
import CslibFrontier.Probability.Divergence.Product
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.InformationTheory.KullbackLeibler.ChainRule

/-!
# Divergence from product laws

Replacing one factor of the reference law by the corresponding marginal
removes exactly one divergence summand. This argument uses addition only,
including when the divergence is infinite.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 2.16(c), p. 33.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- Splitting off the divergence of the first marginal from a product reference. -/
theorem klDiv_prod_eq_add_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] (P : Measure (α × β)) (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv P (μ.prod ν) = klDiv P.fst μ + klDiv P (P.fst.prod ν) := by
  have : Nonempty β := nonempty_of_isProbabilityMeasure ν
  have h := klDiv_compProd_eq_add P.fst μ P.condKernel (Kernel.const α ν)
  rwa [Measure.disintegrate, Measure.compProd_const, Measure.compProd_const] at h

variable {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
  [∀ i, StandardBorelSpace (α i)]

private theorem klDiv_pi_replace {β : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (β i)]
    [∀ i, StandardBorelSpace (β i)] (P : Measure (∀ i, β i)) [IsProbabilityMeasure P]
    (μ ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)]
    (i : Fin (n + 1)) (hi : ν i = P.map (Function.eval i)) (he : ∀ j, j ≠ i → μ j = ν j) :
    klDiv P (Measure.pi μ) = klDiv (P.map (Function.eval i)) (μ i) + klDiv P (Measure.pi ν) := by
  let e := MeasurableEquiv.piFinSuccAbove β i
  have : IsProbabilityMeasure (P.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hf : (P.map e).fst = P.map (Function.eval i) := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    rfl
  have hr : (fun j => μ (i.succAbove j)) = fun j => ν (i.succAbove j) :=
    funext fun j => he _ (Fin.succAbove_ne _ _)
  rw [← klDiv_map_measurableEmbedding e.measurableEmbedding P (Measure.pi μ),
    ← klDiv_map_measurableEmbedding e.measurableEmbedding P (Measure.pi ν)]
  unfold e
  rw [(measurePreserving_piFinSuccAbove μ i).map_eq,
    (measurePreserving_piFinSuccAbove ν i).map_eq, klDiv_prod_eq_add_fst, hr, hi]
  unfold e at hf
  rw [hf]

/-- The divergence from a product is the total correlation plus the sum of
marginal divergences, even when either term is infinite (2.27). -/
theorem klDiv_pi_eq_add_sum (P : Measure (∀ i, α i)) [IsProbabilityMeasure P]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] :
    klDiv P (Measure.pi μ) = klDiv P (Measure.pi fun i => P.map (Function.eval i)) +
      ∑ i, klDiv (P.map (Function.eval i)) (μ i) := by
  cases n with
  | zero =>
    have he : μ = fun i => P.map (Function.eval i) := funext fun i => Fin.elim0 i
    simp [he]
  | succ n =>
    let M := fun (s : Finset (Fin (n + 1))) (i : Fin (n + 1)) =>
      if i ∈ s then P.map (Function.eval i) else μ i
    have hM (s) : ∀ i, IsProbabilityMeasure (M s i) := by
      intro i
      unfold M
      split
      · exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr
          inferInstance
      · infer_instance
    have h (s) : klDiv P (Measure.pi μ) = klDiv P (Measure.pi (M s)) +
        ∑ i ∈ s, klDiv (P.map (Function.eval i)) (μ i) := by
      induction s using Finset.induction_on with
      | empty => simp [M]
      | @insert i s hi ih =>
        have hstep := klDiv_pi_replace P (M s) (M (insert i s)) i (by simp [M])
          (fun j hj => by simp [M, hj])
        rw [ih, hstep, Finset.sum_insert hi, show M s i = μ i from ite_eq_right hi,
          add_comm (klDiv _ (μ i)), add_assoc]
    simpa [M] using h Finset.univ

/-- Equality in (2.27) requires independence only for a finite marginal sum. -/
theorem klDiv_pi_eq_sum_iff (P : Measure (∀ i, α i)) [IsProbabilityMeasure P]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] :
    klDiv P (Measure.pi μ) = ∑ i, klDiv (P.map (Function.eval i)) (μ i) ↔
      (∑ i, klDiv (P.map (Function.eval i)) (μ i)) = ⊤ ∨
      P = Measure.pi (fun i => P.map (Function.eval i)) := by
  have : ∀ i, IsProbabilityMeasure (P.map (Function.eval i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  rw [klDiv_pi_eq_add_sum]
  by_cases h : (∑ i, klDiv (P.map (Function.eval i)) (μ i)) = ⊤
  · simp [h]
  · rw [or_iff_right h, ← klDiv_eq_zero_iff]
    simpa only [zero_add] using ENNReal.add_left_inj h
      (b := klDiv P (Measure.pi fun i => P.map (Function.eval i))) (c := 0)

/-- Split a dependent tuple into its prefix and final entry, preserving measurability
in both directions. -/
@[expose] def splitLast (α : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (α i)] :
    (∀ i, α i) ≃ᵐ (∀ j : Fin n, α j.castSucc) × α (Fin.last n) where
  toEquiv := (Fin.snocEquiv α).symm.trans (Equiv.prodComm _ _)
  measurable_toFun := (Measurable.of_eval fun j => measurable_pi_apply j.castSucc).prodMk
    (measurable_pi_apply _)
  measurable_invFun := by
    apply Measurable.of_eval
    intro i
    change Measurable fun p : (∀ j : Fin n, α j.castSucc) × α (Fin.last n) =>
      Fin.snoc p.1 p.2 i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact measurable_snd
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply _).comp measurable_fst

/-- Full divergence chain rule (2.26) for arbitrary versions of the conditional
laws of each coordinate given the preceding coordinates. The two factorization
hypotheses express precisely that the kernels disintegrate the prefix laws. -/
theorem klDiv_eq_sum_conditional (P Q : Measure (∀ i, α i))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K L : ∀ i : Fin n, Kernel (∀ j : Fin i.val, α (Fin.castLE i.isLt.le j)) (α i))
    [∀ i, IsMarkovKernel (K i)] [∀ i, IsMarkovKernel (L i)]
    (hK : ∀ i, P.map (fun x => (Fin.take i.val i.isLt.le x, x i)) =
      P.map (Fin.take i.val i.isLt.le) ⊗ₘ K i)
    (hL : ∀ i, Q.map (fun x => (Fin.take i.val i.isLt.le x, x i)) =
      Q.map (Fin.take i.val i.isLt.le) ⊗ₘ L i) :
    klDiv P Q = ∑ i, ∫⁻ x, klDiv (K i x) (L i x) ∂P.map (Fin.take i.val i.isLt.le) := by
  induction n with
  | zero =>
    have he : P = Q := by
      ext s hs
      rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
      · simp [h]
      · have hu : s = Set.univ := Set.eq_univ_of_forall fun y =>
          (show x = y from funext fun i => i.elim0) ▸ hx
        simp [hu]
    simp [he]
  | succ n ih =>
    let g := fun x : ∀ i, α i => fun j : Fin n => x j.castSucc
    have hg : Measurable g := Measurable.of_eval fun j => measurable_pi_apply j.castSucc
    have : IsProbabilityMeasure (P.map g) :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (Q.map g) :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
    have ht (i : Fin n) : Measurable (Fin.take (α := fun j : Fin n => α j.castSucc)
        i.val i.isLt.le) := Measurable.of_eval fun _ => measurable_pi_apply _
    have hs := ih (α := fun j : Fin n => α j.castSucc) (P.map g) (Q.map g)
      (fun i => K i.castSucc) (fun i => L i.castSucc)
      (fun i => by
        rw [Measure.map_map ((ht i).prodMk (measurable_pi_apply i)) hg, Measure.map_map (ht i) hg]
        exact hK i.castSucc)
      (fun i => by
        rw [Measure.map_map ((ht i).prodMk (measurable_pi_apply i)) hg, Measure.map_map (ht i) hg]
        exact hL i.castSucc)
    have hp : P.map (splitLast α) = P.map g ⊗ₘ K (Fin.last n) := hK (Fin.last n)
    have hq : Q.map (splitLast α) = Q.map g ⊗ₘ L (Fin.last n) := hL (Fin.last n)
    rw [← klDiv_map_measurableEmbedding (splitLast α).measurableEmbedding, hp, hq,
      klDiv_compProd_eq_add_lintegral, hs, Fin.sum_univ_castSucc]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_map (ht i) hg]
    rfl

end Cslib.Probability
