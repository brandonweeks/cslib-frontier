/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Conditional
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Probability.Divergence.Coin

/-!
# Fano bounds from a bound on point masses

Under independent sampling, the probability of a correct guess is bounded
by the largest atom of the target law. Testing agreement against the product
of the marginals gives a lower bound on information even for infinite alphabets.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 3.12 (3.19)
  and Corollary 3.13, pp. 57–58.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal unitInterval

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

private theorem fano_event (p q : I) {m : ℝ} (hq : q.val ≤ m) :
    ENNReal.ofReal (p.val * Real.log m⁻¹ - Real.binEntropy p) ≤
      klDiv (PMF.coin p).toMeasure (PMF.coin q).toMeasure := by
  rw [PMF.klDiv_coin, Real.log_inv]
  split
  · next h =>
    apply ENNReal.ofReal_le_ofReal
    by_cases hi : 0 < q.val ∧ q.val < 1
    · rw [binaryKL_eq_neg_binEntropy_sub hi.1 hi.2]
      have ha := mul_le_mul_of_nonneg_left (Real.log_le_log hi.1 hq) p.property.1
      have hb := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr p.property.2)
        (Real.log_nonpos (sub_nonneg.mpr q.property.2) (sub_le_self _ q.property.1))
      linarith
    obtain rfl := h.resolve_right hi
    rw [binaryKL_self]
    have hor : p.val = 0 ∨ p.val = 1 := by
      have hp : 0 ≤ p.val ∧ p.val ≤ 1 := p.property
      grind
    rcases hor with hp | hp
    · simp [hp]
    · rw [hp] at hq ⊢
      simpa using Real.log_nonneg hq
  · exact le_top

/-- A version of Fano's inequality in nats for arbitrary standard Borel
alphabets. The first coordinate is a guess of the second. Any positive
upper bound on the target's point masses suffices. -/
theorem fano_le_measureMutualInfo (P : Measure (X × X)) [IsProbabilityMeasure P]
    {m : ℝ} (hm : 0 < m) (hx : ∀ x, P.snd.real {x} ≤ m) :
    let e := P.real {z | z.1 ≠ z.2}
    ENNReal.ofReal ((1 - e) * Real.log m⁻¹ - Real.binEntropy e) ≤ measureMutualInfo P := by
  let D : Set (X × X) := {z | z.1 = z.2}
  have hd : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hq : (P.fst.prod P.snd).real D ≤ m := by
    apply ENNReal.toReal_le_of_le_ofReal hm.le
    rw [Measure.prod_apply hd]
    calc
      _ ≤ ∫⁻ _x, ENNReal.ofReal m ∂P.fst := by
        apply lintegral_mono
        intro x
        change P.snd {y | x = y} ≤ _
        rw [show {y | x = y} = {x} by ext; simp [eq_comm]]
        simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          using ENNReal.ofReal_le_ofReal (hx x)
      _ = _ := by simp
  change ENNReal.ofReal ((1 - P.real Dᶜ) * Real.log m⁻¹ - Real.binEntropy (P.real Dᶜ)) ≤ _
  rw [probReal_compl_eq_one_sub hd, sub_sub_cancel, Real.binEntropy_one_sub]
  refine le_trans ?_ (PMF.klDiv_coin_measureReal_le P (P.fst.prod P.snd) hd)
  exact fano_event ⟨P.real D, by simp⟩ ⟨_, by simp⟩ hq

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Ω] [StandardBorelSpace Y] [StandardBorelSpace Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {x g : Ω → X} {y : Ω → Y} {z : Ω → Z}

omit [StandardBorelSpace Ω] [Nonempty X] in
private theorem fano_map (hg : Measurable g) (hx : Measurable x)
    {m : ℝ} (hm : 0 < m) (hb : ∀ a, (P.map x).real {a} ≤ m) :
    let e := P.real {ω | g ω ≠ x ω}
    ENNReal.ofReal ((1 - e) * Real.log m⁻¹ - Real.binEntropy e) ≤
      measureMutualInfo (P.map fun ω => (g ω, x ω)) := by
  have hp := hg.prodMk hx
  have : IsProbabilityMeasure (P.map fun ω => (g ω, x ω)) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have he := fano_le_measureMutualInfo (P.map fun ω => (g ω, x ω)) hm (by
    rw [Measure.snd, Measure.map_map measurable_snd hp]
    exact hb)
  have hd : MeasurableSet {z : X × X | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [map_measureReal_apply hp hd] at he
  exact he

/-- Fano's inequality (3.19) for a randomized guess based on an observation.
The target need not have finite support or finite entropy. -/
theorem fano_of_condIndepFun (hx : Measurable x) (hy : Measurable y) (hg : Measurable g)
    (hind : x ⟂ᵢ[y, hy; P] g)
    {m : ℝ} (hm : 0 < m) (hb : ∀ a, (P.map x).real {a} ≤ m) :
    let e := P.real {ω | g ω ≠ x ω}
    ENNReal.ofReal ((1 - e) * Real.log m⁻¹ - Real.binEntropy e) ≤
      measureMutualInfo (P.map fun ω => (x ω, y ω)) := by
  have h := (measureMutualInfo_dataProcessing hg hy hx hind.symm).1
  rw [← measureMutualInfo_swap (P.map fun ω => (y ω, x ω)),
    Measure.map_map measurable_swap (hy.prodMk hx)] at h
  exact (fano_map hg hx hm hb).trans h

/-- The average error bound (3.20)–(3.21) for a uniform message, a stochastic
encoder, a channel and a stochastic decoder. Multiplying by log alphabet size
keeps the bound meaningful even when channel information is infinite. -/
theorem fano_uniform_message [Fintype X]
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) (hg : Measurable g)
    (h₁ : x ⟂ᵢ[y, hy; P] (fun ω => (z ω, g ω)))
    (h₂ : (fun ω => (x ω, y ω)) ⟂ᵢ[z, hz; P] g)
    (hu : ∀ a, (P.map x).real {a} = (Fintype.card X : ℝ)⁻¹) :
    let e := P.real {ω | g ω ≠ x ω}
    let L := (1 - e) * Real.log (Fintype.card X)
    ENNReal.ofReal (L - Real.log 2) ≤ ENNReal.ofReal (L - Real.binEntropy e) ∧
      ENNReal.ofReal (L - Real.binEntropy e) ≤
        measureMutualInfo (P.map fun ω => (y ω, z ω)) := by
  refine ⟨ENNReal.ofReal_le_ofReal (sub_le_sub_left Real.binEntropy_le_log_two _), ?_⟩
  have h := fano_map hg hx (m := (Fintype.card X : ℝ)⁻¹) (by positivity) (fun a => (hu a).le)
  rw [inv_inv, ← measureMutualInfo_swap, Measure.map_map measurable_swap (hg.prodMk hx)] at h
  exact h.trans (measureMutualInfo_le_middle hx hy hz hg h₁ h₂)

end Cslib.Probability
