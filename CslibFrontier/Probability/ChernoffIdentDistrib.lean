/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Basic

/-!
# The Chernoff bound for sums of i.i.d. random variables

For independent real random variables `X₁, …, Xₙ` with a common law `X` and any `z ∈ (0, 1]`,
`Prob {X₁ + ⋯ + Xₙ ≤ θ n} ≤ (z ^ (-θ) · E[z ^ X])ⁿ` [Roth2006], Proposition 4.20 (p. 139). The
variables are indexed by a finite set `s` of an arbitrary index type. Roth writes the bound with
`α_θ = inf_{z ∈ (0, 1]} z ^ (-θ) E[z ^ X]`; since it holds for every `z`, it holds for the
infimum. The proof is Mathlib's Chernoff bound
`ProbabilityTheory.measure_le_le_exp_mul_mgf` at `t = log z ≤ 0`, with the moment generating
function of the sum factoring under independence.

## Main results

* `Cslib.Probability.measureReal_sum_le_le_rpow_mul_integral`: the Chernoff bound of
  [Roth2006], Proposition 4.20.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Notes on Chapter 4][Roth2006]
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Real Finset

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The Chernoff bound for i.i.d. sums** [Roth2006], Proposition 4.20 (p. 139). Let `X i`,
`i ∈ s`, be independent with the common law of `Y`, and let `z ^ Y` be integrable for some
`z ∈ (0, 1]`. Then `Prob {∑_{i ∈ s} X i ≤ θ |s|} ≤ (z ^ (-θ) E[z ^ Y]) ^ |s|`. Roth's `α_θ` is
the infimum of `z ^ (-θ) E[z ^ X]` over `z ∈ (0, 1]`; a `z` without the integrability contributes
`∞` to his infimum. -/
theorem measureReal_sum_le_le_rpow_mul_integral {ι : Type*} {X : ι → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (s : Finset ι)
    (hid : ∀ i ∈ s, IdentDistrib (X i) Y μ μ) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1)
    (hint : Integrable (fun ω => z ^ Y ω) μ) (θ : ℝ) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ θ * #s} ≤ (z ^ (-θ) * μ[fun ω => z ^ Y ω]) ^ #s := by
  have := hind.isProbabilityMeasure
  set t := log z
  have ht : t ≤ 0 := log_nonpos hz0.le hz1
  have hpow (x : ℝ) : z ^ x = exp (t * x) := rpow_def_of_pos hz0 x
  have hexp : Measurable fun x : ℝ => exp (t * x) := by fun_prop
  have hint' (i : ι) (hi : i ∈ s) : Integrable (fun ω => exp (t * X i ω)) μ :=
    ((hid i hi).comp hexp).integrable_iff.2 (by simpa only [hpow, Function.comp_def] using hint)
  have hsum := measure_le_le_exp_mul_mgf (X := ∑ i ∈ s, X i) (θ * #s) ht
    (hind.integrable_exp_mul_sum hX hint')
  rw [hind.mgf_sum hX, prod_congr rfl fun i hi =>
    (show mgf (X i) μ t = mgf Y μ t from ((hid i hi).comp hexp).integral_eq), prod_const] at hsum
  simp only [Finset.sum_apply] at hsum
  refine hsum.trans_eq ?_
  rw [mul_pow, hpow, ← exp_natCast_mul]
  congr 1
  · ring_nf
  · simp only [mgf, hpow]

end Cslib.Probability
