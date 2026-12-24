/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.WhiteNoise
public import CslibFrontier.Init
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Decision.BayesEstimator
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import Mathlib.Probability.Decision.Risk.Basic
import Mathlib.Probability.Decision.Risk.Countable

/-!
# Detecting signals in Gaussian noise

A transmitter sends one of finitely many vectors, and the receiver sees it in Gaussian noise. This
file proves which receiver guesses the message with the smallest error probability, and bounds this
probability in terms of the distances between the vectors. The same bounds hold for a receiver of
waveforms in white noise that compares their correlations with the signals.

An error probability is an average risk in the sense of Mathlib, for the loss `errorLoss` that is
one for a wrong guess. So the smallest error probability is a `ProbabilityTheory.bayesRisk`, over
all decoders, including randomized ones.

The bounds use the standard normal distribution function `Φ`. The source uses the Gaussian tail
probability `Q x = 1 - Φ x`, which is `Φ (-x)`. For two messages that are equally likely and whose
vectors are at distance `d` in noise of standard deviation `σ`, the error probability is
`Φ (-d / (2 σ))`. For more messages, each pair gives a lower bound of this form, and the sum over
the pairs is an upper bound.

## Main definitions

* `Cslib.Probability.errorLoss`: the loss of a wrong guess.
* `Cslib.Probability.gaussianObservation`: the observation of a vector in Gaussian noise.
* `Cslib.Probability.gaussianScore`, `Cslib.Probability.correlationScore`: the scores of a message
  for an observed vector and for a received waveform.

## Main results

* `Cslib.Probability.isBayesEstimator_of_mul_le`: the most likely message is the best guess, for any
  observation with densities.
* `Cslib.Probability.isBayesEstimator_gaussianObservation`,
  `Cslib.Probability.isBayesEstimator_of_norm_sub_le`: the best decoders in Gaussian noise, for any
  prior probabilities and for equally likely messages.
* `Cslib.Probability.bayesRisk_gaussianObservation_le`,
  `Cslib.Probability.le_bayesRisk_gaussianObservation`: the union bound and a lower bound for the
  smallest error probability.
* `Cslib.Probability.bayesRisk_gaussianObservation_bool`: the smallest error probability for two
  equally likely messages.
* `Cslib.IsWhiteNoise.correlationScore_error_bounds`: the bounds for the correlation receiver of a
  waveform in white Gaussian noise.

## Implementation notes

For waveforms, only the error probability of the correlation receiver is bounded. That no other
receiver of the waveform is better needs the sufficiency of the correlations, which is not proved
here.

For a finite joint distribution of message and observation, the optimality of the most likely
message among deterministic decoders is `Cslib.Probability.PMF.errorProb_maxPosteriorGuess_le`.

The optimal decoders here are deterministic and break ties by any measurable choice, as in
Theorem 21.3.1 of the source. The rules of Theorem 21.3.3 and Proposition 21.6.1 of the source break
ties uniformly at random. That these randomized rules are optimal too is not proved here.

## References

* [A. Lapidoth, *A Foundation in Digital Communication*, second edition][Lapidoth2017],
  Section 20.14, Lemma 20.14.1, pp. 428-429 (its content is proved privately, not stated here), and
  (20.98), p. 430; Section 21.3, Theorem 21.3.1, pp. 444-445, and Theorem 21.3.3, p. 446 (the
  optimality of the most likely message, for any observation with densities); Section 21.6,
  Proposition 21.6.1 (i) and (ii), pp. 460-461, and (21.58)-(21.67), pp. 462-464;
  Section 26.5, Theorem 26.5.3, p. 631 (its rule, not its optimality), and Section 26.6, (26.44) and
  (26.48), pp. 633-634.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Cslib.Probability

variable {M 𝓧 Ω : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
  {m𝓧 : MeasurableSpace 𝓧} {mΩ : MeasurableSpace Ω}

/-! ### The most likely message -/

/-- The loss of a guess: one if it is wrong. The average risk is then the error probability. -/
@[expose] noncomputable def errorLoss (m : M) : M → ℝ≥0∞ := ({m}ᶜ : Set M).indicator 1

/-- The average risk for `errorLoss` is the mean over the messages of the error probabilities. -/
theorem avgRisk_errorLoss [Fintype M] (P : Kernel M 𝓧) (κ : Kernel 𝓧 M) (π : Measure M) :
    avgRisk errorLoss P κ π = ∑ m, (∫⁻ y, κ y {m}ᶜ ∂P m) * π {m} := by
  rw [avgRisk_fintype]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : MeasurableSet ({m}ᶜ : Set M) := (measurableSet_singleton m).compl
  rw [errorLoss, lintegral_indicator_one hm, Kernel.comp_apply' _ _ _ hm]

/-- For a decoder without randomness, only the probabilities of the wrong decisions remain. -/
theorem avgRisk_errorLoss_deterministic [Fintype M] (P : Kernel M 𝓧) {g : 𝓧 → M} (hg : Measurable g)
    (π : Measure M) :
    avgRisk errorLoss P (Kernel.deterministic g hg) π = ∑ m, P m {y | g y ≠ m} * π {m} := by
  rw [avgRisk_errorLoss]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : MeasurableSet ({m}ᶜ : Set M) := (measurableSet_singleton m).compl
  congr 1
  rw [show {y | g y ≠ m} = g ⁻¹' {m}ᶜ from rfl, ← lintegral_indicator_one (hg hm)]
  refine lintegral_congr fun y => ?_
  rw [Kernel.deterministic_apply' _ _ hm]
  rfl

private theorem sum_wrong_le [Fintype M] [DecidableEq M] (κ : Measure M)
    [IsProbabilityMeasure κ] {w : M → ℝ≥0∞} {k : M} (hk : ∀ m, w m ≤ w k) :
    ∑ m, w m * (if k = m then 0 else 1) ≤ ∑ m, w m * κ {m}ᶜ := by
  have hc : κ {k}ᶜ = ∑ m ∈ Finset.univ.erase k, κ {m} := by
    rw [sum_measure_singleton]
    congr 1
    ext m
    simp
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
    ← Finset.sum_erase_add _ (fun m => w m * κ {m}ᶜ) (Finset.mem_univ k), hc,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [ite_true, mul_zero, add_zero]
  refine Finset.sum_le_sum fun m hm => ?_
  have h : κ {m}ᶜ + κ {m} = 1 := by
    rw [add_comm, measure_add_measure_compl (measurableSet_singleton m), measure_univ]
  rw [ite_eq_right (Finset.ne_of_mem_erase hm).symm, ← h, mul_add]
  gcongr
  exact hk m

/-- **The most likely message is the best guess.** Let the observation have the density `f m` when
the message is `m`. A decoder that always picks a message with the largest product of prior
probability and density has the smallest error probability, also among randomized decoders. The
decoder is deterministic; ties are broken by any measurable choice. -/
theorem isBayesEstimator_of_mul_le [Finite M] {P : Kernel M 𝓧} {π : Measure M}
    {ν : Measure 𝓧} {f : M → 𝓧 → ℝ≥0∞} (hf : ∀ m, Measurable (f m))
    (hP : ∀ m, P m = ν.withDensity (f m)) {g : 𝓧 → M} (hg : Measurable g)
    (h : ∀ᵐ y ∂ν, ∀ m, π {m} * f m y ≤ π {g y} * f (g y) y) :
    IsBayesEstimator errorLoss P (Kernel.deterministic g hg) π := by
  classical
  have := Fintype.ofFinite M
  refine le_antisymm (le_iInf₂ fun κ _ => ?_) (bayesRisk_le_avgRisk _ _ _ _)
  have key (κ : Kernel 𝓧 M) : avgRisk errorLoss P κ π =
      ∫⁻ y, ∑ m, π {m} * f m y * κ y {m}ᶜ ∂ν := by
    have hκ (m : M) : Measurable fun y => κ y {m}ᶜ :=
      κ.measurable_coe (measurableSet_singleton m).compl
    rw [avgRisk_errorLoss, lintegral_finsetSum (f := fun m y => π {m} * f m y * κ y {m}ᶜ) _
      fun m _ => ((hf m).const_mul _).mul (hκ m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hP, lintegral_withDensity_eq_lintegral_mul _ (hf m) (hκ m), mul_comm,
      ← lintegral_const_mul _ ((hf m).mul (hκ m))]
    simp only [Pi.mul_apply, mul_assoc]
  rw [key, key]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with y hy
  refine le_trans (Finset.sum_le_sum fun m _ => ?_)
    (sum_wrong_le (κ y) hy)
  rw [Kernel.deterministic_apply' _ _ (measurableSet_singleton m).compl]
  by_cases hm : g y = m
  · simp [hm]
  · rw [ite_eq_right hm, indicator_of_mem (by simpa using hm)]

omit [MeasurableSingletonClass M] in
private theorem exists_measurable_argmax [Finite M] [Nonempty M] {f : M → 𝓧 → ℝ}
    (hf : ∀ m, Measurable (f m)) :
    ∃ g : 𝓧 → M, Measurable g ∧ ∀ y m, f m y ≤ f (g y) y := by
  classical
  have := Fintype.ofFinite M
  let e := Fintype.equivFin M
  have hp (y : 𝓧) : ∃ n, ∃ m, (e m : ℕ) = n ∧ ∀ k, f k y ≤ f m y :=
    let ⟨m, hm⟩ := Finite.exists_max fun m => f m y
    ⟨_, m, rfl, hm⟩
  have hs (y : 𝓧) := Nat.find_spec (hp y)
  refine ⟨fun y => (hs y).choose, ?_, fun y => (hs y).choose_spec.2⟩
  have hN : Measurable fun y => Nat.find (hp y) := by
    refine measurable_find hp fun n => ?_
    simp only [ofPred_exists, ofPred_and, ofPred_forall]
    exact .iUnion fun m => (MeasurableSet.const _).inter (.iInter fun k =>
      measurableSet_le (hf k) (hf m))
  refine measurable_to_countable' fun m => ?_
  convert hN (measurableSet_singleton (e m : ℕ)) using 1
  ext y
  have h := (hs y).choose_spec.1
  exact ⟨fun hy => h.symm.trans (congrArg (fun m => (e m : ℕ)) hy),
    fun hy => e.injective (Fin.ext (h.trans hy))⟩

/-! ### Error probabilities from the differences of the scores -/

/-- The standard normal distribution function. -/
local notation "Φ" => cdf (gaussianReal 0 1)

private theorem gaussianReal_real_Ici {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    (gaussianReal (a - δ ^ 2 / 2) (δ ^ 2).toNNReal).real (Ici 0) = Φ (a / δ - δ / 2) ∧
    (gaussianReal (a - δ ^ 2 / 2) (δ ^ 2).toNNReal).real (Ioi 0) = Φ (a / δ - δ / 2) := by
  have hv : (δ ^ 2).toNNReal ≠ 0 := by simpa using hδ.ne'
  have := nullSingletonClass_gaussianReal (μ := a - δ ^ 2 / 2) hv
  have h : (gaussianReal (a - δ ^ 2 / 2) (δ ^ 2).toNNReal).real (Ici 0) = Φ (a / δ - δ / 2) := by
    have hm : gaussianReal (a - δ ^ 2 / 2) (δ ^ 2).toNNReal =
        (gaussianReal 0 1).map fun x => a - δ ^ 2 / 2 - δ * x := by
      have : (fun x : ℝ => a - δ ^ 2 / 2 - δ * x) =
          (fun x => a - δ ^ 2 / 2 + x) ∘ fun x => (-δ) * x := by ext x; simp; ring
      rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        gaussianReal_map_const_add]
      congr 1
      · ring
      · ext; simp [Real.coe_toNNReal _ (sq_nonneg δ)]
    rw [hm, map_measureReal_apply (by fun_prop) measurableSet_Ici, cdf_eq_real]
    congr 1
    ext x
    simp only [mem_preimage, mem_Ici, mem_Iic, sub_nonneg]
    rw [show a / δ - δ / 2 = (a - δ ^ 2 / 2) / δ by field_simp, le_div_iff₀ hδ, mul_comm]
  exact ⟨h, by rw [← h]; exact measureReal_congr Ioi_ae_eq_Ici⟩

omit [MeasurableSpace M] [MeasurableSingletonClass M] in
/-- **Error bounds for a decoder that compares scores.** Let the message be `m`, and let the decoder
pick a message with the largest score `Z`. For every other message `k` let the difference
`Z k - Z m` have the normal law of mean `a k - (δ k)² / 2` and variance `(δ k)²`. Then every other
message gives a lower bound for the error probability, and their sum is an upper bound. -/
private theorem measureReal_error_bounds [Fintype M] [DecidableEq M] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {Z : M → Ω → ℝ} {g : Ω → M} (hg : ∀ ω k, Z k ω ≤ Z (g ω) ω) {m : M} {a δ : M → ℝ}
    (hδ : ∀ k ≠ m, 0 < δ k)
    (hZ : ∀ k ≠ m, HasLaw (fun ω => Z k ω - Z m ω)
      (gaussianReal (a k - δ k ^ 2 / 2) (δ k ^ 2).toNNReal) P) :
    (∀ k ≠ m, Φ (a k / δ k - δ k / 2) ≤ P.real {ω | g ω ≠ m}) ∧
      P.real {ω | g ω ≠ m} ≤ ∑ k ∈ Finset.univ.erase m, Φ (a k / δ k - δ k / 2) := by
  constructor
  · intro k hk
    rw [← (gaussianReal_real_Ici (hδ k hk) (a k)).2, ← (hZ k hk).map_eq,
      map_measureReal_apply_of_aemeasurable (hZ k hk).aemeasurable measurableSet_Ioi]
    refine measureReal_mono fun ω hω h => ?_
    have := hg ω k
    rw [h] at this
    exact absurd (mem_Ioi.1 hω) (by simpa using this)
  · have hsub : {ω | g ω ≠ m} ⊆ ⋃ k ∈ Finset.univ.erase m, {ω | 0 ≤ Z k ω - Z m ω} := by
      intro ω hω
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, mem_iUnion, exists_prop]
      exact ⟨g ω, hω, sub_nonneg.2 (hg ω m)⟩
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans_eq ?_)
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.ne_of_mem_erase hk
    rw [← (gaussianReal_real_Ici (hδ k hk) (a k)).1, ← (hZ k hk).map_eq,
      map_measureReal_apply_of_aemeasurable (hZ k hk).aemeasurable measurableSet_Ici]
    rfl

/-! ### Vectors in Gaussian noise -/

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : M → E} {σ : ℝ} {π : Measure M}

/-- The observation of the vector `s m` in Gaussian noise. The noise has independent components of
standard deviation `|σ|` in every orthonormal basis. -/
@[expose] noncomputable def gaussianObservation [Countable M] (s : M → E) (σ : ℝ) : Kernel M E :=
  Kernel.ofFunOfCountable fun m => (stdGaussian E).map fun z => s m + σ • z

omit [BorelSpace E] in
private theorem gaussianObservation_apply [Countable M] (s : M → E) (σ : ℝ) (m : M) :
    gaussianObservation s σ m = (stdGaussian E).map fun z => s m + σ • z := rfl

instance [Countable M] : IsMarkovKernel (gaussianObservation s σ) :=
  ⟨fun m => by
    rw [gaussianObservation_apply]
    infer_instance⟩

/-- The score of the message `m` for the observation `y`: the logarithm of its prior probability,
minus the squared distance between `y` and `s m` over twice the variance of the noise. A message of
prior probability zero has the logarithm `0`, by the convention of `Real.log`. -/
@[expose] noncomputable def gaussianScore (π : Measure M) (s : M → E) (σ : ℝ) (m : M) (y : E) : ℝ :=
  Real.log (π.real {m}) - ‖y - s m‖ ^ 2 / (2 * σ ^ 2)

private theorem gaussianObservation_eq_withDensity [Finite M] (hσ : 0 < σ) (m : M) :
    gaussianObservation s σ m = volume.withDensity fun y =>
      ENNReal.ofReal (Real.exp (-(‖y - s m‖ ^ 2 / (2 * σ ^ 2))) *
        ((σ * √(2 * Real.pi)) ^ Module.finrank ℝ E)⁻¹) := by
  have hc : 0 < σ * √(2 * Real.pi) := by positivity
  have h₀ : (stdGaussian E).map (fun z => σ • z) = volume.withDensity fun x =>
      ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2 / (2 * σ ^ 2))) *
        ((σ * √(2 * Real.pi)) ^ Module.finrank ℝ E)⁻¹) := by
    have h := ProbabilityTheory.gaussianWeight_withDensity_eq_map_stdGaussian (E := E) _ hc
    rw [mul_div_cancel_right₀ _ (by positivity)] at h
    rw [← h]
    congr 1 with x
    rw [gaussianWeight, mul_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv (Real.exp _)]
    congr 3
    field_simp
  have h₁ : (fun z => s m + σ • z) = (fun x => s m + x) ∘ fun z : E => σ • z := rfl
  rw [gaussianObservation_apply, h₁, ← Measure.map_map (by fun_prop) (by fun_prop), h₀]
  ext A hA
  have hA' : MeasurableSet ((fun x => s m + x) ⁻¹' A) := measurable_const_add _ hA
  rw [Measure.map_apply (by fun_prop) hA, withDensity_apply _ hA', withDensity_apply _ hA,
    ← lintegral_indicator hA', ← lintegral_indicator hA]
  refine Eq.trans (lintegral_congr fun x => ?_) (lintegral_add_left_eq_self _ (s m))
  by_cases hx : s m + x ∈ A
  · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ _ ⁻¹' A from hx), add_sub_cancel_left]
  · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ _ ⁻¹' A from hx)]

private theorem hasLaw_score_sub [Finite M] (hσ : 0 < σ) {k m : M} :
    HasLaw (fun y => gaussianScore π s σ k y - gaussianScore π s σ m y)
      (gaussianReal (Real.log (π.real {k}) - Real.log (π.real {m}) - (‖s k - s m‖ / σ) ^ 2 / 2)
        ((‖s k - s m‖ / σ) ^ 2).toNNReal) (gaussianObservation s σ m) := by
  have hm (k : M) : Measurable (gaussianScore π s σ k) := by unfold gaussianScore; fun_prop
  refine ⟨((hm k).sub (hm m)).aemeasurable, ?_⟩
  have hd : Measurable fun y => gaussianScore π s σ k y - gaussianScore π s σ m y :=
    (hm k).sub (hm m)
  rw [gaussianObservation_apply, Measure.map_map hd (by fun_prop)]
  set c := Real.log (π.real {k}) - Real.log (π.real {m}) - (‖s k - s m‖ / σ) ^ 2 / 2
  have h : (fun y => gaussianScore π s σ k y - gaussianScore π s σ m y) ∘ (fun z => s m + σ • z) =
      (fun x => c + x) ∘ fun z => ⟪σ⁻¹ • (s k - s m), z⟫ := by
    ext z
    have h₁ : ‖s m + σ • z - s k‖ ^ 2 =
        ‖s k - s m‖ ^ 2 - 2 * (σ * ⟪s k - s m, z⟫) + ‖σ • z‖ ^ 2 := by
      rw [show s m + σ • z - s k = σ • z - (s k - s m) by abel, norm_sub_sq_real,
        real_inner_smul_left, real_inner_comm]
      ring
    simp only [Function.comp_apply, gaussianScore, h₁, add_sub_cancel_left, real_inner_smul_left, c]
    field_simp
    ring
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    ProbabilityTheory.stdGaussian_map_inner, gaussianReal_map_const_add, zero_add]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_pow, coe_nnNorm, norm_smul, norm_inv,
    Real.norm_of_nonneg hσ.le, inv_mul_eq_div]

private theorem gaussianObservation_abs [Countable M] (s : M → E) (σ : ℝ) :
    gaussianObservation s |σ| = gaussianObservation s σ := by
  rcases abs_choice σ with h | h <;> rw [h]
  ext1 m
  have hn : (stdGaussian E).map (fun z => -z) = stdGaussian E :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  rw [gaussianObservation_apply, gaussianObservation_apply]
  conv_rhs => rw [← hn, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1 with z
  simp

private theorem isFiniteMeasure_of_pos [Finite M] (hπ : ∀ m, 0 < π.real {m}) :
    IsFiniteMeasure π := ⟨by
  have := Fintype.ofFinite M
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  exact ENNReal.sum_lt_top.2 fun m _ => (ENNReal.toReal_pos_iff.1 (hπ m)).2⟩

/-- **Optimal detection in Gaussian noise.** A decoder that always picks a message with the largest
score has the smallest error probability, also among randomized decoders. If all messages are
equally likely, this is a message whose vector is nearest to the observation. The decoder is
deterministic and breaks ties by any measurable choice, not uniformly at random as in the source. -/
theorem isBayesEstimator_gaussianObservation [Finite M] (hπ : ∀ m, 0 < π.real {m})
    (hσ : σ ≠ 0) {g : E → M} (hg : Measurable g)
    (h : ∀ y k, gaussianScore π s σ k y ≤ gaussianScore π s σ (g y) y) :
    IsBayesEstimator errorLoss (gaussianObservation s σ) (Kernel.deterministic g hg) π := by
  have := isFiniteMeasure_of_pos hπ
  rw [← gaussianObservation_abs]
  refine isBayesEstimator_of_mul_le (fun m => by fun_prop)
    (gaussianObservation_eq_withDensity (abs_pos.2 hσ)) hg (.of_forall fun y m => ?_)
  have hexp (k : M) : π {k} * ENNReal.ofReal (Real.exp (-(‖y - s k‖ ^ 2 / (2 * σ ^ 2))) *
      ((|σ| * √(2 * Real.pi)) ^ Module.finrank ℝ E)⁻¹) =
      ENNReal.ofReal (Real.exp (gaussianScore π s σ k y) *
        ((|σ| * √(2 * Real.pi)) ^ Module.finrank ℝ E)⁻¹) := by
    rw [gaussianScore, sub_eq_add_neg (Real.log _), Real.exp_add, Real.exp_log (hπ k), mul_assoc,
      ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  simp only [sq_abs]
  rw [hexp, hexp]
  gcongr
  exact h y m

/-- **The nearest vector is the best guess.** If all messages are equally likely, then a decoder
that always picks a message whose vector is nearest to the observation has the smallest error
probability. This decoder does not depend on the variance of the noise, which may be zero. It is
deterministic and breaks ties by any measurable choice, not uniformly at random as in the source. -/
theorem isBayesEstimator_of_norm_sub_le [Finite M] (hπ : ∀ m k, π {m} = π {k}) {g : E → M}
    (hg : Measurable g) (h : ∀ y k, ‖y - s (g y)‖ ≤ ‖y - s k‖) :
    IsBayesEstimator errorLoss (gaussianObservation s σ) (Kernel.deterministic g hg) π := by
  classical
  rcases eq_or_ne σ 0 with rfl | hσ
  · refine isBayesEstimator_of_mul_le (ν := Measure.count)
      (f := fun m => ({s m} : Set E).indicator 1)
      (fun m => measurable_one.indicator (measurableSet_singleton _)) (fun m => ?_) hg
      (.of_forall fun y m => ?_)
    · rw [gaussianObservation_apply, withDensity_indicator_one (measurableSet_singleton _),
        Measure.restrict_singleton]
      simp
    · rw [hπ m (g y)]
      refine mul_le_mul' le_rfl ?_
      by_cases hy : y = s m
      · have h₀ := h y m
        rw [hy, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero, ← hy] at h₀
        rw [indicator_of_mem (mem_singleton_iff.2 h₀)]
        exact indicator_le_self _ _ _
      · simp [hy]
  · rw [← gaussianObservation_abs]
    refine isBayesEstimator_of_mul_le (fun m => by fun_prop)
      (gaussianObservation_eq_withDensity (abs_pos.2 hσ)) hg (.of_forall fun y m => ?_)
    rw [hπ m (g y)]
    gcongr
    exact h y m

/-- **Error bounds in Gaussian noise.** For the decoder that picks a message with the largest score,
let `δ` be the distance between the vectors of two messages over the standard deviation of the
noise. If `m` was sent, then `Φ ((log π k - log π m) / δ - δ / 2)` is a lower bound for the error
probability for every other message `k`, and the sum over `k` is an upper bound. The decoder need
not be measurable; the probability is then an outer measure. A message of prior probability zero has
the logarithm `0` in the scores and in the bounds, by the convention of `Real.log`. -/
theorem gaussianObservation_error_bounds [Fintype M] [DecidableEq M]
    (hs : Function.Injective s) (hσ : 0 < σ) {g : E → M}
    (h : ∀ y k, gaussianScore π s σ k y ≤ gaussianScore π s σ (g y) y) (m : M) :
    (∀ k ≠ m, Φ ((Real.log (π.real {k}) - Real.log (π.real {m})) / (‖s k - s m‖ / σ) -
        ‖s k - s m‖ / σ / 2) ≤ (gaussianObservation s σ m).real {y | g y ≠ m}) ∧
      (gaussianObservation s σ m).real {y | g y ≠ m} ≤ ∑ k ∈ Finset.univ.erase m,
        Φ ((Real.log (π.real {k}) - Real.log (π.real {m})) / (‖s k - s m‖ / σ) -
          ‖s k - s m‖ / σ / 2) :=
  measureReal_error_bounds (Z := gaussianScore π s σ) h
    (fun _ hk => div_pos (norm_pos_iff.2 (sub_ne_zero.2 (hs.ne hk))) hσ)
    fun _ _ => hasLaw_score_sub hσ

/-- The smallest error probability is the one of any decoder that maximizes the score. -/
private theorem exists_bayesRisk_eq [Fintype M] [Nonempty M] (hπ : ∀ m, 0 < π.real {m})
    (hσ : 0 < σ) : ∃ g : E → M, Measurable g ∧
      (∀ y k, gaussianScore π s σ k y ≤ gaussianScore π s σ (g y) y) ∧
      (bayesRisk errorLoss (gaussianObservation s σ) π).toReal =
        ∑ m, π.real {m} * (gaussianObservation s σ m).real {y | g y ≠ m} := by
  have := isFiniteMeasure_of_pos hπ
  obtain ⟨g, hg, h⟩ := exists_measurable_argmax (f := gaussianScore π s σ) fun m => by
    unfold gaussianScore; fun_prop
  refine ⟨g, hg, h, ?_⟩
  rw [← isBayesEstimator_gaussianObservation hπ hσ.ne' hg h, avgRisk_errorLoss_deterministic,
    ENNReal.toReal_sum fun m _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [ENNReal.toReal_mul, mul_comm, measureReal_def]

/-- **The union bound for the smallest error probability** in Gaussian noise. -/
theorem bayesRisk_gaussianObservation_le [Fintype M] [DecidableEq M]
    (hπ : ∀ m, 0 < π.real {m}) (hs : Function.Injective s) (hσ : 0 < σ) :
    (bayesRisk errorLoss (gaussianObservation s σ) π).toReal ≤
      ∑ m, π.real {m} * ∑ k ∈ Finset.univ.erase m,
        Φ ((Real.log (π.real {k}) - Real.log (π.real {m})) / (‖s k - s m‖ / σ) -
          ‖s k - s m‖ / σ / 2) := by
  cases isEmpty_or_nonempty M
  · simp
  obtain ⟨g, -, h, he⟩ := exists_bayesRisk_eq (s := s) hπ hσ
  rw [he]
  gcongr with m
  exact (gaussianObservation_error_bounds hs hσ h m).2

/-- **A lower bound for the smallest error probability** in Gaussian noise. It compares every
message `m` with one other message `r m`. The best choice is the one with the largest term. -/
theorem le_bayesRisk_gaussianObservation [Fintype M]
    (hπ : ∀ m, 0 < π.real {m}) (hs : Function.Injective s) (hσ : 0 < σ) {r : M → M}
    (hr : ∀ m, r m ≠ m) :
    ∑ m, π.real {m} * Φ ((Real.log (π.real {r m}) - Real.log (π.real {m})) /
        (‖s (r m) - s m‖ / σ) - ‖s (r m) - s m‖ / σ / 2) ≤
      (bayesRisk errorLoss (gaussianObservation s σ) π).toReal := by
  classical
  cases isEmpty_or_nonempty M
  · simp
  obtain ⟨g, -, h, he⟩ := exists_bayesRisk_eq (s := s) hπ hσ
  rw [he]
  gcongr with m
  exact (gaussianObservation_error_bounds hs hσ h m).1 _ (hr m)

/-- **Two equally likely messages.** The smallest error probability is `Φ (-d / (2 σ))`, where `d`
is the distance between the two vectors. -/
theorem bayesRisk_gaussianObservation_bool {s : Bool → E} {π : Measure Bool}
    (hπ : ∀ b, π.real {b} = 1 / 2) (hσ : 0 < σ) :
    (bayesRisk errorLoss (gaussianObservation s σ) π).toReal =
      Φ (-(‖s true - s false‖ / (2 * σ))) := by
  have hπ' (b : Bool) : 0 < π.real {b} := by rw [hπ]; norm_num
  by_cases hs : s false = s true
  · obtain ⟨g, hg, -, he⟩ := exists_bayesRisk_eq (s := s) hπ' hσ
    have hP : gaussianObservation s σ false = gaussianObservation s σ true := by
      rw [gaussianObservation_apply, gaussianObservation_apply, hs]
    have hc : {y | g y ≠ false} = {y | g y ≠ true}ᶜ := by ext y; simp
    have hm : MeasurableSet {y | g y ≠ true} := hg (measurableSet_singleton true).compl
    rw [he, Fintype.sum_bool, hπ, hπ, hP, hc, ← mul_add, probReal_add_probReal_compl hm, hs,
      sub_self, norm_zero, zero_div, neg_zero, cdf_gaussianReal_zero_zero one_ne_zero, mul_one,
      one_div]
  have hs' : Function.Injective s := by
    intro a b hab
    cases a <;> cases b <;> simp_all
  have e (x : ℝ) : 0 / (x / σ) - x / σ / 2 = -(x / (2 * σ)) := by
    rw [zero_div, zero_sub, div_div, mul_comm σ]
  refine le_antisymm ((bayesRisk_gaussianObservation_le hπ' hs' hσ).trans_eq ?_)
    (le_of_eq_of_le ?_ (le_bayesRisk_gaussianObservation hπ' hs' hσ (r := not) (by decide)))
  · rw [Fintype.sum_bool, show (Finset.univ.erase true : Finset Bool) = {false} from rfl,
      show (Finset.univ.erase false : Finset Bool) = {true} from rfl]
    simp only [Finset.sum_singleton, hπ, sub_self, e, norm_sub_rev (s false)]
    ring
  · rw [Fintype.sum_bool]
    simp only [Bool.not_true, Bool.not_false, hπ, sub_self, e, norm_sub_rev (s false)]
    ring

end Vector

/-! ### Signals in white noise -/

section WhiteNoise

variable {N : ℝ → Ω → ℝ} {N₀ W : ℝ} {P : Measure Ω} {s : M → ℝ → ℝ} {π : Measure M}

/-- The score of the message `m` for the received waveform `y`: the logarithm of its prior
probability, plus the correlation of `y` with the signal `s m`, corrected by half the energy of the
signal and scaled by `2 / N₀`. A message of prior probability zero has the logarithm `0`, by the
convention of `Real.log`. -/
@[expose] noncomputable def correlationScore (π : Measure M) (s : M → ℝ → ℝ) (N₀ : ℝ) (m : M)
    (y : ℝ → ℝ) : ℝ :=
  Real.log (π.real {m}) + 2 / N₀ * ((∫ t, y t * s m t) - (∫ t, s m t ^ 2) / 2)

omit [MeasurableSingletonClass M] in
/-- **Error bounds in white Gaussian noise.** A receiver picks a message with the largest
correlation score. Let `δ² = 2 ∫ (s k - s m)² / N₀`. If `m` was sent, then
`Φ ((log π k - log π m) / δ - δ / 2)` is a lower bound for the error probability for every other
message `k`, and the sum over `k` is an upper bound. The receiver is deterministic and breaks ties
by any choice, not uniformly at random as in the source. It need not be measurable; the probability
is then an outer measure. A message of prior probability zero has the logarithm `0` in
the scores and in the bounds, by the convention of `Real.log`. -/
theorem _root_.Cslib.IsWhiteNoise.correlationScore_error_bounds [Fintype M] [DecidableEq M]
    (hN : IsWhiteNoise N N₀ W P) (h₀ : 0 < N₀) (hs : ∀ m, IsBandlimited (s m) W)
    {g : (ℝ → ℝ) → M} (hg : ∀ y k, correlationScore π s N₀ k y ≤ correlationScore π s N₀ (g y) y)
    {m : M} (hs' : ∀ k ≠ m, s k ≠ s m) :
    (∀ k ≠ m, Φ ((Real.log (π.real {k}) - Real.log (π.real {m})) /
        √(2 * (∫ t, (s k t - s m t) ^ 2) / N₀) - √(2 * (∫ t, (s k t - s m t) ^ 2) / N₀) / 2) ≤
        P.real {ω | g (fun t => s m t + N t ω) ≠ m}) ∧
      P.real {ω | g (fun t => s m t + N t ω) ≠ m} ≤ ∑ k ∈ Finset.univ.erase m,
        Φ ((Real.log (π.real {k}) - Real.log (π.real {m})) /
          √(2 * (∫ t, (s k t - s m t) ^ 2) / N₀) -
            √(2 * (∫ t, (s k t - s m t) ^ 2) / N₀) / 2) := by
  have := hN.isGaussianProcess.isProbabilityMeasure
  have hpos (k : M) (hk : k ≠ m) : 0 < ∫ t, (s k t - s m t) ^ 2 :=
    ((hs k).sub (hs m)).integral_sq_pos fun h => hs' k hk (sub_eq_zero.1 h)
  let δ (k : M) : ℝ := √(2 * (∫ t, (s k t - s m t) ^ 2) / N₀)
  refine measureReal_error_bounds (δ := δ)
    (Z := fun k ω => correlationScore π s N₀ k fun t => s m t + N t ω)
    (fun ω => hg _) (fun k hk => ?_) fun k hk => ?_
  · have := hpos k hk
    positivity
  set D := ∫ t, (s k t - s m t) ^ 2 with hD
  have hδ₂ : δ k ^ 2 = 2 * D / N₀ := by
    have := hpos k hk
    exact Real.sq_sqrt (by positivity)
  have hd := (hs k).sub (hs m)
  have hlaw : HasLaw (fun ω => Real.log (π.real {k}) - Real.log (π.real {m}) - δ k ^ 2 / 2 +
      2 / N₀ * ∫ t, (s k t - s m t) * N t ω)
      (gaussianReal (Real.log (π.real {k}) - Real.log (π.real {m}) - δ k ^ 2 / 2)
        (δ k ^ 2).toNNReal) P := by
    have h := gaussianReal_const_add (gaussianReal_const_mul (hN.hasLaw_integral hd) (2 / N₀))
      (Real.log (π.real {k}) - Real.log (π.real {m}) - δ k ^ 2 / 2)
    convert h using 2
    · ring
    · have := hpos k hk
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (by positivity),
        hδ₂]
      change _ = (2 / N₀) ^ 2 * (N₀ / 2 * D)
      field_simp
  refine hlaw.congr ?_
  filter_upwards [hN.ae_integrable_mul (hs k).integrable, hN.ae_integrable_mul (hs m).integrable]
    with ω hk' hm'
  have h₁ (j : M) (hj : Integrable fun t => s j t * N t ω) :
      ∫ t, (s m t + N t ω) * s j t = (∫ t, s m t * s j t) + ∫ t, s j t * N t ω := by
    rw [← integral_add ((hs m).integrable_mul (hs j).integrable) hj]
    congr 1 with t
    ring
  have h₂ : ∫ t, (s k t - s m t) * N t ω = (∫ t, s k t * N t ω) - ∫ t, s m t * N t ω := by
    rw [← integral_sub hk' hm']
    simp only [sub_mul]
  have h₃ : D = (∫ t, s k t ^ 2) - 2 * (∫ t, s m t * s k t) + ∫ t, s m t ^ 2 := by
    have hi (i j : M) := (hs i).integrable_mul (hs j).integrable
    simp only [sq]
    rw [← integral_const_mul, ← integral_sub (hi k k) ((hi m k).const_mul 2),
      ← integral_add (f := fun t => s k t * s k t - 2 * (s m t * s k t))
        ((hi k k).sub ((hi m k).const_mul 2)) (hi m m)]
    simp only [hD]
    congr 1 with t
    ring
  simp only [correlationScore, h₁ k hk', h₁ m hm', hδ₂, h₂, h₃, ← sq]
  field_simp
  ring

end WhiteNoise

end Cslib.Probability
