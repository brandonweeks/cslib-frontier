/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.GaussianConditional
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.Analysis.Calculus.Diagonal
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Tensorization of the Gaussian information derivative

Split one noisy coordinate from the remaining observations. Conditional on
those observations only the selected scalar channel varies. Its posterior
error is the corresponding coordinate error under the full observation.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace Cslib.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {n : ℕ} {t : ℝ}

private theorem std_real : stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_stdGaussian, charFun_gaussianReal]
  simp [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, neg_div]

/-- Joint law of coordinate observations with individual signal-to-noise
parameters and the original input. The observations come first. -/
public noncomputable def gaussianCoordinateJoint (P : Measure E)
    (b : OrthonormalBasis (Fin n) ℝ E) (γ : Fin n → ℝ) : Measure ((Fin n → ℝ) × E) :=
  (P.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
    (fun p => (fun i => √(γ i) * ⟪b i, p.1⟫ + p.2 i, p.1))

public instance (b : OrthonormalBasis (Fin n) ℝ E) (γ : Fin n → ℝ) :
    IsProbabilityMeasure (gaussianCoordinateJoint P b γ) := by
  unfold gaussianCoordinateJoint
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private noncomputable def coords (b : OrthonormalBasis (Fin n) ℝ E) : E ≃ᵐ (Fin n → ℝ) :=
  b.repr.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm

omit [FiniteDimensional ℝ E] in
private theorem coords_apply (b : OrthonormalBasis (Fin n) ℝ E) (x : E) (i : Fin n) :
    coords b x i = ⟪b i, x⟫ := b.repr_apply_apply x i

private theorem diagonal (P : Measure E) [IsProbabilityMeasure P]
    (b : OrthonormalBasis (Fin n) ℝ E) (t : ℝ) :
    gaussianCoordinateJoint P b (fun _ => t) =
      ((P.prod (stdGaussian E)).map (fun p => (√t • p.1 + p.2, p.1))).map
        (Prod.map (coords b) id) := by
  let Z := Measure.pi fun _ : Fin n => gaussianReal 0 1
  have he : (stdGaussian E).map (coords b) = Z := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map
      (coords b).measurable (by fun_prop)]
    have h : coords b ∘ (fun x : Fin n → ℝ => ∑ i, x i • b i) = id := by
      funext x
      erw [Function.comp_apply, b.sum_repr_symm (WithLp.toLp 2 x)]
      exact congrArg (fun v => WithLp.ofLp v) (b.repr.apply_symm_apply _)
    rw [h, Measure.map_id]
  have h := Measure.map_prod_map P (stdGaussian E) measurable_id (coords b).measurable
  rw [Measure.map_id, he] at h
  unfold gaussianCoordinateJoint
  unfold Z at h
  rw [h, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map ((coords b).measurable.prodMap measurable_id) (by fun_prop)]
  congr 1
  funext p
  refine Prod.ext ?_ rfl
  funext i
  simp [coords_apply, inner_add_right, real_inner_smul_right]

private noncomputable def split (j : Fin (n + 1)) :
    (Fin (n + 1) → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).trans MeasurableEquiv.prodComm

private theorem split_noise (j : Fin (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1).map (split j) =
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (stdGaussian ℝ) := by
  have h := (measurePreserving_piFinSuccAbove
    (α := fun _ => ℝ) (fun _ => gaussianReal 0 1) j).map_eq
  rw [std_real, ← Measure.prod_swap, ← h, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

variable (b : OrthonormalBasis (Fin (n + 1)) ℝ E) (γ : Fin (n + 1) → ℝ)
  (j : Fin (n + 1))

/-- All observations other than coordinate `j`, paired with the signal.
The remaining indices are in increasing order. -/
public noncomputable def gaussianOtherJoint (P : Measure E)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E) (γ : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : Measure ((Fin n → ℝ) × E) :=
  (P.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
    (fun p => (fun i => √(γ (j.succAbove i)) * ⟪b (j.succAbove i), p.1⟫ + p.2 i, p.1))

public instance : IsProbabilityMeasure (gaussianOtherJoint P b γ j) := by
  unfold gaussianOtherJoint
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private theorem split_law (P : Measure E) [IsProbabilityMeasure P] (t : ℝ) :
    (gaussianCoordinateJoint P b (Function.update γ j t)).map (Prod.map (split j) id) =
      ((gaussianOtherJoint P b γ j).prod (stdGaussian ℝ)).map
        (fun p => ((p.1.1, √t * ⟪b j, p.1.2⟫ + p.2), p.1.2)) := by
  let Z := Measure.pi fun _ : Fin n => gaussianReal 0 1
  let Y := fun p : E × (Fin n → ℝ) =>
    (fun i => √(γ (j.succAbove i)) * ⟪b (j.succAbove i), p.1⟫ + p.2 i, p.1)
  have h := Measure.map_prod_map (P.prod Z) (stdGaussian ℝ)
    (show Measurable Y by unfold Y; fun_prop) measurable_id
  rw [Measure.map_id] at h
  let W := Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1
  have hw := Measure.map_prod_map P W measurable_id (split j).measurable
  unfold W at hw
  rw [Measure.map_id, split_noise, ← Measure.prodAssoc_prod] at hw
  have e := congrArg (fun μ => (μ : Measure (E × (Fin n → ℝ) × ℝ)).map
    MeasurableEquiv.prodAssoc.symm) hw
  rw [MeasurableEquiv.map_symm_map, Measure.map_map (by fun_prop) (by fun_prop)] at e
  unfold gaussianCoordinateJoint gaussianOtherJoint
  unfold Z Y at h
  rw [h, e, Measure.map_map ((split j).measurable.prodMap measurable_id) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · funext i
    change √(Function.update γ j t (j.succAbove i)) * _ + _ = _
    rw [Function.update_of_ne (Fin.succAbove_ne j i)]
    rfl
  · change √(Function.update γ j t j) * _ + _ = _
    rw [Function.update_self]
    rfl

omit [FiniteDimensional ℝ E] in
private theorem other_snd (P : Measure E) [IsProbabilityMeasure P] :
    (gaussianOtherJoint P b γ j).snd = P := by
  rw [gaussianOtherJoint, Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
  change (P.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map Prod.fst = P
  simp

private theorem split_side (P : Measure E) [IsProbabilityMeasure P] (t : ℝ) :
    let ρ := gaussianOtherJoint P b γ j
    (gaussianCoordinateJoint P b (Function.update γ j t)).map (Prod.map (split j) id) =
      gaussianSideJoint ρ.fst ρ.condKernel (fun x => ⟪b j, x⟫) t := by
  intro ρ
  rw [split_law, gaussianSideJoint_eq_map ρ (by fun_prop)]
  rfl

private theorem split_info (P : Measure E) [IsProbabilityMeasure P] (t : ℝ) :
    let ρ := gaussianOtherJoint P b γ j
    measureMutualInfo (gaussianCoordinateJoint P b (Function.update γ j t)) =
      measureMutualInfo (gaussianSideJoint ρ.fst ρ.condKernel (fun x => ⟪b j, x⟫) t) := by
  intro ρ
  rw [← split_side b γ j P t]
  exact (measureMutualInfo_map _ (split j).measurableEmbedding MeasurableEmbedding.id).symm

private theorem coordinate_error (P : Measure E) [IsProbabilityMeasure P] (t : ℝ) :
    let ρ := gaussianOtherJoint P b γ j
    let K := ρ.condKernel.map (fun x => ⟪b j, x⟫)
    letI : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ (by fun_prop)
    posteriorError ((gaussianCoordinateJoint P b (Function.update γ j t)).map
      (Prod.map id (fun x => ⟪b j, x⟫))) =
    posteriorError ((ρ.fst ⊗ₘ (gaussianChannelJoint K t).swapRight).map
      MeasurableEquiv.prodAssoc.symm) := by
  intro ρ K
  have hK : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ (by fun_prop)
  let g := fun x => ⟪b j, x⟫
  have hg : Measurable g := by unfold g; fun_prop
  let R := gaussianCoordinateJoint P b (Function.update γ j t)
  have : IsProbabilityMeasure (R.map (Prod.map id g)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMap hg).aemeasurable).mpr inferInstance
  have he : (R.map (Prod.map id g)).map (Prod.map (split j) id) =
      (ρ.fst ⊗ₘ (gaussianChannelJoint K t).swapRight).map MeasurableEquiv.prodAssoc.symm := by
    have h := gaussianSideJoint_map_statistic ρ.fst ρ.condKernel hg t
    rw [← h, ← split_side b γ j P t, Measure.map_map ((split j).measurable.prodMap measurable_id)
      (measurable_id.prodMap hg), Measure.map_map (measurable_id.prodMap hg)
        ((split j).measurable.prodMap measurable_id)]
    rfl
  simp only [← he, posteriorError_map_equiv]
  rfl

private theorem diagonal_info (P : Measure E) [IsProbabilityMeasure P] (t : ℝ) :
    measureMutualInfo (gaussianCoordinateJoint P b (fun _ => t)) =
      measureMutualInfo ((P.prod (stdGaussian E)).map
        (fun p => (p.1, √t • p.1 + p.2))) := by
  let Q := (P.prod (stdGaussian E)).map (fun p => (√t • p.1 + p.2, p.1))
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [diagonal]
  erw [measureMutualInfo_map Q (coords b).measurableEmbedding MeasurableEmbedding.id,
    ← measureMutualInfo_swap Q]
  unfold Q
  rw [Measure.map_map measurable_swap (by fun_prop)]
  rfl

private theorem full_finite (hp : MemLp id 2 P) (ht : 0 < t) :
    measureMutualInfo (gaussianCoordinateJoint P b (fun _ => t)) ≠ ⊤ := by
  rw [diagonal_info]
  erw [measureMutualInfo_smul_add_eq_gaussianShift P (sqrt_pos.mpr ht)]
  exact (measureMutualInfo_gaussianShift hp
    (show 0 < √(2 * π) / √t by positivity)).1

/-- Coordinate derivative at the diagonal in [PolyanskiyWu2025, Remark 3.7, p. 63,
(3.35)]. The other observations retain their original gain. The conditional
information is in nats and the error conditions on all observations. -/
public theorem hasDerivAt_gaussianCoordinateJoint (hp : MemLp id 2 P) (ht : 0 < t) :
    let ρ := gaussianOtherJoint P b (fun _ => t) j
    let K := ρ.condKernel.map (fun x => ⟪b j, x⟫)
    let I := fun r => (measureMutualInfo
      (gaussianCoordinateJoint P b (Function.update (fun _ => t) j r))).toReal
    let C := fun r => (measureCondMutualInfo ρ.fst (gaussianChannelJoint K r)).toReal
    HasDerivAt I (deriv C t) t ∧
      deriv C t = 1 / 2 * posteriorError ((gaussianCoordinateJoint P b (fun _ => t)).map
        (Prod.map id (fun x => ⟪b j, x⟫))) := by
  intro ρ K I C
  let g := fun x => ⟪b j, x⟫
  have hg : Measurable g := by unfold g; fun_prop
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hg
  have hm : MemLp g 2 (ρ.condKernel ∘ₘ ρ.fst) := by
    rw [← Measure.snd_compProd, ρ.disintegrate ρ.condKernel, other_snd]
    exact hp.const_inner (b j)
  have he : Function.update (fun _ => t) j t = fun _ => t := Function.update_eq_self j _
  have hfin : measureMutualInfo (ρ.fst ⊗ₘ ρ.condKernel) ≠ ⊤ := by
    have h := split_info b (fun _ => t) j P t
    dsimp only at h
    erw [he, measureMutualInfo_gaussianSideJoint _ _ hg] at h
    exact ne_top_of_le_ne_top (full_finite b hp ht) (le_self_add.trans_eq h.symm)
  constructor
  · apply (hasDerivAt_measureMutualInfo_gaussianSideJoint hg hm hfin ht).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun r => congrArg ENNReal.toReal
      (split_info b (fun _ => t) j P r)
  have hi : MemLp id 2 (K ∘ₘ ρ.fst) := by
    unfold K
    rw [← Measure.map_comp _ _ hg]
    exact (memLp_map_measure_iff (by fun_prop) hg.aemeasurable).mpr hm
  have h := coordinate_error b (fun _ => t) j P t
  simp only [he] at h
  exact (deriv_measureCondMutualInfo_eq_posteriorError hi ht).trans
    (congrArg (fun z => 1 / 2 * z) h.symm)

/-- Tensorization of I-MMSE [PolyanskiyWu2025, Remark 3.7, p. 63]. The scalar
channel identities give the coordinate derivatives. Separate concavity controls
moving secants and justifies summing them to obtain the vector derivative. -/
public theorem hasDerivAt_gaussianChannelInfo_of_scalar (hp : MemLp id 2 P) (ht : 0 < t) :
    let D := ∑ j : Fin (n + 1), deriv (fun r => (measureMutualInfo
      (gaussianCoordinateJoint P b (Function.update (fun _ => t) j r))).toReal) t
    HasDerivAt (gaussianChannelInfo P) D t ∧
      D = 1 / 2 * posteriorError ((P.prod (stdGaussian E)).map
        (fun p => (√t • p.1 + p.2, p.1))) := by
  intro D
  let F := fun x => (measureMutualInfo (gaussianCoordinateJoint P b x)).toReal
  have hs (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
      let f := fun y => F (Function.update x i y)
      ConcaveOn ℝ (Set.Ioi 0) f ∧ ∀ r, 0 < r → DifferentiableAt ℝ f r := by
    let ρ := gaussianOtherJoint P b x i
    have hi : MemLp (fun z => ⟪b i, z⟫) 2 (ρ.condKernel ∘ₘ ρ.fst) := by
      rw [← Measure.snd_compProd, ρ.disintegrate ρ.condKernel, other_snd]
      exact hp.const_inner (b i)
    unfold F
    simp_rw [split_info b x i P]
    exact gaussianSideJoint_slice (by fun_prop) hi
  constructor
  · have h := Cslib.ForMathlib.hasDerivAt_diagonal_of_concaveOn (F := F)
      (show Set.Ioi (0 : ℝ) ∈ nhds t from lt_mem_nhds ht)
      (fun x i => (hs x i).1) (fun x i => (hs x i).2 t ht)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r =>
      congrArg ENNReal.toReal (diagonal_info b P r).symm)
  let Q := (P.prod (stdGaussian E)).map (fun p => (√t • p.1 + p.2, p.1))
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let R := gaussianCoordinateJoint P b (fun _ => t)
  have he : R.snd = P := by
    unfold R gaussianCoordinateJoint
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
    change (P.prod (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1)).map Prod.fst = P
    simp
  have hr : posteriorError R = posteriorError Q := by
    unfold R
    simp only [diagonal]
    exact posteriorError_map_equiv Q (coords b)
  have hi : MemLp id 2 R.snd := he.symm ▸ hp
  unfold D
  rw [← hr,
    posteriorError_eq_sum R hi b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hd, hh⟩ := hasDerivAt_gaussianCoordinateJoint b i hp ht
  exact hd.deriv.trans hh

end Cslib.Probability
