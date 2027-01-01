/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Probability.Divergence.MultivariateGaussian
import CslibFrontier.Probability.Divergence.Product
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Mutual information of two Gaussian vectors

Separating the coordinates of a Gaussian vector into two blocks, the product
of the marginals has the same mean and diagonal covariance blocks. The trace
term in Gaussian divergence vanishes.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 49, Example 3.5.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Matrix InformationTheory WithLp
open scoped RealInnerProductSpace ENNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "E" α:max => EuclideanSpace ℝ α

private noncomputable def blocks : E(ι ⊕ κ) ≃ᵐ (E ι × E κ) :=
  let e := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : ι ⊕ κ => ℝ)
  e.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm

variable {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {C : Matrix κ ι ℝ} {D : Matrix κ κ ℝ}
  (m : E(ι ⊕ κ))

private lemma joint_charFun (h : (fromBlocks A B C D).PosSemidef) (x : E ι) (y : E κ) :
    charFun (((multivariateGaussian m (fromBlocks A B C D)).map blocks).map (toLp 2))
        (toLp 2 (x, y)) =
      Complex.exp (((⟪x, (blocks m).1⟫ + ⟪y, (blocks m).2⟫ : ℝ) : ℂ) * Complex.I -
        ((x.ofLp ⬝ᵥ (A *ᵥ x.ofLp + B *ᵥ y.ofLp) +
          y.ofLp ⬝ᵥ (C *ᵥ x.ofLp + D *ᵥ y.ofLp) : ℝ) : ℂ) / 2) := by
  let e := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : ι ⊕ κ => ℝ)
  let t := e.symm (toLp 2 (x, y))
  have ht : e t = toLp 2 (x, y) := e.apply_symm_apply _
  rw [Measure.map_map (show Measurable (toLp 2 : E ι × E κ → _) from
    (MeasurableEquiv.toLp 2 _).measurable) blocks.measurable]
  change charFun (Measure.map e _) _ = _
  have he : ∀ z, ⟪e z, toLp 2 (x, y)⟫ = ⟪z, t⟫ := by
    intro z
    rw [← ht, e.inner_map_map]
  rw [show charFun (Measure.map e (multivariateGaussian m (fromBlocks A B C D)))
      (toLp 2 (x, y)) = charFun (multivariateGaussian m (fromBlocks A B C D)) t by
        rw [charFun_apply, integral_map e.continuous.measurable.aemeasurable (by fun_prop)]
        simp_rw [he]
        rfl, charFun_multivariateGaussian h, ← e.inner_map_map t m, ht, prod_inner_apply,
    show t.ofLp = Sum.elim x.ofLp y.ofLp from rfl,
    fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  rfl

private lemma independent_blocks (h : (fromBlocks A B C D).PosSemidef)
    (hd : (fromBlocks A (0 : Matrix ι κ ℝ) 0 D).PosSemidef) :
    let P := (multivariateGaussian m (fromBlocks A B C D)).map blocks
    P.fst.prod P.snd = (multivariateGaussian m (fromBlocks A 0 0 D)).map blocks := by
  intro P
  symm
  apply charFun_eq_prod_iff.mp
  intro t
  let x := t.ofLp.1
  let y := t.ofLp.2
  have hx : charFun P.fst x = charFun (P.map (toLp 2)) (toLp 2 (x, (0 : E κ))) := by
    simp only [Measure.fst, charFun, ← MeasurableEquiv.coe_toLp, integral_map_equiv,
      prod_inner_apply]
    simp only [MeasurableEquiv.coe_toLp, ofLp_toLp, inner_zero_right, add_zero]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have hy : charFun P.snd y = charFun (P.map (toLp 2)) (toLp 2 ((0 : E ι), y)) := by
    simp only [Measure.snd, charFun, ← MeasurableEquiv.coe_toLp, integral_map_equiv,
      prod_inner_apply]
    simp only [MeasurableEquiv.coe_toLp, ofLp_toLp, inner_zero_right, zero_add]
    rw [integral_map (by fun_prop) (by fun_prop)]
  change charFun _ (toLp 2 (x, y)) = charFun P.fst x * charFun P.snd y
  rw [hx, hy]
  unfold P
  rw [joint_charFun m hd, joint_charFun m h, joint_charFun m h, ← Complex.exp_add]
  simp only [zero_mulVec, add_zero, ofLp_zero, mulVec_zero, zero_dotProduct, zero_add,
    inner_zero_left, Complex.ofReal_add]
  congr 1
  ring

/-- For a joint Gaussian law with nonsingular marginals, the information
in nats is half the log determinant ratio. A singular joint law gives
infinite information. -/
theorem measureMutualInfo_multivariateGaussian (ha : A.PosDef) (hd : D.PosDef)
    (h : (fromBlocks A B C D).PosSemidef) :
    (measureMutualInfo ((multivariateGaussian m (fromBlocks A B C D)).map fun z =>
      (toLp 2 (z.ofLp ∘ Sum.inl), toLp 2 (z.ofLp ∘ Sum.inr))) : EReal) =
      if (fromBlocks A B C D).det = 0 then ⊤ else
        ((Real.log (A.det * D.det / (fromBlocks A B C D).det) / 2 : ℝ) : EReal) := by
  let T := fromBlocks A (0 : Matrix ι κ ℝ) 0 D
  have ht : T.PosSemidef := by
    let := ha.isUnit.invertible
    simpa [T] using (PosDef.fromBlocks₁₁ (0 : Matrix ι κ ℝ) D ha).mpr (by simp [hd.posSemidef])
  have hu : T.det ≠ 0 := by
    rw [show T.det = A.det * D.det from det_fromBlocks_zero₂₁ _ _ _]
    exact mul_ne_zero ha.det_pos.ne' hd.det_pos.ne'
  have hi : T⁻¹ = fromBlocks A⁻¹ 0 0 D⁻¹ := by
    apply Matrix.inv_eq_right_inv
    simp [T, fromBlocks_multiply, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd.det_pos.ne')]
  have hz : (T⁻¹ * fromBlocks A B C D - 1).trace = 0 := by
    rw [hi, fromBlocks_multiply, trace_sub, trace_fromBlocks]
    simp [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.det_pos.ne')]
  change (measureMutualInfo ((multivariateGaussian m (fromBlocks A B C D)).map blocks) :
    EReal) = _
  rw [measureMutualInfo, independent_blocks m h ht, klDiv_map_measurableEmbedding
    blocks.measurableEmbedding, klDiv_multivariateGaussian m m h (ht.posDef_iff_det_ne_zero.mpr hu)]
  split
  · rfl
  next hs =>
    rw [Real.log_div (mul_ne_zero ha.det_pos.ne' hd.det_pos.ne') hs, hz]
    simp [T, det_fromBlocks_zero₂₁]

/-- Additive independent Gaussian noise. The noise covariance may be singular,
in which case a noiseless component conveys infinite information. -/
theorem measureMutualInfo_add_multivariateGaussian (a b : E ι) {N : Matrix ι ι ℝ}
    (ha : A.PosDef) (hn : N.PosSemidef) :
    (measureMutualInfo (((multivariateGaussian a A).prod (multivariateGaussian b N)).map
      fun z => (z.1, z.1 + z.2)) : EReal) =
      if N.det = 0 then ⊤ else ((Real.log ((A + N).det / N.det) / 2 : ℝ) : EReal) := by
  let := ha.isUnit.invertible
  let S := fromBlocks A A A (A + N)
  let u := (blocks (ι := ι) (κ := ι)).symm (a, a + b)
  have hs : S.PosSemidef := by
    have h := (PosDef.fromBlocks₁₁ A (A + N) ha).mpr (by
      rw [ha.isHermitian.eq, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
        one_mul, add_sub_cancel_left]
      exact hn)
    rwa [ha.isHermitian.eq] at h
  have hj : ((multivariateGaussian a A).prod (multivariateGaussian b N)).map
      (fun z => (z.1, z.1 + z.2)) = (multivariateGaussian u S).map blocks := by
    apply (MeasurableEquiv.toLp 2 (E ι × E ι)).map_measurableEquiv_injective
    apply Measure.ext_of_charFun
    funext t
    let x := t.ofLp.1
    let y := t.ofLp.2
    have ht : ∀ z : E ι × E ι,
        ⟪toLp 2 (z.1, z.1 + z.2), t⟫ = ⟪z.1, x + y⟫ + ⟪z.2, y⟫ := by
      intro z
      simp only [prod_inner_apply, inner_add_left, inner_add_right, x, y, add_assoc]
    rw [MeasurableEquiv.coe_toLp, joint_charFun u hs x y,
      show blocks u = (a, a + b) from MeasurableEquiv.apply_symm_apply _ _]
    have hh : charFun ((((multivariateGaussian a A).prod (multivariateGaussian b N)).map
        fun z => (z.1, z.1 + z.2)).map (toLp 2)) t =
        charFun (multivariateGaussian a A) (x + y) * charFun (multivariateGaussian b N) y := by
      simp only [charFun, ← MeasurableEquiv.coe_toLp, integral_map_equiv]
      rw [integral_map (by fun_prop) (by fun_prop), ← integral_prod_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [MeasurableEquiv.coe_toLp, ht, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hh, charFun_multivariateGaussian ha.posSemidef, charFun_multivariateGaussian hn,
      ← Complex.exp_add]
    congr 1
    simp only [inner_add_left, inner_add_right, ofLp_add, mulVec_add, add_mulVec,
      add_dotProduct, dotProduct_add, Complex.ofReal_add]
    ring
  rw [hj]
  refine (measureMutualInfo_multivariateGaussian u ha (ha.add_posSemidef hn) hs).trans ?_
  have hd : (fromBlocks A A A (A + N)).det = A.det * N.det := by
    rw [det_fromBlocks₁₁,
      mul_invOf_self, one_mul, add_sub_cancel_left]
  simp only [hd, mul_eq_zero, ha.det_pos.ne', false_or, mul_div_mul_left _ _ ha.det_pos.ne']

end Cslib.Probability
