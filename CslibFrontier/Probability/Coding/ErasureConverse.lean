/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ErasureDistance
public import CslibFrontier.Probability.Coding.ErasureChannel
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Event
import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counting successful decisions under erasures

For a fixed erasure mask, any decoder can recover at most one codeword
per possible observation. The channel's independent mask law gives the
probability of that observation pattern.
-/

public section

namespace Cslib.Code

open Finset Cslib.Probability
open scoped unitInterval

variable {ι A : Type*} [Fintype ι]

/-- The observation obtained by erasing exactly the positions in `J`. -/
def erasureObservation [DecidableEq ι] (J : Finset ι) (x : ι → A) (i : ι) : Option A :=
  if i ∈ J then none else some (x i)

omit [Fintype ι] in
/-- A masked coordinate is erased and every other coordinate is preserved. -/
theorem erasureObservation_apply [DecidableEq ι] (J : Finset ι) (x : ι → A) (i : ι) :
    erasureObservation J x i = (if i ∈ J then none else some (x i)) := by
  simp only [erasureObservation]

omit [Fintype ι] in
/-- The transmitted word agrees with its observation under any erasure mask. -/
theorem erasureAgrees_erasureObservation [DecidableEq ι] (J : Finset ι) (x : ι → A) :
    erasureAgrees x (erasureObservation J x) := by
  rw [erasureAgrees_iff]
  intro i a ha
  by_cases hi : i ∈ J
  · simp [erasureObservation_apply, hi] at ha
  · simpa [erasureObservation_apply, hi] using ha

/-- Under a fixed erasure mask a decoder can succeed on at most
`q^(n−|J|)` codewords, the counting step of [Roth2006], Problem 4.32(1),
pp. 134–135. -/
theorem card_filter_erasureObservation_decode_eq_le [DecidableEq ι] [Fintype A]
    [DecidableEq A] (C : Finset (ι → A)) (J : Finset ι) (D : (ι → Option A) → Option (ι → A)) :
    (C.filter fun x => D (erasureObservation J x) = some x).card ≤
      Fintype.card A ^ (Fintype.card ι - J.card) := by
  classical
  let S : Finset ι := univ \ J
  have hinj : Set.InjOn S.restrict
      (C.filter fun x => D (erasureObservation J x) = some x : Set (ι → A)) := by
    intro x hx y hy h
    have hxy : erasureObservation J x = erasureObservation J y := by
      funext i
      by_cases hi : i ∈ J
      · simp only [erasureObservation, ite_eq_left hi]
      · have hS : i ∈ S := mem_sdiff.mpr ⟨mem_univ _, hi⟩
        simp only [erasureObservation, ite_eq_right hi, Option.some.injEq]
        exact congrFun h ⟨i, hS⟩
    exact Option.some.inj (((mem_filter.mp hx).2.symm.trans (congrArg D hxy)).trans
      (mem_filter.mp hy).2)
  have h := card_le_card_of_injOn S.restrict (t := univ) (fun _ _ => mem_univ _) hinj
  rwa [card_univ, Fintype.card_fun, Fintype.card_coe, show S.card = _ from card_univ_sdiff J] at h

/-- The number of words on which a decoder fails under a fixed mask is at least
the size of the code minus the number of possible observations. -/
private theorem sub_card_le_card_filter_erasureObservation_decode_ne [DecidableEq ι] [Fintype A]
    [DecidableEq A] (C : Finset (ι → A)) (J : Finset ι) (D : (ι → Option A) → Option (ι → A)) :
    C.card - Fintype.card A ^ (Fintype.card ι - J.card) ≤
      (C.filter fun x => D (erasureObservation J x) ≠ some x).card := by
  have h := card_filter_erasureObservation_decode_eq_le C J D
  have hp := card_filter_add_card_filter_not (s := C) (fun x => D (erasureObservation J x) = some x)
  exact Nat.sub_le_of_le_add
    (hp.symm.trans_le ((Nat.add_le_add_right h _).trans_eq (Nat.add_comm _ _)))

/-- For a fixed transmitted word, the probability of erasing precisely `J`
is `p^|J| (1-p)^(n-|J|)`, with `p=1-η`. -/
theorem erasureChannel_toOuterMeasure_exact_mask [Finite A]
    (η : I) (x : ι → A) (J : Finset ι) :
    ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
      {y | ∀ i, y i = none ↔ i ∈ J}).toReal =
        (1 - η.val) ^ J.card * η.val ^ (Fintype.card ι - J.card) := by
  classical
  have hpi := PMF.toOuterMeasure_pi_forall (erasureChannel η ∘ x)
    (fun i => {z | z = none ↔ i ∈ J})
  simp only [Set.mem_ofPred_eq] at hpi
  rw [hpi, ENNReal.toReal_prod]
  have hp (i : ι) :
      (((erasureChannel η ∘ x) i).toOuterMeasure {z | z = none ↔ i ∈ J}).toReal =
        if i ∈ J then 1 - η.val else η.val := by
    change ((erasureChannel η (x i)).toOuterMeasure _).toReal = _
    rw [erasureChannel, _root_.PMF.toOuterMeasure_map_apply]
    by_cases hi : i ∈ J
    · rw [ite_eq_left hi, show (fun b : Bool => if b then some (x i) else none) ⁻¹'
        {z | z = none ↔ i ∈ J} = {false} by
          ext b
          cases b <;> simp [hi]]
      exact (congrArg ENNReal.toReal (_root_.PMF.toOuterMeasure_apply_singleton _ _)).trans
        (PMF.coin_apply_toReal η false)
    · rw [ite_eq_right hi, show (fun b : Bool => if b then some (x i) else none) ⁻¹'
        {z | z = none ↔ i ∈ J} = {true} by
          ext b
          cases b <;> simp [hi]]
      exact (congrArg ENNReal.toReal (_root_.PMF.toOuterMeasure_apply_singleton _ _)).trans
        (PMF.coin_apply_toReal η true)
  rw [prod_congr rfl fun i _ => hp i, prod_ite, prod_const, prod_const,
    filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter, card_univ_sdiff]

open Classical in
/-- A fixed erasure mask produces exactly one observation on the channel's support.
An additional condition therefore either keeps all the mass of that mask or none. -/
theorem erasureChannel_toOuterMeasure_exact_mask_and [DecidableEq ι] [Finite A]
    (η : I) (x : ι → A) (J : Finset ι) (P : (ι → Option A) → Prop) :
    ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
      {y | (∀ i, y i = none ↔ i ∈ J) ∧ P y}).toReal =
        if P (erasureObservation J x) then
          (1 - η.val) ^ J.card * η.val ^ (Fintype.card ι - J.card) else 0 := by
  classical
  let μ := PMF.pi (erasureChannel η ∘ x)
  let E : Set (ι → Option A) := {y | ∀ i, y i = none ↔ i ∈ J}
  have hy (y : ι → Option A) (hμ : y ∈ μ.support) (hJ : y ∈ E) :
      y = erasureObservation J x := by
    have hagree := erasureAgrees_of_mem_support η hμ
    funext i
    by_cases hi : i ∈ J
    · exact ((hJ i).mpr hi).trans (ite_eq_left hi).symm
    · have hsome : y i ≠ none := fun h => hi ((hJ i).mp h)
      cases he : y i with
      | none => exact False.elim (hsome he)
      | some a => rw [erasureObservation, ite_eq_right hi, (erasureAgrees_iff.mp hagree) _ _ he]
  by_cases hP : P (erasureObservation J x)
  · rw [ite_eq_left hP, ← erasureChannel_toOuterMeasure_exact_mask η x J]
    congr 1
    refine PMF.toOuterMeasure_congr_on_support μ fun y hμ => ?_
    exact ⟨And.left, fun hJ => ⟨hJ, hy y hμ hJ ▸ hP⟩⟩
  · rw [ite_eq_right hP, ← ENNReal.toReal_zero]
    congr 1
    rw [← μ.toOuterMeasure.empty]
    refine PMF.toOuterMeasure_congr_on_support μ fun y hμ => ?_
    exact ⟨fun h => (hP (hy y hμ h.1 ▸ h.2)).elim, False.elim⟩

/-- The fixed-mask observation has exactly its prescribed erasure positions. -/
theorem erasedCoordinates_erasureObservation [DecidableEq ι] (J : Finset ι) (x : ι → A) :
    erasedCoordinates (erasureObservation J x) = J := by
  ext i
  by_cases hi : i ∈ J <;> simp [erasureObservation_apply, hi]

open Classical in
/-- The total probability of an event is the sum of its probabilities on the
individual erasure masks. -/
theorem erasureChannel_toOuterMeasure_sum_masks [Finite A]
    (η : I) (x : ι → A) (P : (ι → Option A) → Prop) :
    ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure {y | P y}).toReal =
      ∑ J : Finset ι, if P (erasureObservation J x) then
        (1 - η.val) ^ J.card * η.val ^ (Fintype.card ι - J.card) else 0 := by
  classical
  let μ := PMF.pi (erasureChannel η ∘ x)
  let E (J : Finset ι) : Set (ι → Option A) := {y | (∀ i, y i = none ↔ i ∈ J) ∧ P y}
  have heq (y : ι → Option A) (J : Finset ι) :
      y ∈ E J ↔ erasedCoordinates y = J ∧ P y := by
    simp only [E, Set.mem_ofPred_eq, Finset.ext_iff, mem_erasedCoordinates]
  have hdisj : ((univ : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint E := by
    intro J _ K _ hne
    refine Set.disjoint_left.mpr fun y hJ hK => hne ?_
    exact ((heq y J).mp hJ).1.symm.trans ((heq y K).mp hK).1
  have hcover : {y | P y} = ⋃ J ∈ (univ : Finset (Finset ι)), E J := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_univ, exists_true_left, heq]
    exact ⟨fun h => ⟨erasedCoordinates y, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  change (μ.toOuterMeasure {y | P y}).toReal = _
  rw [hcover, PMF.toOuterMeasure_biUnion_finset μ univ hdisj, ENNReal.toReal_sum]
  · exact sum_congr rfl fun J _ => erasureChannel_toOuterMeasure_exact_mask_and η x J P
  · intro J _
    exact PMF.toOuterMeasure_ne_top μ (E J)

open Classical in
/-- The number of erased positions has the binomial law. -/
theorem erasureChannel_toOuterMeasure_erasureCount [Finite A]
    (η : I) (x : ι → A) (P : ℕ → Prop) :
    ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure {y | P (erasedCoordinates y).card}).toReal =
      ∑ k ∈ range (Fintype.card ι + 1) with P k,
        ((Fintype.card ι).choose k : ℝ) * (1 - η.val) ^ k * η.val ^ (Fintype.card ι - k) := by
  classical
  rw [erasureChannel_toOuterMeasure_sum_masks]
  simp only [erasedCoordinates_erasureObservation]
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range (Fintype.card ι + 1))
      (fun J _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ J)))]
  rw [sum_filter]
  refine sum_congr rfl fun k _ => ?_
  have hshell :
      (univ.filter fun J : Finset ι => J.card = k) = (univ : Finset ι).powersetCard k := by
    ext J
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  rw [hshell]
  by_cases hk : P k
  · rw [ite_eq_left hk, sum_congr rfl (g := fun _ => (1 - η.val) ^ k *
      η.val ^ (Fintype.card ι - k)) fun J hJ => by
        rw [(mem_powersetCard.mp hJ).2, ite_eq_left hk],
      sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_assoc]
  · rw [ite_eq_right hk]
    exact sum_eq_zero fun J hJ => by rw [(mem_powersetCard.mp hJ).2, ite_eq_right hk]

private theorem sub_pow_le_card_failures [DecidableEq ι] [Fintype A] [DecidableEq A]
    (C : Finset (ι → A)) (J : Finset ι) (D : (ι → Option A) → Option (ι → A)) :
    (C.card : ℝ) - (Fintype.card A : ℝ) ^ (Fintype.card ι - J.card) ≤
      ((C.filter fun x => D (erasureObservation J x) ≠ some x).card : ℝ) := by
  apply sub_le_iff_le_add.mpr
  exact_mod_cast Nat.sub_le_iff_le_add.mp
    (sub_card_le_card_filter_erasureObservation_decode_ne C J D)

open Classical in
/-- For a fixed mask of positive probability, the sum over codewords of the
conditional decoding failure probabilities is bounded by the difference between
the code size and the number of possible observations. This is the fixed-mask
bound in [Roth2006], Problem 4.32(2), p. 135. -/
theorem sub_pow_le_sum_erasureChannel_conditional_exact_mask_decode_ne [Fintype A]
    (η : I) (C : Finset (ι → A)) (J : Finset ι) (D : (ι → Option A) → Option (ι → A))
    (hJ : 0 < (1 - η.val) ^ J.card * η.val ^ (Fintype.card ι - J.card)) :
    (C.card : ℝ) - (Fintype.card A : ℝ) ^ (Fintype.card ι - J.card) ≤
      ∑ x ∈ C,
        ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
          {y | (∀ i, y i = none ↔ i ∈ J) ∧ D y ≠ some x}).toReal /
        ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
          {y | ∀ i, y i = none ↔ i ∈ J}).toReal := by
  classical
  calc
    _ ≤ ((C.filter fun x => D (erasureObservation J x) ≠ some x).card : ℝ) :=
      sub_pow_le_card_failures C J D
    _ = _ := by
      rw [← sum_boole]
      refine sum_congr rfl fun x _ => ?_
      rw [erasureChannel_toOuterMeasure_exact_mask_and η x J (fun y => D y ≠ some x),
        erasureChannel_toOuterMeasure_exact_mask]
      split_ifs <;> simp [hJ.ne']

open Classical in
/-- Some transmitted word has joint decoding failure and tail probability
at least the tail probability multiplied by the fixed-mask counting bound.
The tail consists of observations with at least `t` erasures. -/
theorem exists_mul_erasureTail_le_channel_joint_decode_ne [Fintype A]
    [Nonempty A] (η : I) (C : Finset (ι → A)) (hC : C.Nonempty) (t : ℕ)
    (D : (ι → Option A) → Option (ι → A)) :
    ∃ x ∈ C,
      (1 - (Fintype.card A : ℝ) ^ (Fintype.card ι - t) / C.card) *
        ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
          {y | t ≤ (erasedCoordinates y).card}).toReal ≤
      ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
        {y | t ≤ (erasedCoordinates y).card ∧ D y ≠ some x}).toReal := by
  classical
  let w (J : Finset ι) := (1 - η.val) ^ J.card * η.val ^ (Fintype.card ι - J.card)
  let S := (univ : Finset (Finset ι)).filter fun J => t ≤ J.card
  let T := ∑ J ∈ S, w J
  let F (x : ι → A) := ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
    {y | t ≤ (erasedCoordinates y).card ∧ D y ≠ some x}).toReal
  let N : ℝ := (Fintype.card A : ℝ) ^ (Fintype.card ι - t)
  have hT (x : ι → A) :
      ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure {y | t ≤ (erasedCoordinates y).card}).toReal =
        T := by
    rw [erasureChannel_toOuterMeasure_sum_masks]
    simp only [erasedCoordinates_erasureObservation, T, S, sum_filter, w]
  have hF (x : ι → A) : F x = ∑ J ∈ S, if D (erasureObservation J x) ≠ some x then w J else 0 := by
    dsimp only [F]
    rw [erasureChannel_toOuterMeasure_sum_masks]
    simp only [erasedCoordinates_erasureObservation, S, sum_filter, w, ite_and]
  have hsum : (C.card - N) * T ≤ ∑ x ∈ C, F x := by
    simp only [hF, sum_comm (s := C) (t := S), T, mul_sum]
    refine sum_le_sum fun J hJ => ?_
    have htJ := (mem_filter.mp hJ).2
    have hpow : (Fintype.card A : ℝ) ^ (Fintype.card ι - J.card) ≤ N :=
      pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := A)) (Nat.sub_le_sub_left htJ _)
    have hle := (sub_le_sub_left hpow (C.card : ℝ)).trans (sub_pow_le_card_failures C J D)
    have hw : 0 ≤ w J := mul_nonneg (pow_nonneg (sub_nonneg.mpr η.property.2) _)
      (pow_nonneg η.property.1 _)
    refine (mul_le_mul_of_nonneg_right hle hw).trans_eq ?_
    rw [← sum_boole, sum_mul]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  have hc : 0 < (C.card : ℝ) := by exact_mod_cast card_pos.mpr hC
  have havg : ∃ x ∈ C, (1 - N / C.card) * T ≤ F x := by
    by_contra! h
    have hlt := sum_lt_sum_of_nonempty hC h
    rw [sum_const, nsmul_eq_mul] at hlt
    have heq : (C.card : ℝ) * ((1 - N / C.card) * T) = (C.card - N) * T := by
      field_simp
    rw [heq] at hlt
    exact hsum.not_gt hlt
  obtain ⟨x, hx, hbound⟩ := havg
  exact ⟨x, hx, hT x ▸ hbound⟩

private theorem eq_observation_iff [DecidableEq ι] (J : Finset ι) (x : ι → A)
    (y : ι → Option A) :
    erasedCoordinates y = J ∧ erasureAgrees x y ↔ y = erasureObservation J x := by
  constructor
  · rintro ⟨hJ, ha⟩
    funext i
    by_cases hi : i ∈ J
    · rw [erasureObservation_apply, ite_eq_left hi]
      exact (mem_erasedCoordinates y i).1 (hJ ▸ hi)
    · rw [erasureObservation_apply, ite_eq_right hi]
      cases he : y i with
      | none => exact (hi (hJ ▸ (mem_erasedCoordinates y i).2 he)).elim
      | some a => rw [(erasureAgrees_iff.mp ha) _ _ he]
  · rintro rfl
    exact ⟨erasedCoordinates_erasureObservation J x, erasureAgrees_erasureObservation J x⟩

open Classical in
/-- There are `q^(n - |J|)` possible observations erasing exactly `J`. -/
theorem card_filter_erasedCoordinates_eq [Fintype A] (J : Finset ι) :
    (univ.filter fun y : ι → Option A => erasedCoordinates y = J).card =
      Fintype.card A ^ (Fintype.card ι - J.card) := by
  classical
  let S : Finset ι := univ \ J
  let f (a : S → A) (i : ι) := if hi : i ∈ S then some (a ⟨i, hi⟩) else none
  have hf (a : S → A) : erasedCoordinates (f a) = J := by
    ext i
    by_cases hi : i ∈ J <;> simp [f, S, hi]
  have hcard : (univ : Finset (S → A)).card =
      (univ.filter fun y : ι → Option A => erasedCoordinates y = J).card := by
    refine card_bij (fun a _ => f a) (fun a _ => mem_filter.mpr ⟨mem_univ _, hf a⟩) ?_ ?_
    · intro a _ b _ hab
      funext i
      exact Option.some.inj (by simpa only [f, dite_eq_left i.property] using congrFun hab i.val)
    · intro y hy
      obtain ⟨_, hy⟩ := mem_filter.mp hy
      have hsome (i : S) : (y i.val).isSome := by
        rw [Option.isSome_iff_ne_none]
        intro hn
        exact (mem_sdiff.mp i.property).2 (hy ▸ (mem_erasedCoordinates y i.val).2 hn)
      refine ⟨fun i => (y i.val).get (hsome i), mem_univ _, ?_⟩
      funext i
      by_cases hi : i ∈ S
      · simp only [f, dite_eq_left hi, Option.some_get]
      · dsimp only [f]
        rw [dite_eq_right hi]
        refine ((mem_erasedCoordinates y i).1 (hy ▸ ?_)).symm
        exact Classical.byContradiction (fun h => hi (mem_sdiff.mpr ⟨mem_univ _, h⟩))
  rw [← hcard, card_univ, Fintype.card_fun, Fintype.card_coe, card_univ_sdiff J]

open Classical in
/-- Summing the numbers of compatible words minus one over observations with the
same erasure mask gives the code size minus the number of observations.
The subtraction is in `ℤ` so that observations with no compatible codeword
contribute `-1`, as in [Roth2006], Problem 4.32(1), p. 134. -/
theorem sum_sub_one_card_erasureAgrees_eq [Fintype A]
    (C : Finset (ι → A)) (J : Finset ι) :
    (∑ y ∈ univ.filter (fun y : ι → Option A => erasedCoordinates y = J),
      (((C.filter fun x => erasureAgrees x y).card : ℤ) - 1)) =
      (C.card : ℤ) - (Fintype.card A : ℤ) ^ (Fintype.card ι - J.card) := by
  classical
  let Y := univ.filter fun y : ι → Option A => erasedCoordinates y = J
  change (∑ y ∈ Y, (((C.filter fun x => erasureAgrees x y).card : ℤ) - 1)) = _
  rw [sum_sub_distrib, sum_const, nsmul_one, card_filter_erasedCoordinates_eq J, Nat.cast_pow]
  congr 1
  simp_rw [← sum_boole]
  rw [sum_comm]
  have h (x : ι → A) : (∑ y ∈ Y, if erasureAgrees x y then (1 : ℤ) else 0) = 1 := by
    have hm : erasureObservation J x ∈ Y :=
      mem_filter.mpr ⟨mem_univ _, erasedCoordinates_erasureObservation J x⟩
    rw [sum_eq_single_of_mem _ hm]
    · simp only [((eq_observation_iff J x _).mpr rfl).2, ite_true]
    · intro y hy hne
      refine ite_eq_right fun ha => hne ?_
      exact (eq_observation_iff J x y).mp ⟨(mem_filter.mp hy).2, ha⟩
  simp only [h, sum_const, nsmul_one]

open Classical in
/-- For each observed word a decoder can correctly choose at most one compatible
codeword. Summing over an erasure mask proves the lower bound of [Roth2006],
Problem 4.32(1), p. 134. -/
theorem sum_sub_one_card_erasureAgrees_le_sum_card_decode_ne [Fintype A]
    (C : Finset (ι → A)) (J : Finset ι) (D : (ι → Option A) → Option (ι → A)) :
    (∑ y ∈ univ.filter (fun y : ι → Option A => erasedCoordinates y = J),
      (((C.filter fun x => erasureAgrees x y).card : ℤ) - 1)) ≤
    ∑ y ∈ univ.filter (fun y : ι → Option A => erasedCoordinates y = J),
      ((C.filter fun x => erasureAgrees x y ∧ D y ≠ some x).card : ℤ) := by
  classical
  refine sum_le_sum fun y _ => ?_
  let Cy := C.filter fun x => erasureAgrees x y
  have hcard : (Cy.filter fun x => D y = some x).card ≤ 1 := by
    refine card_le_one.mpr fun x hx z hz => ?_
    exact Option.some.inj (((mem_filter.mp hx).2).symm.trans (mem_filter.mp hz).2)
  have h := card_filter_add_card_filter_not (s := Cy) (fun x => D y = some x)
  rw [← filter_filter]
  change (Cy.card : ℤ) - 1 ≤ ((Cy.filter fun x => D y ≠ some x).card : ℤ)
  change _ + (Cy.filter fun x => D y ≠ some x).card = Cy.card at h
  omega


private theorem pow_card_sub_le_rpow [Fintype A] [Nonempty A] {t : ℕ} {θ : ℝ}
    (ht : θ * Fintype.card ι ≤ (t : ℝ)) (htn : t ≤ Fintype.card ι) :
    (Fintype.card A : ℝ) ^ (Fintype.card ι - t) ≤
      (Fintype.card A : ℝ) ^ ((Fintype.card ι : ℝ) * (1 - θ)) := by
  rw [← Real.rpow_natCast, Nat.cast_sub htn]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Fintype.card_pos (α := A)) ?_
  linarith [mul_comm θ (Fintype.card ι : ℝ)]

open Classical in
/-- For a mask erasing at least a fraction `θ` of the positions, the sum of
conditional decoding failure probabilities satisfies [Roth2006],
Problem 4.32(2), p. 135. -/
theorem sub_rpow_le_sum_erasureChannel_conditional_exact_mask_decode_ne
    [Fintype A] [Nonempty A] (η : I) (C : Finset (ι → A)) (J : Finset ι) (θ : ℝ)
    (D : (ι → Option A) → Option (ι → A)) (hθ : θ * Fintype.card ι ≤ (J.card : ℝ))
    (hJ : 0 < (1 - η.val) ^ J.card * η.val ^ (Fintype.card ι - J.card)) :
    (C.card : ℝ) - (Fintype.card A : ℝ) ^ ((Fintype.card ι : ℝ) * (1 - θ)) ≤
      ∑ x ∈ C,
        ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
          {y | (∀ i, y i = none ↔ i ∈ J) ∧ D y ≠ some x}).toReal /
        ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
          {y | ∀ i, y i = none ↔ i ∈ J}).toReal :=
  (sub_le_sub_left (pow_card_sub_le_rpow (A := A) (ι := ι) hθ (card_le_univ J)) _).trans
    (sub_pow_le_sum_erasureChannel_conditional_exact_mask_decode_ne η C J D hJ)

open Classical in
/-- The joint decoding failure and erasure-tail lower bound for a real
threshold. It also applies when the conditioning event has zero mass. -/
theorem exists_mul_erasureTail_real_le_channel_joint_decode_ne [Fintype A]
    [Nonempty A] (η : I) (C : Finset (ι → A)) (hC : C.Nonempty) (θ : ℝ) (hθ : θ ≤ 1)
    (D : (ι → Option A) → Option (ι → A)) :
    ∃ x ∈ C,
      (1 - (Fintype.card A : ℝ) ^ ((Fintype.card ι : ℝ) * (1 - θ)) / C.card) *
        ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
          {y | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ)}).toReal ≤
      ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
        {y | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ) ∧ D y ≠ some x}).toReal := by
  classical
  let t := ⌈θ * (Fintype.card ι : ℝ)⌉₊
  have ht : θ * Fintype.card ι ≤ (t : ℝ) := Nat.le_ceil _
  have htn : t ≤ Fintype.card ι :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hθ)
  obtain ⟨x, hx, hbound⟩ := exists_mul_erasureTail_le_channel_joint_decode_ne η C hC t D
  refine ⟨x, hx, ?_⟩
  simp only [t, Nat.ceil_le] at hbound
  refine le_trans ?_ hbound
  have hp := pow_card_sub_le_rpow (A := A) (ι := ι) ht htn
  gcongr

open Classical in
/-- For a positive-probability erasure tail containing observations with at least
a fraction `θ` of their coordinates erased, some codeword has conditional
failure probability at least the bound of [Roth2006], Problem 4.32(3), p. 135. -/
theorem exists_le_erasureChannel_conditional_tail_real_decode_ne [Fintype A]
    [Nonempty A] (η : I) (C : Finset (ι → A)) (hC : C.Nonempty) (θ : ℝ) (hθ : θ ≤ 1)
    (D : (ι → Option A) → Option (ι → A))
    (x₀ : ι → A) (hT : 0 < ((PMF.pi (erasureChannel η ∘ x₀)).toOuterMeasure
      {y | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ)}).toReal) :
    ∃ x ∈ C,
      1 - (Fintype.card A : ℝ) ^ ((Fintype.card ι : ℝ) * (1 - θ)) / C.card ≤
      ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
        {y | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ) ∧ D y ≠ some x}).toReal /
      ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
        {y | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ)}).toReal := by
  classical
  obtain ⟨x, hx, hbound⟩ := exists_mul_erasureTail_real_le_channel_joint_decode_ne η C hC θ hθ D
  have hm : 0 < ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
      {y | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ)}).toReal := by
    let P (k : ℕ) := θ * (Fintype.card ι : ℝ) ≤ (k : ℝ)
    rwa [erasureChannel_toOuterMeasure_erasureCount η x P,
      ← erasureChannel_toOuterMeasure_erasureCount η x₀ P]
  exact ⟨x, hx, (le_div_iff₀ hm).2 hbound⟩

open Classical in
-- Empty compatibility fibers make a negative contribution to the signed sum.
example :
    (∑ y ∈ univ.filter (fun y : Fin 1 → Option Bool => erasedCoordinates y = ∅),
      ((((∅ : Finset (Fin 1 → Bool)).filter fun x => erasureAgrees x y).card : ℤ) - 1)) = -2 := by
  convert sum_sub_one_card_erasureAgrees_eq (∅ : Finset (Fin 1 → Bool)) (∅ : Finset (Fin 1)) using 1
  · congr 1
    ext y
    simp
  · norm_num

open Classical in
-- A fully erased one-bit word has a positive-probability conditioning event.
example (x : Fin 1 → Bool) :
    0 < ((PMF.pi (erasureChannel (0 : I) ∘ x)).toOuterMeasure
      {y | (1 : ℝ) * Fintype.card (Fin 1) ≤
        ((erasedCoordinates y).card : ℝ)}).toReal := by
  rw [erasureChannel_toOuterMeasure_erasureCount (0 : I) x
    (fun k : ℕ => (1 : ℝ) * Fintype.card (Fin 1) ≤ (k : ℝ))]
  norm_num [Finset.sum_filter, Finset.sum_range_succ]

end Cslib.Code
