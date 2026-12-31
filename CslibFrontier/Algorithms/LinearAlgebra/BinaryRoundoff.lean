/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Nearest rounding on a finite binary grid

[GolubVanLoan2013], §2.7.3, equations (2.7.4)–(2.7.5), p. 96 and P2.7.2, p. 102.
A format supplies the number of significant bits and exponent limits.
The grid represents finite values, identifying the two zeros. It includes
subnormals and permits either nearest value in a tie. This is a specification
over the reals, with no claim about hardware instructions.
-/

public section

namespace Cslib.LinearAlgebra.Binary

open Float.Model Finset

noncomputable section

variable (f : Format)

/-- Largest exponent of the least significant bit of a finite normal value. -/
def lastExponent : ℤ := (f.exponentBias : ℤ) - f.mantissaBitsWithoutImplicit

/-- Include the next power of two at the right endpoint except at the top of
the finite range. The endpoint belongs to both neighboring grids. -/
def limit (e : ℤ) : ℤ :=
  (2 : ℤ) ^ f.mantissaBits - if e = lastExponent f then 1 else 0

/-- Finite binary numbers as signed integer multiples of a representable spacing.
Smaller coefficients repeat values from finer grids. -/
def values : Finset ℝ :=
  insert 0 ((Icc f.minExponent (lastExponent f)).biUnion fun e =>
    (Icc (-(limit f e)) (limit f e)).image fun m : ℤ => (m : ℝ) * 2 ^ e)

/-- Zero or a magnitude in a normal binade, truncated at the largest finite value. -/
def inRange (x : ℝ) : Prop :=
  x = 0 ∨ ∃ e ∈ Icc f.minExponent (lastExponent f),
    (2 : ℝ) ^ f.mantissaBits * 2 ^ e / 2 ≤ |x| ∧ |x| ≤ (limit f e : ℝ) * 2 ^ e

/-- Nearest rounding, without imposing a tie rule. -/
def Nearest (x y : ℝ) : Prop :=
  y ∈ values f ∧ ∀ z ∈ values f, |x - y| ≤ |x - z|

/-- The finite grid always has a closest value. -/
theorem exists_nearest (x : ℝ) : ∃ y, Nearest f x y :=
  (values f).exists_min_image (fun y => |x - y|) ⟨0, by simp [values]⟩

private theorem round_mem {e : ℤ} (he : e ∈ Icc f.minExponent (lastExponent f))
    {x : ℝ} (hx : |x| ≤ (limit f e : ℝ) * 2 ^ e) :
    (round (x / 2 ^ e) : ℝ) * 2 ^ e ∈ values f := by
  have h : |x / 2 ^ e| ≤ (limit f e : ℝ) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
    exact (div_le_iff₀ (by positivity)).mpr hx
  have hr := abs_sub_round (x / 2 ^ e)
  have hi : |round (x / 2 ^ e)| < limit f e + 1 := by
    have hs : |(round (x / 2 ^ e) : ℝ)| < (limit f e : ℝ) + 1 := by
      rw [abs_lt]
      constructor <;> linarith [abs_le.mp h, abs_le.mp hr]
    exact_mod_cast hs
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨e, he, mem_image.mpr
    ⟨_, mem_Icc.mpr (abs_le.mp (Int.lt_add_one_iff.mp hi)), rfl⟩⟩)

/-- A nearest finite binary value has relative error at most two to the
negative precision on normal-range inputs and zero. -/
theorem Nearest.relative {x y : ℝ} (hy : Nearest f x y) (hx : inRange f x) :
    ∃ δ : ℝ, y = x * (1 + δ) ∧ |δ| ≤ ((2 : ℝ) ^ f.mantissaBits)⁻¹ := by
  by_cases hz : x = 0
  · subst x
    have h := hy.2 0 (by simp [values])
    exact ⟨0, by simpa using h, by simp⟩
  obtain ⟨e, he, hlo, hhi⟩ := hx.resolve_left hz
  have hdist : |y - x| ≤ 1 / 2 * 2 ^ e := by
    rw [abs_sub_comm]
    refine (hy.2 _ (round_mem f he hhi)).trans ?_
    have ht := mul_le_mul_of_nonneg_right (abs_sub_round (x / 2 ^ e))
      (by positivity : (0 : ℝ) ≤ 2 ^ e)
    rw [show x - (round (x / 2 ^ e) : ℝ) * 2 ^ e =
        (x / 2 ^ e - (round (x / 2 ^ e) : ℝ)) * 2 ^ e by
      rw [sub_mul, div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ e ≠ 0)],
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
    exact ht
  refine ⟨(y - x) / x, by field_simp; ring, ?_⟩
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hz), le_inv_mul_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hdist (by positivity)).trans (by linarith)

/-- A quarter of the least positive subnormal rounds to zero. The usual
relative-error guarantee cannot hold without a lower range condition. -/
theorem underflow_counterexample :
    let x : ℝ := 2 ^ f.minExponent / 4
    Nearest f x 0 ∧ ¬∃ δ : ℝ, 0 = x * (1 + δ) ∧
      |δ| ≤ ((2 : ℝ) ^ f.mantissaBits)⁻¹ := by
  have hpos : (0 : ℝ) < 2 ^ f.minExponent := by positivity
  constructor
  · refine ⟨by simp [values], ?_⟩
    intro z hz
    obtain rfl | hz := mem_insert.mp hz
    · exact le_rfl
    obtain ⟨e, he, hm⟩ := mem_biUnion.mp hz
    obtain ⟨m, _, rfl⟩ := mem_image.mp hm
    by_cases hm : m = 0
    · simp [hm]
    have hb : (2 : ℝ) ^ f.minExponent ≤ |(m : ℝ) * 2 ^ e| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
      refine (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (mem_Icc.mp he).1).trans ?_
      have hone : (1 : ℤ) ≤ |m| := by have := abs_pos.mpr hm; omega
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hone)
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ f.minExponent / 4)]
    have ht := abs_sub_abs_le_abs_sub ((m : ℝ) * 2 ^ e) ((2 : ℝ) ^ f.minExponent / 4)
    rw [abs_sub_comm ((m : ℝ) * 2 ^ e), abs_of_pos
      (by positivity : (0 : ℝ) < 2 ^ f.minExponent / 4)] at ht
    linarith
  · rintro ⟨δ, hd, hu⟩
    have he := (mul_eq_zero.mp hd.symm).resolve_left
      (by positivity : (2 : ℝ) ^ f.minExponent / 4 ≠ 0)
    have hδ : δ = -1 := by linarith
    have hp : 1 < (2 : ℝ) ^ f.mantissaBits :=
      one_lt_pow₀ (by norm_num) (by unfold Format.mantissaBits; omega)
    rw [hδ, abs_neg, abs_one] at hu
    exact (not_le_of_gt (inv_lt_one_of_one_lt₀ hp)) hu

/-- Select a nearest grid value only in the range certified for relative error. -/
def checkedRound (x : ℝ) : Option ℝ := by
  classical
  exact if inRange f x then some (exists_nearest f x).choose else none

/-- A failed check identifies exactly the excluded inputs. -/
theorem checkedRound_success (x : ℝ) : (∃ y, checkedRound f x = some y) ↔ inRange f x := by
  unfold checkedRound
  split <;> simp_all

/-- Each successful round admits a bounded relative error. -/
theorem checkedRound_spec {x y : ℝ} (h : checkedRound f x = some y) :
    ∃ d : ℝ, y = x * (1 + d) ∧ |d| ≤ ((2 : ℝ) ^ f.mantissaBits)⁻¹ := by
  unfold checkedRound at h
  split at h
  · cases h
    exact Nearest.relative f (exists_nearest f x).choose_spec (by assumption)
  · contradiction

/-- The range guard permits exact cancellation to zero. -/
theorem checkedRound_zero : checkedRound f 0 = some 0 := by
  have hr : inRange f 0 := Or.inl rfl
  obtain ⟨d, hd, _⟩ := Nearest.relative f (exists_nearest f 0).choose_spec hr
  simp [checkedRound, hr, hd]

/-- In-range grid values are fixed points of nearest rounding. -/
theorem checkedRound_exact {x : ℝ} (hr : inRange f x) (hm : x ∈ values f) :
    checkedRound f x = some x := by
  have h := (exists_nearest f x).choose_spec.2 x hm
  rw [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at h
  unfold checkedRound
  split
  · exact congrArg some h.symm
  · contradiction

private theorem grid_mem {e m : ℤ} (he : e ∈ Icc f.minExponent (lastExponent f))
    (hm : m ∈ Icc (-(limit f e)) (limit f e)) : (m : ℝ) * 2 ^ e ∈ values f := by
  rw [values, mem_insert]
  exact Or.inr (mem_biUnion.mpr ⟨e, he, mem_image.mpr ⟨m, hm, rfl⟩⟩)

/-- Binary64 rounds either signed unit exactly, independently of the tie rule. -/
theorem checkedRound_binary64_unit (x : ℝ) (hx : |x| = 1) :
    checkedRound Format.binary64 x = some x := by
  have hr : inRange Format.binary64 x := by
    right
    refine ⟨-52, ?_, ?_⟩
    · rw [mem_Icc]; decide
    norm_num [hx, limit, lastExponent, Format.binary64, Format.exponentBias, Format.mantissaBits]
  generalize hf : Format.binary64 = g at hr ⊢
  have hm : x ∈ values g := by
    have he : (-52 : ℤ) ∈ Icc g.minExponent (lastExponent g) := by
      rw [← hf, mem_Icc]; decide
    have hp := grid_mem g (m := 2 ^ 52) he (by rw [← hf, mem_Icc]; decide)
    have hn := grid_mem g (m := -(2 ^ 52)) he (by rw [← hf, mem_Icc]; decide)
    generalize values g = S at hp hn ⊢
    norm_num at hp hn
    rcases eq_or_eq_neg_of_abs_eq (hx.trans (abs_one : |(1 : ℝ)| = 1).symm) with rfl | rfl
    · simpa using hp
    · simpa using hn
  exact checkedRound_exact _ hr hm

end

end Cslib.LinearAlgebra.Binary
