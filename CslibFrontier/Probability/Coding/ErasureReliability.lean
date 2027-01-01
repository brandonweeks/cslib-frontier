/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Coding.ErasureAchievability

/-!
# Reliable linear transmission through erasures

Exercise 6.7(4) of [GuruswamiRudraSudan2025]. Here `η` denotes retention, so the book's
erasure probability is `1 - η`. Select a worst message separately for every candidate code
before averaging. The exponent is uniform in the dimension for rates below a fixed ceiling.
-/

public section

namespace Cslib.Code

open Finset Probability Real
open scoped unitInterval

/-- At every rate strictly below retention, some linear code has exponentially small maximal
error under unique erasure decoding. -/
theorem exists_linear_erasure_error_le_exp (F : Type*) [Field F] [Finite F]
    (η : I) (hη : η.val ∈ Set.Ioo (0 : ℝ) 1) {R : ℝ} (hR : R < η.val) :
    ∃ δ > 0, ∀ n k : ℕ, 0 < n → (k : ℝ) ≤ R * n →
      ∃ C : Submodule F (Fin n → F), Module.finrank F C = k ∧ ∀ c : C,
        ((PMF.pi (erasureChannel η ∘ c.val)).toOuterMeasure
          {y | uniqueErasureDecode (C : Set _) y ≠ some c}).toReal ≤
            2 * exp (-(n * δ)) := by
  classical
  let := Fintype.ofFinite F
  let d := (η.val - R) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hR)
  have hl : 0 < log (Fintype.card F) := log_pos (by exact_mod_cast Fintype.one_lt_card)
  let δ := min (d * log (Fintype.card F)) (2 * d ^ 2)
  refine ⟨δ, lt_min (by positivity) (by positivity), fun n k hn hk => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := (div_le_iff₀ hn').mpr hk
  have hkn : k ≤ n := by exact_mod_cast (div_le_one hn').mp (hr.trans (hR.trans hη.2).le)
  let err := fun (C : Submodule F (Fin n → F)) (c : C) =>
    ((PMF.pi (erasureChannel η ∘ c.val)).toOuterMeasure
      {y | uniqueErasureDecode (C : Set _) y ≠ some c}).toReal
  have worst (C : Submodule F (Fin n → F)) : ∃ c : C, ∀ x : C, err C x ≤ err C c := by
    obtain ⟨c, _, h⟩ := exists_max_image univ (err C) univ_nonempty
    exact ⟨c, fun x => h x (mem_univ _)⟩
  choose c hc using worst
  obtain ⟨θ, ⟨⟨hθ, he⟩, hav⟩, _⟩ :=
    existsUnique_average_uniqueErasureDecode_failure_lt_two_mul_exp η hη (hr.trans_lt hR) c
  have hb : δ ≤ binaryKL θ (1 - η.val) := by
    rcases le_total d (θ - (1 - η.val)) with h | h
    · have hθ1 : θ ≤ 1 := hθ.2.le.trans (sub_le_self _ (by positivity))
      refine (min_le_right _ _).trans (le_trans ?_ (two_mul_sq_le_binaryKL
        ⟨(sub_pos.mpr hη.2).le.trans hθ.1.le, hθ1⟩ (sub_pos.mpr hη.2) (sub_lt_self _ hη.1)))
      gcongr
    · apply (min_le_left _ _).trans
      rw [← le_div_iff₀ hl]
      unfold d at *
      linarith
  let S := linearCodes F n k
  have hS : S.Nonempty := linearCodes_nonempty hkn
  obtain ⟨C, hC, hmin⟩ := exists_min_image S (fun U => err U (c U)) hS
  refine ⟨C, mem_linearCodes.mp hC, fun x => (hc C x).trans ?_⟩
  have hsum := sum_le_sum (s := S) (fun U hU => hmin U hU)
  rw [sum_const, nsmul_eq_mul, mul_comm] at hsum
  exact ((le_div_iff₀ (by exact_mod_cast card_pos.mpr hS : (0 : ℝ) < S.card)).mpr hsum).trans
    (hav.le.trans (by gcongr))

end Cslib.Code
