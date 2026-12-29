/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDS
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.Singleton
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Generator columns of MDS codes

A code is MDS exactly when a set of coordinates of size equal to the
dimension always determines the codeword. For a generator matrix this
is equivalent to independence of each such selection of columns.
-/

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset Matrix

/-- An MDS code is determined by the letters on any set of coordinates of
size equal to its dimension. Conversely, injectivity on every such set implies
the MDS distance bound. -/
theorem isMDSCode_iff_injOn_restrict {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) :
    IsMDSCode C ↔ ∀ S : Finset (Fin n), S.card = Module.finrank F C →
      (C : Set (Fin n → F)).InjOn S.restrict := by
  classical
  let k := Module.finrank F C
  have hk : k ≤ n := (Submodule.finrank_le C).trans_eq (Module.finrank_fin_fun F)
  constructor
  · intro h S hS
    have hd : (↑(n - k + 1 : ℕ) : ℕ∞) ≤ minDist (C : Set (Fin n → F)) := by
      apply (le_minDist_iff_hammingNorm C).mpr
      intro x hx hx0
      have hw := h x hx hx0
      change n + 1 ≤ k + hammingNorm x at hw
      exact Nat.cast_le.mpr (by omega)
    exact injOn_restrict_of_card_lt_add hd (by rw [Fintype.card_fin, hS]; change n < k + _; omega)
  · intro h x hx hx0
    by_contra! hd
    change k + hammingNorm x < n + 1 at hd
    have heq := card_filter_eq_add_hammingDist x 0
    rw [hammingDist_zero_right, Fintype.card_fin] at heq
    obtain ⟨S, hsub, hcard⟩ := exists_subset_card_eq
      (by omega : k ≤ #{i | x i = (0 : (Fin n → F)) i})
    have hrestrict := funext fun (i : S) => (mem_filter.mp (hsub i.property)).2
    exact hx0 (h S hcard hx C.zero_mem hrestrict)

/-- An injective generator presents an MDS code exactly when every selection
of k columns is linearly independent, [Roth2006], Chapter 4, Problem 4.1(1), p. 119. -/
theorem isMDSCode_range_vecMulLinear_iff {F : Type*} [Field F] [DecidableEq F]
    {n k : ℕ} (G : Matrix (Fin k) (Fin n) F) (hG : Function.Injective G.vecMulLinear) :
    IsMDSCode (LinearMap.range G.vecMulLinear) ↔
      ∀ S : Finset (Fin n), S.card = k → LinearIndependent F (fun j : S => G.col j) := by
  classical
  let C := LinearMap.range G.vecMulLinear
  have hk : Module.finrank F C = k :=
    (LinearMap.finrank_range_of_inj hG).trans (Module.finrank_fin_fun F)
  rw [isMDSCode_iff_injOn_restrict, hk]
  refine forall_congr' fun S => imp_congr_right fun hS => ?_
  let T := G.submatrix id (Subtype.val : S → Fin n)
  have hres (x : Fin k → F) : T.vecMulLinear x = S.restrict (G.vecMulLinear x) := by
    rfl
  have hinj : (C : Set (Fin n → F)).InjOn S.restrict ↔ Function.Injective T.vecMulLinear := by
    constructor
    · intro h x y hxy
      rw [hres, hres] at hxy
      exact hG (h ⟨x, rfl⟩ ⟨y, rfl⟩ hxy)
    · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      exact congrArg G.vecMulLinear (h ((hres x).trans (hxy.trans (hres y).symm)))
  rw [hinj]
  have hf : ∀ {a b : Type} [Fintype a] (f : (a → F) →ₗ[F] (b → F)),
      Function.Injective f ↔ Module.finrank F (LinearMap.range f) = Fintype.card a := by
    intro a b _ f
    have hcard : Module.finrank F (a → F) = Fintype.card a := by
      simp
    constructor
    · intro h
      exact (LinearMap.finrank_range_of_inj h).trans hcard
    · intro h
      have hdim := f.finrank_range_add_finrank_ker
      rw [h, hcard] at hdim
      exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  change Function.Injective T.vecMulLinear ↔ LinearIndependent F T.col
  have h1 : Function.Injective T.vecMulLinear ↔
      Module.finrank F (LinearMap.range T.vecMulLinear) = k := by
    simpa only [Fintype.card_fin] using hf (a := Fin k) (b := S) T.vecMulLinear
  have h2 : Function.Injective T.mulVecLin ↔
      Module.finrank F (LinearMap.range T.mulVecLin) = k := by
    simpa only [Fintype.card_coe, hS] using hf (a := S) (b := Fin k) T.mulVecLin
  rw [← Matrix.mulVec_injective_iff, ← Matrix.coe_mulVecLin, h1, h2,
    ← Matrix.mulVecLin_transpose, Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin,
    Matrix.rank_transpose]

end Cslib.Code.MacWilliamsGleason
