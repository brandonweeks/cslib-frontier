/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.ParityCheck

/-!
# Subfield subcodes

For a field extension `E / F` and a code `C` over `E`, the subfield subcode `C ∩ F ^ ι` consists
of the words over `F` that lie in `C`. It keeps at least the minimum distance of `C`. Its
dimension is at least `N - m (N - K)`, where `N` is the length, `K = dim_E C` and `m = [E : F]`
[Roth2006], Problem 5.27. A parity-check matrix over `F` is obtained by writing each entry of a
parity-check matrix of `C` in coordinates over a basis of `E / F` [Roth2006], (5.9).

## Main definitions

* `Cslib.Code.subfieldSubcode`: the subfield subcode `C ∩ F ^ ι`.
* `Cslib.Code.expandMatrix`: a matrix over `E` with each entry expanded in a basis of `E / F`.

## Main results

* `Cslib.Code.minDist_le_minDist_subfieldSubcode`: the minimum distance does not decrease.
* `Cslib.Code.sub_le_finrank_subfieldSubcode`: `N - m (N - K) ≤ dim_F (C ∩ F ^ ι)`.
* `Cslib.Code.parityCheckCode_expandMatrix`: the expanded matrix is a parity-check matrix of
  the subfield subcode.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §5.5 and Problem 5.27][Roth2006]
-/

public section

namespace Cslib.Code

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E]

variable (F) in
/-- The *subfield subcode* `C ∩ F ^ ι` of a code `C` over an extension field `E`: the words over
`F` whose image in `E ^ ι` lies in `C`. -/
noncomputable def subfieldSubcode (C : Submodule E (ι → E)) : Submodule F (ι → F) :=
  (C.restrictScalars F).comap (LinearMap.compLeft (Algebra.linearMap F E) ι)

theorem mem_subfieldSubcode {C : Submodule E (ι → E)} {x : ι → F} :
    x ∈ subfieldSubcode F C ↔ (fun i => algebraMap F E (x i)) ∈ C := Iff.rfl

/-- A subfield subcode has at least the minimum distance of the code. -/
theorem minDist_le_minDist_subfieldSubcode [Fintype ι] [DecidableEq F] [DecidableEq E]
    (C : Submodule E (ι → E)) :
    minDist (C : Set (ι → E)) ≤ minDist (subfieldSubcode F C : Set (ι → F)) := by
  rw [← minDist_image_piMap (f := fun _ => algebraMap F E) (fun _ => (algebraMap F E).injective)]
  exact minDist_anti fun _ ⟨x, hx, hxy⟩ => hxy ▸ hx

/-- The dimension of a subfield subcode is at least `N - m (N - K)`, where `N` is the length,
`K` the dimension of `C` over `E` and `m = [E : F]`. -/
theorem sub_le_finrank_subfieldSubcode [Fintype ι] [FiniteDimensional F E]
    (C : Submodule E (ι → E)) :
    Fintype.card ι - Module.finrank F E * (Fintype.card ι - Module.finrank E C) ≤
      Module.finrank F (subfieldSubcode F C) := by
  set f : (ι → F) →ₗ[F] (ι → E) ⧸ C :=
    (C.mkQ.restrictScalars F).comp (LinearMap.compLeft (Algebra.linearMap F E) ι)
  have hker : LinearMap.ker f = subfieldSubcode F C := by
    ext x
    simp [f, subfieldSubcode, Submodule.Quotient.mk_eq_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hQ : Module.finrank F ((ι → E) ⧸ C) =
      Module.finrank F E * (Fintype.card ι - Module.finrank E C) := by
    rw [← Module.finrank_mul_finrank F E]
    congr 1
    have := Submodule.finrank_quotient_add_finrank C
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  have hle : Module.finrank F (LinearMap.range f) ≤ Module.finrank F ((ι → E) ⧸ C) :=
    Submodule.finrank_le _
  rw [hker, Module.finrank_fintype_fun_eq_card] at hrn
  omega

/-- The expansion of a matrix over `E` into a matrix over `F`: each entry is replaced by the
column of its coordinates in the basis `b`, so that row `i` becomes the rows `(i, l)`. -/
@[expose] noncomputable def expandMatrix {κ m : Type*} (b : Module.Basis m F E)
    (H : Matrix κ ι E) : Matrix (κ × m) ι F :=
  Matrix.of fun p j => b.repr (H p.1 j) p.2

/-- The expanded matrix is a parity-check matrix of the subfield subcode. -/
theorem parityCheckCode_expandMatrix [Fintype ι] {κ m : Type*} (b : Module.Basis m F E)
    (H : Matrix κ ι E) :
    parityCheckCode (expandMatrix b H) = subfieldSubcode F (parityCheckCode H) := by
  ext x
  simp only [mem_subfieldSubcode, parityCheckCode, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    funext_iff, Pi.zero_apply, Prod.forall, Matrix.mulVec, dotProduct, expandMatrix,
    Matrix.of_apply]
  refine forall_congr' fun i => ?_
  have h : ∑ j, H i j * algebraMap F E (x j) = ∑ j, x j • H i j := by
    simp only [Algebra.smul_def, mul_comm]
  rw [h, ← b.forall_coord_eq_zero_iff]
  simp only [map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul, mul_comm]

end Cslib.Code
