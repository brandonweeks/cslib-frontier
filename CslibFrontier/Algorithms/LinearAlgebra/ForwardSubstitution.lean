/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.VectorFold
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Row-oriented forward substitution

## Main definitions

* `forwardSubstituteRows` overwrites a prefix of the right-hand side, checking each pivot.
* `forwardSubstitute` processes all rows in increasing order.
* `forwardSubstituteArray` uses a flat row-major matrix and an array for the right-hand side.

## Main results

* `forwardSubstituteRows_spec` gives the solved prefix and untouched suffix after each row.
* `forwardSubstitute_spec` characterizes failure and gives uniqueness on success.
* `forwardSubstituteCounted_flops` proves the scalar operation count for a left fold.

## References

[GolubVanLoan2013], §3.1.1, Algorithm 3.1.1, p. 106. We generalize from the reals to
exact fields with decidable equality, extending the algorithm to reject zero pivots.
The finite sum specifies the dot product without fixing a rounding order.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix Finset

variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
  (L : Matrix (Fin n) (Fin n) F) (b : Fin n → F)

/-- Perform the first `k` rows of forward substitution. A zero pivot stops the loop
before division. Each step reads only earlier solution entries and the current RHS. -/
def forwardSubstituteRows : (k : ℕ) → k ≤ n → Option (Fin n → F)
  | 0, _ => some b
  | k + 1, hk => do
    let x ← forwardSubstituteRows k (Nat.le_of_succ_le hk)
    let i : Fin n := ⟨k, hk⟩
    if L i i = 0 then none
    else return Function.update x i ((x i - ∑ j ∈ Iio i, L i j * x j) / L i i)

theorem forwardSubstituteRows_zero (h : 0 ≤ n) :
    forwardSubstituteRows L b 0 h = some b := by
  rw [forwardSubstituteRows]

theorem forwardSubstituteRows_succ (k : ℕ) (hk : k + 1 ≤ n) :
    forwardSubstituteRows L b (k + 1) hk = (do
      let x ← forwardSubstituteRows L b k (Nat.le_of_succ_le hk)
      let i : Fin n := ⟨k, hk⟩
      if L i i = 0 then none
      else return Function.update x i ((x i - ∑ j ∈ Iio i, L i j * x j) / L i i)) := by
  rw [forwardSubstituteRows]

/-- Solve a lower triangular system by row-oriented forward substitution. -/
def forwardSubstitute : Option (Fin n → F) :=
  forwardSubstituteRows L b n le_rfl

omit [DecidableEq F] in
private theorem solveRow (hL : L.IsLowerTriangular) (i : Fin n) (x : Fin n → F)
    (hi : L i i ≠ 0) :
    (L *ᵥ Function.update x i ((x i - ∑ j ∈ Iio i, L i j * x j) / L i i)) i = x i := by
  let y := Function.update x i ((x i - ∑ j ∈ Iio i, L i j * x j) / L i i)
  change ∑ j, L i j * y j = x i
  rw [← sum_subset (subset_univ (insert i (Iio i))) (fun j _ hj => by
    have hij : i < j := by
      simp only [mem_insert, mem_Iio, not_or] at hj
      exact lt_of_le_of_ne (le_of_not_gt hj.2) (Ne.symm hj.1)
    rw [hL (i := i) (j := j) hij, zero_mul]), sum_insert (by simp)]
  have hsum : ∑ j ∈ Iio i, L i j * y j = ∑ j ∈ Iio i, L i j * x j :=
    sum_congr rfl fun j hj => by rw [show y j = x j from Function.update_of_ne
      (ne_of_lt (mem_Iio.mp hj)) _ _]
  rw [hsum, show y i = _ from Function.update_self .., mul_div_cancel₀ _ hi, sub_add_cancel]

/-- A failed prefix contains a zero pivot. Otherwise all processed pivots are nonzero,
the corresponding equations hold and the remaining entries still equal the input. -/
theorem forwardSubstituteRows_spec (hL : L.IsLowerTriangular) (k : ℕ) (hk : k ≤ n) :
    match forwardSubstituteRows L b k hk with
    | none => ∃ i : Fin n, i.val < k ∧ L i i = 0
    | some x => (∀ i : Fin n, i.val < k → L i i ≠ 0 ∧ (L *ᵥ x) i = b i) ∧
        ∀ i : Fin n, k ≤ i.val → x i = b i := by
  induction k with
  | zero => simp [forwardSubstituteRows]
  | succ k ih =>
    specialize ih (Nat.le_of_succ_le hk)
    rw [forwardSubstituteRows]
    let i : Fin n := ⟨k, hk⟩
    cases hx : forwardSubstituteRows L b k (Nat.le_of_succ_le hk) with
    | none =>
      rw [hx] at ih
      obtain ⟨j, hj, hz⟩ := ih
      exact ⟨j, Nat.lt_succ_of_lt hj, hz⟩
    | some x =>
      rw [hx] at ih
      obtain ⟨hp, hs⟩ := ih
      simp only [Option.bind_eq_bind, Option.bind_some, pure]
      split_ifs with hi
      · exact ⟨i, Nat.lt_succ_self k, hi⟩
      constructor
      · intro j hj
        rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with he | hlt
        · have hji : j = i := Fin.ext he
          subst j
          exact ⟨hi, (solveRow L hL i x hi).trans (hs i le_rfl)⟩
        refine ⟨(hp j hlt).1, Eq.trans ?_ (hp j hlt).2⟩
        unfold mulVec dotProduct
        apply sum_congr rfl
        intro t _
        by_cases ht : t = i
        · subst t
          simp only [hL (i := j) (j := i) hlt, zero_mul]
        rw [Function.update_of_ne ht]
      · intro j hj
        have hij : i < j := hj
        rw [Function.update_of_ne hij.ne', hs j (Nat.le_of_succ_le hj)]

/-- On a lower triangular input, rejection certifies singularity. On success the
matrix is nonsingular and the result uniquely solves the system. -/
theorem forwardSubstitute_spec (hL : L.IsLowerTriangular) :
    match forwardSubstitute L b with
    | none => L.det = 0
    | some x => L.det ≠ 0 ∧ ∀ y, L *ᵥ y = b ↔ y = x := by
  have h := forwardSubstituteRows_spec L b hL n le_rfl
  unfold forwardSubstitute
  cases hx : forwardSubstituteRows L b n le_rfl with
  | none =>
    rw [hx] at h
    obtain ⟨i, _, hi⟩ := h
    exact Classical.byContradiction fun hd => hL.det_ne_zero_iff.mp hd i hi
  | some x =>
    rw [hx] at h
    obtain ⟨hp, _⟩ := h
    have hd := hL.det_ne_zero_iff.mpr fun i => (hp i i.isLt).1
    have hu := L.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
    have he : L *ᵥ x = b := funext fun i => (hp i i.isLt).2
    exact ⟨hd, fun y => ⟨fun hy => mulVec_injective_of_isUnit hu (hy.trans he.symm),
      fun hy => hy.symm ▸ he⟩⟩

variable {q : ℕ} (B : Matrix (Fin n) (Fin q) F)

/-- Solve each right-hand side independently and retain the computed columns.
With no columns to solve there is no pivot test. -/
def forwardSubstituteMany : Option (Matrix (Fin n) (Fin q) F) :=
  let cols := Vector.ofFn fun j => forwardSubstitute L (B.col j)
  if ∀ j : Fin q, cols[j.val].isSome then
    some (Matrix.of fun i j => cols[j.val].getD 0 i)
  else none

/-- A successful result is the unique matrix solution. Rejection certifies both
singularity and the presence of at least one right-hand side. -/
theorem forwardSubstituteMany_spec (hl : L.IsLowerTriangular) :
    match forwardSubstituteMany L B with
    | none => q ≠ 0 ∧ L.det = 0
    | some X => (q ≠ 0 → L.det ≠ 0) ∧ ∀ Y, L * Y = B ↔ Y = X := by
  unfold forwardSubstituteMany
  simp only [Vector.getElem_ofFn]
  by_cases h : ∀ j, (forwardSubstitute L (B.col j)).isSome
  · rw [ite_eq_left h]
    have hc (j : Fin q) := forwardSubstitute_spec L (B.col j) hl
    constructor
    · intro hq
      let j : Fin q := ⟨0, Nat.pos_of_ne_zero hq⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h j)
      specialize hc j
      rw [hx] at hc
      exact hc.1
    intro Y
    have hs (j : Fin q) : L *ᵥ Y.col j = B.col j ↔
        Y.col j = (forwardSubstitute L (B.col j)).getD 0 := by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h j)
      specialize hc j
      rw [hx] at hc ⊢
      exact hc.2 _
    constructor
    · intro he
      ext i j
      exact congrFun ((hs j).mp (congrArg (fun M => Matrix.col M j) he)) i
    · intro he
      subst Y
      ext i j
      exact congrFun ((hs j).mpr rfl) i
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    have hc := forwardSubstitute_spec L (B.col j) hl
    rw [Option.not_isSome_iff_eq_none.mp hj] at hc
    exact ⟨(Fin.pos j).ne', hc⟩

end Cslib.LinearAlgebra

/-! ## Scalar operation counts

Accumulate from the first product, left to right. Tests, indexing and updates are
outside this model. Only successful runs report counts.
-/

namespace Cslib.LinearAlgebra

open Finset Matrix

variable {F : Type*} [Field F] {n : ℕ}

private def countedDot (a x : Fin n → F) (k : ℕ) (h : k < n) : FlopCount F :=
  let i := (0 : Fin (k + 1)).castLE h
  let d := dotPrefix (fun j : Fin k => a (j.succ.castLE h))
    (fun j => x (j.succ.castLE h)) (a i * x i) k le_rfl
  { d with muls := d.muls + 1 }

private theorem dot_eq (a x : Fin n → F) (k : ℕ) (h : k < n) :
    countedDot a x k h = ⟨∑ j : Fin (k + 1), a (j.castLE h) * x (j.castLE h), k + 1, k, 0⟩ := by
  simp only [countedDot, dotPrefix_eq, Fin.sum_univ_succ]
  rfl

private def residual (a x : Fin n → F) (b : F) : (k : ℕ) → k < n → FlopCount F
  | 0, _ => ⟨b, 0, 0, 0⟩
  | k + 1, h =>
    let d := countedDot a x k (Nat.lt_of_succ_lt h)
    ⟨b - d.value, d.muls, d.adds + 1, d.divs⟩

private theorem residual_eq (a x : Fin n → F) (b : F) (k : ℕ) (h : k < n) :
    residual a x b k h = ⟨b - ∑ j ∈ Iio (⟨k, h⟩ : Fin n), a j * x j, k, k, 0⟩ := by
  cases k with
  | zero =>
    have he : Iio (⟨0, h⟩ : Fin n) = ∅ := by ext j; simp [Fin.lt_def]
    simp [residual, he]
  | succ k =>
    have le : k + 1 ≤ n := h.le
    have hs : ∑ j : Fin (k + 1), a (j.castLE le) * x (j.castLE le) =
        ∑ j ∈ Iio (⟨k + 1, h⟩ : Fin n), a j * x j := by
      refine sum_bij (fun j _ => j.castLE le) (fun j _ => mem_Iio.mpr j.isLt)
        (fun _ _ _ _ he => Fin.ext (congrArg (@Fin.val n) he)) ?_ (fun _ _ => rfl)
      exact fun j hj => ⟨⟨j.val, (mem_Iio.mp hj : j < (⟨k + 1, h⟩ : Fin n))⟩, mem_univ _, rfl⟩
    rw [residual, dot_eq, hs]

variable [DecidableEq F] (L : Matrix (Fin n) (Fin n) F) (b : Fin n → F)

private def solveBuffer {α : Type*} (read : α → Fin n → F)
    (write : α → Fin n → F → α) (buf : α) :
    (k : ℕ) → k ≤ n → Option (FlopCount α)
  | 0, _ => some ⟨buf, 0, 0, 0⟩
  | k + 1, h => do
    let s ← solveBuffer read write buf k (Nat.le_of_succ_le h)
    let i : Fin n := ⟨k, h⟩
    if L i i = 0 then none
    else
      let x := read s.value
      let r := residual (L i) x (x i) k h
      return ⟨write s.value i (r.value / L i i), s.muls + r.muls,
        s.adds + r.adds, s.divs + r.divs + 1⟩

/-- Run the checked row loop, accumulating scalar operation counts on success. -/
def forwardSubstituteCounted : (k : ℕ) → k ≤ n → Option (FlopCount (Fin n → F)) :=
  solveBuffer L id Function.update b

/-- Run the same loop on a read-only row-major matrix and an updatable right-hand
side. The lengths and the indices certify access bounds. Physical buffer reuse
depends on runtime ownership. -/
def forwardSubstituteArray (a : Vector F (n * n)) (v : Vector F n) :
    (k : ℕ) → k ≤ n → Option (FlopCount (Vector F n)) :=
  solveBuffer (Matrix.of fun i j => a.get (finProdFinEquiv (i, j))) Vector.get
    (fun w i z => w.set i.val z i.isLt) v

/-- Reading the array result recovers the functional loop with identical operation
counts, for every prefix and even when a zero pivot aborts the solve. -/
theorem forwardSubstituteArray_eq (a : Vector F (n * n)) (v : Vector F n)
    (k : ℕ) (h : k ≤ n) :
    (forwardSubstituteArray a v k h).map
      (fun s => FlopCount.mk s.value.get s.muls s.adds s.divs) =
    forwardSubstituteCounted (Matrix.of fun i j => a.get (finProdFinEquiv (i, j)))
      v.get k h := by
  unfold forwardSubstituteArray forwardSubstituteCounted
  induction k with
  | zero => rfl
  | succ k ih =>
    conv_rhs => rw [solveBuffer, ← ih]
    rw [solveBuffer]
    cases solveBuffer (Matrix.of fun i j : Fin n => a.get (finProdFinEquiv (i, j)))
        Vector.get (fun w i z => w.set i.val z i.isLt) v k (Nat.le_of_succ_le h) with
    | none => rfl
    | some s =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, pure, id_eq]
      split_ifs
      · rfl
      have hw (i : Fin n) (z : F) :
          (s.value.set i.val z i.isLt).get = Function.update s.value.get i z := by
        funext j
        change (s.value.set i.val z i.isLt)[j.val] = _
        rw [Vector.getElem_set, Function.update_apply]
        simp only [Fin.ext_iff, eq_comm]
        rfl
      rw [Option.map_some, hw ⟨k, h⟩]

/-- On every prefix the counted computation agrees with the exact solver, including
failure. A successful prefix uses one multiplication and one additive operation per
strictly lower entry, and one division per row. -/
theorem forwardSubstituteCounted_eq (k : ℕ) (h : k ≤ n) :
    forwardSubstituteCounted L b k h = (forwardSubstituteRows L b k h).map
      (fun x => ⟨x, k.choose 2, k.choose 2, k⟩) := by
  unfold forwardSubstituteCounted
  induction k with
  | zero => simp [solveBuffer, forwardSubstituteRows]
  | succ k ih =>
    rw [solveBuffer, forwardSubstituteRows, ih]
    cases forwardSubstituteRows L b k (Nat.le_of_succ_le h) with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, pure, id_eq]
      split_ifs
      · rfl
      rw [residual_eq, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm k (k.choose 2)]
      rfl

/-- The nonsingular lower triangular solve uses exactly `n²` scalar operations. -/
theorem forwardSubstituteCounted_flops (hL : L.IsLowerTriangular) (hd : L.det ≠ 0) :
    ∃ s, forwardSubstituteCounted L b n le_rfl = some s ∧ L *ᵥ s.value = b ∧
      s.muls = n * (n - 1) / 2 ∧ s.adds = n * (n - 1) / 2 ∧ s.divs = n ∧
      s.muls + s.adds + s.divs = n ^ 2 := by
  have hs := forwardSubstitute_spec L b hL
  rw [forwardSubstituteCounted_eq]
  change ∃ s, (forwardSubstitute L b).map _ = some s ∧ _
  cases he : forwardSubstitute L b with
  | none => rw [he] at hs; exact (hd hs).elim
  | some x =>
    rw [he] at hs
    refine ⟨_, rfl, (hs.2 x).mpr rfl, Nat.choose_two_right n, Nat.choose_two_right n, rfl, ?_⟩
    change n.choose 2 + n.choose 2 + n = n ^ 2
    rw [← two_mul, Nat.two_mul_choose_two, sq]
    cases n with
    | zero => rfl
    | succ k => exact (Nat.mul_succ _ k).symm

private example :
    (forwardSubstituteArray (#v[2, 0, 3, 4] : Vector ℚ (2 * 2)) #v[6, 5] 2 le_rfl).map
      (fun s => s.value) = some #v[3, -1] := by
  decide +kernel

private example :
    (forwardSubstituteCounted !![(2 : ℚ), 0; 3, 4] ![6, 5] 2 le_rfl).map
      (fun s => s.muls + s.adds + s.divs) = some 4 := by
  decide +kernel

private example : (forwardSubstitute (0 : Matrix (Fin 0) (Fin 0) ℚ) 0).isSome := by
  decide

private example : (forwardSubstitute !![(2 : ℚ)] ![6]).map (· 0) = some 3 := by
  decide +kernel

private example :
    (forwardSubstitute !![(2 : ℚ), 0; 3, 4] ![6, 5]).map (fun x => (x 0, x 1)) =
      some (3, -1) := by
  decide +kernel

private example :
    (forwardSubstitute !![(2 : ℚ), 0; 3, 0] ![6, 5]).isNone := by
  decide

end Cslib.LinearAlgebra
