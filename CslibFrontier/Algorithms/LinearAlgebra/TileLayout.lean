/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Ring

/-!
# Column-major tile packing

[GolubVanLoan2013], §1.5.3, pp. 45–46 and P1.5.3, p. 48.
There are R block rows and C block columns. Every tile has h rows and w
columns. In column-major address pairs the column index comes first.
The tiles themselves are also in column-major order.
-/

public section

namespace Cslib.LinearAlgebra

variable {α : Type*} {R C h w : ℕ}

/-- The permutation from a packed address to the source address. Reorder
(block column, block row, local column, local row) into the two global indices. -/
def tileSource (R C h w : ℕ) :
    Fin (C * R * (w * h)) ≃ Fin (C * w * (R * h)) :=
  finProdFinEquiv.symm.trans <|
    (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans <|
      (Equiv.prodProdProdComm (Fin C) (Fin R) (Fin w) (Fin h)).trans <|
        (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

/-- In a given tile, the source stride is one down a column and R h along a row. -/
theorem tileSource_apply (j : Fin C) (i : Fin R) (v : Fin w) (u : Fin h) :
    tileSource R C h w
        (finProdFinEquiv (finProdFinEquiv (j, i), finProdFinEquiv (v, u))) =
      finProdFinEquiv (finProdFinEquiv (j, v), finProdFinEquiv (i, u)) := by
  simp [tileSource, Equiv.prodProdProdComm]

/-- P1.5.3. Gather the source into consecutive tiles. The inverse permutation
recovers the original flat vector even when a dimension is zero. -/
def packTiles (R C h w : ℕ) :
    Vector α (C * w * (R * h)) ≃ Vector α (C * R * (w * h)) where
  toFun a := Vector.ofFn fun i => a.get (tileSource R C h w i)
  invFun b := Vector.ofFn fun j => b.get ((tileSource R C h w).symm j)
  left_inv a := by
    ext i hi
    rw [Vector.getElem_ofFn]
    change (Vector.ofFn _)[((tileSource R C h w).symm ⟨i, hi⟩).val] = _
    rw [Vector.getElem_ofFn]
    simp [Vector.get]
  right_inv b := by
    ext i hi
    rw [Vector.getElem_ofFn]
    change (Vector.ofFn _)[(tileSource R C h w ⟨i, hi⟩).val] = _
    rw [Vector.getElem_ofFn]
    simp [Vector.get]

/-- The packed entry at local row u and column v is the corresponding global entry. -/
theorem packTiles_get (a : Vector α (C * w * (R * h)))
    (j : Fin C) (i : Fin R) (v : Fin w) (u : Fin h) :
    (packTiles R C h w a).get
        (finProdFinEquiv (finProdFinEquiv (j, i), finProdFinEquiv (v, u))) =
      a.get (finProdFinEquiv (finProdFinEquiv (j, v), finProdFinEquiv (i, u))) := by
  rw [← tileSource_apply j i v u]
  exact Vector.getElem_ofFn (f := fun p => a.get (tileSource R C h w p))
    (finProdFinEquiv (finProdFinEquiv (j, i), finProdFinEquiv (v, u))).isLt

/-- Each tile occupies the half-open interval beginning at its block index times
the tile area. Every offset in the interval occurs exactly once. -/
theorem tileOffsets (j : Fin C) (i : Fin R) (p : ℕ) :
    (∃! t : Fin (w * h), (finProdFinEquiv (finProdFinEquiv (j, i), t)).val = p) ↔
      w * h * (i.val + R * j.val) ≤ p ∧ p < w * h * (i.val + R * j.val + 1) := by
  rw [Nat.mul_add_one]
  constructor
  · rintro ⟨t, rfl, _⟩
    change _ ≤ t.val + w * h * (i.val + R * j.val) ∧
      t.val + w * h * (i.val + R * j.val) < _
    omega
  · rintro ⟨hl, hu⟩
    refine ⟨⟨p - w * h * (i.val + R * j.val), by omega⟩, ?_, ?_⟩
    · exact Nat.sub_add_cancel hl
    · intro t ht
      apply Fin.ext
      change t.val + w * h * (i.val + R * j.val) = p at ht
      exact Nat.eq_sub_of_add_eq ht

/-- Distinct block indices cannot share an address, including at the last
element of a tile. -/
theorem tileOffsets_disjoint {b b' : Fin (C * R)} (hb : b ≠ b') (t t' : Fin (w * h)) :
    finProdFinEquiv (b, t) ≠ finProdFinEquiv (b', t') :=
  fun e => hb (congrArg Prod.fst (finProdFinEquiv.injective e))

/-- In the original column-major matrix the distance between consecutive
local columns is the full height. In each packed tile it is just h. -/
theorem tile_column_stride (j : Fin C) (i : Fin R) (v : Fin w) (u : Fin h) :
    let addr := fun t : Fin (w + 1) =>
      finProdFinEquiv (finProdFinEquiv (j, i), finProdFinEquiv (t, u))
    let src := tileSource R C h (w + 1)
    (addr v.succ).val = (addr v.castSucc).val + h ∧
      (src (addr v.succ)).val = (src (addr v.castSucc)).val + R * h := by
  dsimp only
  rw [tileSource_apply, tileSource_apply]
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_succ, Fin.val_castSucc]
  constructor <;> ring

/-- Consecutive rows within a column have unit stride in both layouts. -/
theorem tile_row_stride (j : Fin C) (i : Fin R) (v : Fin w) (u : Fin h) :
    let addr := fun t : Fin (h + 1) =>
      finProdFinEquiv (finProdFinEquiv (j, i), finProdFinEquiv (v, t))
    let src := tileSource R C (h + 1) w
    (addr u.succ).val = (addr u.castSucc).val + 1 ∧
      (src (addr u.succ)).val = (src (addr u.castSucc)).val + 1 := by
  dsimp only
  rw [tileSource_apply, tileSource_apply]
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_succ, Fin.val_castSucc]
  constructor <;> ring

end Cslib.LinearAlgebra
