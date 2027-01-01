/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (execution tests)

public import CslibFrontier.Algorithms.LinearAlgebra.PartialPivot
public meta import CslibFrontier.Algorithms.LinearAlgebra.PartialPivot
public import CslibFrontier.Algorithms.LinearAlgebra.PivotSolve
public meta import CslibFrontier.Algorithms.LinearAlgebra.PivotSolve
public import CslibFrontier.Algorithms.Lean.Query.Arith.LUFactorNorm
public meta import CslibFrontier.Algorithms.Lean.Query.Arith.LUFactorNorm
public import CslibFrontier.Algorithms.Lean.Query.Arith.PowerUpdate
public meta import CslibFrontier.Algorithms.Lean.Query.Arith.PowerUpdate
public import CslibFrontier.Algorithms.LinearAlgebra.StructuredGaxpy
public meta import CslibFrontier.Algorithms.LinearAlgebra.StructuredGaxpy
public import CslibFrontier.Algorithms.Lean.Query.Arith.HermitianAction
public meta import CslibFrontier.Algorithms.Lean.Query.Arith.HermitianAction
public import CslibFrontier.Algorithms.LinearAlgebra.SymmetricStorage
public meta import CslibFrontier.Algorithms.LinearAlgebra.SymmetricStorage
public import CslibFrontier.Algorithms.LinearAlgebra.VectorizedSolve
public meta import CslibFrontier.Algorithms.LinearAlgebra.VectorizedSolve
public import CslibFrontier.Algorithms.LinearAlgebra.RectangularSolve
public meta import CslibFrontier.Algorithms.LinearAlgebra.RectangularSolve
public import CslibFrontier.Algorithms.LinearAlgebra.BlockSolve
public meta import CslibFrontier.Algorithms.LinearAlgebra.BlockSolve
public import CslibFrontier.Algorithms.LinearAlgebra.ShiftedChain
public meta import CslibFrontier.Algorithms.LinearAlgebra.ShiftedChain
public import CslibFrontier.Algorithms.LinearAlgebra.ShiftedPair
public meta import CslibFrontier.Algorithms.LinearAlgebra.ShiftedPair
public import CslibFrontier.Algorithms.LinearAlgebra.ColumnSolve
public meta import CslibFrontier.Algorithms.LinearAlgebra.ColumnSolve

public import CslibFrontier.Algorithms.LinearAlgebra.TwoSidedSolve
public meta import CslibFrontier.Algorithms.LinearAlgebra.TwoSidedSolve
public import CslibFrontier.Algorithms.LinearAlgebra.UpperKernel
public meta import CslibFrontier.Algorithms.LinearAlgebra.UpperKernel
public import CslibFrontier.Algorithms.LinearAlgebra.BandGaxpy
public meta import CslibFrontier.Algorithms.LinearAlgebra.BandGaxpy
public import CslibFrontier.Algorithms.Lean.Query.Arith.TriangularProduct
public meta import CslibFrontier.Algorithms.Lean.Query.Arith.TriangularProduct
public import CslibFrontier.Algorithms.Lean.Query.Arith.ShiftProduct
public meta import CslibFrontier.Algorithms.Lean.Query.Arith.ShiftProduct
public import CslibFrontier.Algorithms.Lean.Query.Arith.Contraction
public meta import CslibFrontier.Algorithms.Lean.Query.Arith.Contraction
public import CslibFrontier.Algorithms.Lean.Query.Arith.ComplexMatrix

public import CslibFrontier.Algorithms.Lean.Query.Arith.RankOnePower
public meta import CslibFrontier.Algorithms.Lean.Query.Arith.RankOnePower
public import CslibFrontier.Algorithms.LinearAlgebra.BlockLU
public meta import CslibFrontier.Algorithms.LinearAlgebra.BlockLU
public import CslibFrontier.Algorithms.LinearAlgebra.Gaxpy
public meta import CslibFrontier.Algorithms.LinearAlgebra.Gaxpy
public import CslibFrontier.Algorithms.LinearAlgebra.VectorTraffic
public meta import CslibFrontier.Algorithms.LinearAlgebra.VectorTraffic
public import CslibFrontier.Algorithms.LinearAlgebra.TileLayout
public meta import CslibFrontier.Algorithms.LinearAlgebra.TileLayout
public import CslibFrontier.Algorithms.LinearAlgebra.TridiagonalGaxpy
public meta import CslibFrontier.Algorithms.LinearAlgebra.TridiagonalGaxpy

/-!
# Execution checks for dense linear algebra

The examples exercise the compiled rational algorithms, separately from their proofs.
-/

-- This test module contains only executable checks.
set_option linter.hashCommand false
set_option linter.privateModule false

open Cslib.LinearAlgebra
open Cslib.Query

-- The top block has upper rows [2, 1] and [0, 3]. The bottom row
-- [6, 15] gives multipliers 3 and (15 - 3)/3 = 4.
#guard match panelLU !![(2 : ℚ), 1; 4, 5] !![6, 15] with
  | none => false
  | some P => P (.inr 0) 0 == 3 && P (.inr 0) 1 == 4 && P (.inl 1) 0 == 2

#guard (panelLU !![(1 : ℚ), 2; 3, 6] !![1, 1]).isNone
#guard (gaxpyColumns !![(1 : ℚ), 2; 3, 6] 2 le_rfl).isSome
#guard (gaxpyColumns !![(0 : ℚ), 1; 1, 0] 2 le_rfl).isNone

#guard match forwardSubstituteMany !![(2 : ℚ), 0; 3, 1] !![4, 6; 8, 10] with
  | none => false
  | some X => X 0 0 == 2 && X 1 0 == 2 && X 0 1 == 3 && X 1 1 == 1

#guard (forwardSubstituteMany !![(0 : ℚ)] (0 : Matrix (Fin 1) (Fin 0) ℚ)).isSome
#guard (forwardSubstituteMany !![(0 : ℚ)] !![0]).isNone

-- Width two followed by a one-row base case. The trailing pivot is zero.
#guard match blockLU 2 (by decide) !![(2 : ℚ), 1, 1; 4, 5, 5; 6, 15, 15] with
  | none => false
  | some T => T.lower 2 1 == 4 && T.upper 1 2 == 3 && T.upper 2 2 == 0

#guard (blockLU 1 (by decide) !![(1 : ℚ), 2, 3; 2, 4, 7; 3, 5, 3]).isNone
#guard (blockLU 1 (by decide) (0 : Matrix (Fin 0) (Fin 0) ℚ)).isSome
-- Even though 0 = I * 0, a proper zero pivot prevents a panel division.
#guard (blockLU 1 (by decide) (0 : Matrix (Fin 2) (Fin 2) ℚ)).isNone

-- The matrix and vector on p. 5 with a nonzero initial accumulator.
#guard
  let A := !![1, 2; 3, 4; 5, 6]
  let x := ![7, 8]
  let y := #v[1, 2, 3]
  let rows := rowGaxpy A x y 3 le_rfl
  let cols := columnGaxpy A x y 2 le_rfl
  rows.eval FlopQuery.honest == #v[24, 55, 86] &&
    cols.eval FlopQuery.honest == rows.eval FlopQuery.honest &&
    rows.cost FlopQuery.honest (FlopQuery.weight 0 1 0) == 6 &&
    cols.cost FlopQuery.honest (FlopQuery.weight 1 0 0) == 6

#guard (rowGaxpy (0 : Matrix (Fin 1) (Fin 0) ℕ) 0 #v[7] 1 le_rfl).eval FlopQuery.honest == #v[7]
#guard (columnGaxpy (0 : Matrix (Fin 0) (Fin 2) ℕ) 0 #v[] 2 le_rfl).cost
  FlopQuery.honest (FlopQuery.weight 1 0 0) == 0

#guard
  let A := !![1, 2; 3, 4]
  let B := !![5, 6, 7; 8, 9, 10]
  let C := !![1, 1, 1; 2, 2, 2]
  let rows := ijkUpdate A B C 2 le_rfl
  let cols := saxpyUpdate A B C 3 le_rfl
  let outer := outerUpdate A B C 2 le_rfl
  rows.eval FlopQuery.honest == #v[#v[22, 25, 28], #v[49, 56, 63]] &&
    outer.eval FlopQuery.honest == rows.eval FlopQuery.honest &&
    cols.eval FlopQuery.honest == #v[#v[22, 49], #v[25, 56], #v[28, 63]] &&
    cols.cost FlopQuery.honest (FlopQuery.weight 0 1 0) == 12 &&
    rows.cost FlopQuery.honest (FlopQuery.weight 1 0 0) == 12 &&
    outer.cost FlopQuery.honest (FlopQuery.weight 0 1 0) == 12

#guard
  let s := outerUpdate (0 : Matrix (Fin 1) (Fin 0) ℕ) 0 !![9] 0 le_rfl
  s.eval FlopQuery.honest == #v[#v[9]] && s.cost FlopQuery.honest (FlopQuery.weight 0 1 0) == 0 &&
    s.cost FlopQuery.honest (FlopQuery.weight 1 0 0) == 0

#guard
  let A := !![(1 : ℕ), 2; 3, 4]
  let x := #v[2, 3]
  let y := #v[5, 6]
  (registerGaxpy A x y).eval VectorTransfer.honest == #v[13, 24] &&
    (registerGaxpy A x y).cost VectorTransfer.honest (VectorTransfer.weight 1 1) == 5 &&
    (registerRankOne A x y).eval VectorTransfer.honest == #v[#v[11, 15], #v[17, 22]] &&
    (registerRankOne A x y).cost VectorTransfer.honest (VectorTransfer.weight 1 1) == 6

#guard
  let a := #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let b := packTiles 2 1 2 3 a
  b == #v[0, 1, 4, 5, 8, 9, 2, 3, 6, 7, 10, 11] && (packTiles 2 1 2 3).symm b == a

#guard (packTiles 0 2 3 4 (#v[] : Vector ℕ 0)).size == 0

#guard packTiles 2 2 1 2 #v[0, 1, 2, 3, 4, 5, 6, 7] == #v[0, 2, 1, 3, 4, 6, 5, 7]

#guard
  let t := tridiagonalGaxpy #v[2, 3] #v[1, 4, 6] #v[7, 8] #v[1, 2, 3] #v[10, 11, 12]
  t.eval ArithQuery.honest == #v[25, 45, 36] &&
    t.cost ArithQuery.honest (ArithQuery.weight 0 1) == 7 &&
    t.cost ArithQuery.honest (ArithQuery.weight 1 0) == 7

#guard (tridiagonalGaxpy #v[] #v[3] #v[] #v[4] #v[5]).eval ArithQuery.honest == #v[17]
#guard (tridiagonalGaxpy #v[] (#v[] : Vector ℕ 0) #v[] #v[] #v[]).cost
  ArithQuery.honest (ArithQuery.weight 0 1) == 0

#guard
  let a : Matrix (Fin 1) (Fin 3) ℕ := 0
  let b : Matrix (Fin 3) (Fin 1) ℕ := 0
  let c : Matrix (Fin 1) (Fin 3) ℕ := 0
  let ab := ijkUpdate a b 0 1 le_rfl
  let bc := ijkUpdate b c 0 3 le_rfl
  let abc := ijkUpdate (a * b) c 0 1 le_rfl
  let ac := ijkUpdate a (b * c) 0 1 le_rfl
  ab.cost FlopQuery.honest (FlopQuery.weight 1 1 0) +
      abc.cost FlopQuery.honest (FlopQuery.weight 1 1 0) == 12 &&
    bc.cost FlopQuery.honest (FlopQuery.weight 1 1 0) +
      ac.cost FlopQuery.honest (FlopQuery.weight 1 1 0) == 36

#guard
  let a : Matrix (Fin 2) (Fin 0) ℕ := 0
  let b : Matrix (Fin 0) (Fin 2) ℕ := 0
  (ijkUpdate a b 0 2 le_rfl).cost FlopQuery.honest (FlopQuery.weight 1 0 0) == 0

open Cslib.Query in
example (n : ℕ) (A B C D : Matrix (Fin n) (Fin n) ℝ) :
    (complexMulGauss A B C D).cost ArithQuery.honest (ArithQuery.weight 0 1) = 3 :=
  complexMulGauss_cost _ 0 1 A B C D

open Cslib.Query in
example (X Y : Matrix (Fin 0) (Fin 0) ℂ) :
    (complexMulGauss (X.map Complex.re) (X.map Complex.im)
      (Y.map Complex.re) (Y.map Complex.im)).eval ArithQuery.honest = (0, 0) := by
  rw [complexMulGauss_eval_matrix]
  exact Subsingleton.elim _ _

open Cslib.Query in
#guard
  let a : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j => 2 * i.val + j.val + 1
  let g := tripleContraction a a a a
  g.cost ArithQuery.honest (ArithQuery.weight 1 1) == 44 &&
    g.eval ArithQuery.honest 0 1 == 3540

open Cslib.Query in
#guard
  let a : Matrix (Fin 0) (Fin 0) ℕ := 0
  (tripleContraction a a a a).cost ArithQuery.honest (ArithQuery.weight 1 1) == 0

open Cslib.Query in
#guard
  let a : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => 2 * (i.val : ℤ) + j.val + 1
  let u := shiftProductMulVec a (Pi.single 0 1) [1, 2]
  u.eval ArithQuery.honest 0 == 6 && u.eval ArithQuery.honest 1 == 6 &&
    u.cost ArithQuery.honest (ArithQuery.weight 1 1) == 16

open Cslib.Query in
#guard
  let a : Matrix (Fin 1) (Fin 1) ℤ := 0
  (shiftProductMulVec a (Pi.single 0 1) []).eval ArithQuery.honest 0 == 1

open Cslib.Query in
#guard
  let x := ![(1 : ℤ), 2]
  let y := ![(3 : ℤ), 4]
  let p := rankOnePower x y 3
  let z := p.eval ArithQuery.honest
  z 0 1 == 484 && z 1 0 == 726 && p.cost ArithQuery.honest (ArithQuery.weight 1 1) == 15

open Cslib.Query in
#guard ((rankOnePower ![(0 : ℤ)] ![0] 0).eval ArithQuery.honest) 0 0 == 1

open Cslib.Query in
#guard (rankOnePower (0 : Fin 0 → ℤ) 0 3).cost ArithQuery.honest (ArithQuery.weight 1 1) == 6

open Cslib.Query in
#guard
  let a : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => if i ≤ j then j.val + 1 else 0
  let c : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ _ => 3
  let t := triangularProductUpdate a a c
  t.eval ArithQuery.honest 0 1 == 9 && t.eval ArithQuery.honest 1 0 == 3 &&
    t.cost ArithQuery.honest (ArithQuery.weight 1 1) == 8

open Cslib.Query in
#guard
  let a : Matrix (Fin 0) (Fin 0) ℤ := 0
  (triangularProductUpdate a a a).cost ArithQuery.honest (ArithQuery.weight 1 1) == 0

#guard
  let b := #v[#v[99, 1, 4], #v[2, 5, 8], #v[6, 9, 99]]
  let t := bandGaxpy 1 1 b #v[1, 2, 3] #v[10, 11, 12] 3 le_rfl
  t.eval ArithQuery.honest == #v[15, 43, 55] &&
    t.cost ArithQuery.honest (ArithQuery.weight 0 1) == 7 &&
    t.cost ArithQuery.honest (ArithQuery.weight 1 0) == 7

#guard (bandGaxpy 0 0 #v[#v[2]] #v[4] #v[5] 1 le_rfl).eval ArithQuery.honest == #v[13]
#guard (bandGaxpy 2 3 #v[] (#v[] : Vector ℕ 0) #v[] 0 le_rfl).cost
  ArithQuery.honest (ArithQuery.weight 0 1) == 0

#guard
  let t := bandGaxpy 0 0 #v[#v[4], #v[99], #v[99]] #v[2, 3, 4] #v[1] 3 le_rfl
  t.eval ArithQuery.honest == #v[9] && t.cost ArithQuery.honest (ArithQuery.weight 0 1) == 1

#guard
  let t := bandGaxpy 1 0 #v[#v[2, 3]] #v[4] #v[1, 2, 3] 1 le_rfl
  t.eval ArithQuery.honest == #v[9, 14, 3] && t.cost ArithQuery.honest (ArithQuery.weight 1 0) == 2

#guard (bandGaxpy 0 0 #v[#v[99]] #v[2] #v[] 1 le_rfl).cost
  ArithQuery.honest (ArithQuery.weight 0 1) == 0

#guard
  let u : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => if i = 0 then 2 + (j.val : ℚ) else 0
  let p := upperKernelCandidate u
  match p.eval FlopQuery.honest with
  | some s => s 0 == 3/2 && s 1 == -1 && p.cost FlopQuery.honest (FlopQuery.weight 0 0 1) == 1
  | none => false

#guard
  let p := upperKernelCandidate (0 : Matrix (Fin 1) (Fin 1) ℚ)
  match p.eval FlopQuery.honest with
  | some s => s 0 == -1 && p.cost FlopQuery.honest (FlopQuery.weight 0 0 1) == 0
  | none => false

#guard ((upperKernelCandidate (0 : Matrix (Fin 2) (Fin 2) ℚ)).eval FlopQuery.honest).isNone

#guard
  let l : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2,0,0], ![1,5,0], ![7,9,8]]
  let p := forwardSubstituteColumns l ![6,2,5] 1 (by decide)
  match p.eval FlopQuery.honest with
  | some s => s 0 == 3 && s 1 == -1 && s 2 == -16 &&
    p.cost FlopQuery.honest (FlopQuery.weight 1 0 0) == 2 &&
    p.cost FlopQuery.honest (FlopQuery.weight 0 1 0) == 2 &&
    p.cost FlopQuery.honest (FlopQuery.weight 0 0 1) == 1
  | none => false

#guard
  let u : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2,3], ![0,4]]
  let p := backSubstituteColumns u ![8,8]
  match p.eval FlopQuery.honest with
  | some s => s 0 == 1 && s 1 == 2 && p.cost FlopQuery.honest (FlopQuery.weight 1 1 1) == 4
  | none => false

#guard ((forwardSubstituteColumns (0 : Matrix (Fin 1) (Fin 1) ℚ) 0 1 le_rfl).eval
  FlopQuery.honest).isNone
#guard ((backSubstituteColumns (0 : Matrix (Fin 0) (Fin 0) ℚ) 0).eval FlopQuery.honest).isSome

#guard match solveTwoSided !![(1 : ℚ), 0; 2, 1] !![2, 0; 3, 1] !![8, 2; 34, 8] with
  | none => false
  | some X => X 0 0 == 1 && X 0 1 == 2 && X 1 0 == 3 && X 1 1 == 4

#guard (solveTwoSided (0 : Matrix (Fin 0) (Fin 0) ℚ) 0 0).isSome
#guard (solveTwoSided !![(0 : ℚ)] !![1] !![1]).isNone

-- The second solve rejects a consistent equation with multiple solutions.
example :
    let I : Matrix (Fin 1) (Fin 1) ℚ := 1
    solveTwoSided I 0 0 = none ∧ I * I * 0 = 0 ∧ I * 0 * 0 = 0 ∧ I ≠ 0 := by
  dsimp only
  rw [solveTwoSided_eq_none_iff _ _ _ Matrix.blockTriangular_one Matrix.BlockTriangular.zero]
  simp

#guard
  let p := solveShiftedPair 1 !![(2 : ℚ), 3; 0, 4] !![1, 2; 0, 1] ![15, 6]
  match p.eval FlopQuery.honest with
  | some s => s.solution 0 == 1 && s.solution 1 == 2 &&
    s.image 0 == 5 && p.cost FlopQuery.honest (FlopQuery.weight 1 1 1) == 20
  | none => false

#guard ((solveShiftedPair 2 !![(1 : ℚ)] !![2] ![1]).eval FlopQuery.honest).isNone
#guard ((solveShiftedPair 1 !![(0 : ℚ)] !![0] ![1]).eval FlopQuery.honest).isSome
#guard ((solveShiftedPair 0 (0 : Matrix (Fin 0) (Fin 0) ℚ) 0 0).eval FlopQuery.honest).isSome

#guard
  let a := !![(2 : ℚ), 3; 0, 4]
  let b := !![(1 : ℚ), 2; 0, 1]
  let c := !![(2 : ℚ), 0; 0, 1]
  let p := solveShiftedChain 1 [a, b, c] ![17, 6]
  match p.eval FlopQuery.honest with
  | some s => s 0 == 1 && s 1 == 2 && p.cost FlopQuery.honest (FlopQuery.weight 1 1 1) == 42
  | none => false

#guard ((solveShiftedChain (1 : ℚ) [] ![3]).eval FlopQuery.honest).isNone
#guard ((solveShiftedChain (1 : ℚ) [!![0], !![0]] ![2]).eval FlopQuery.honest).isSome
#guard ((solveShiftedChain 1 [0] (0 : Fin 0 → ℚ)).eval FlopQuery.honest).isSome

#guard
  let a := !![(2 : ℚ), 0, 0; 1, 1, 0; 2, 3, 1]
  match blockForward [2, 0, 1] a !![2, 4; 4, 6; 16, 22] with
  | some x =>
    let x : Matrix (Fin 3) (Fin 2) ℚ := x; x 0 0 == 1 && x 1 1 == 4 && x 2 0 == 5 && x 2 1 == 6
  | none => false

#guard (blockForward [1, 1] (0 : Matrix (Fin 2) (Fin 2) ℚ) (0 : Matrix (Fin 2) (Fin 1) ℚ)).isNone
#guard (blockForward [1] !![(0 : ℚ)] (0 : Matrix (Fin 1) (Fin 0) ℚ)).isSome

#guard match solveTallUpper !![(2 : ℚ), 1; 0, 3] ![7, 9] ![0] with
  | some x => x 0 == 2 && x 1 == 3
  | none => false

#guard (solveTallUpper !![(2 : ℚ)] ![6] ![1]).isNone
#guard (solveTallUpper (0 : Matrix (Fin 0) (Fin 0) ℚ) 0 ![0]).isSome
#guard (solveTallUpper !![(1 : ℚ)] ![3] (0 : Fin 0 → ℚ)).isSome

#guard match solveWideUpper !![(2 : ℚ)] ![13] !![3] ![3] with
  | some x => x (.inl 0) == 2 && x (.inr 0) == 3
  | none => false

#guard match solveWideUpper (0 : Matrix (Fin 0) (Fin 0) ℚ) 0 0 ![7] with
  | some x => x (.inr 0) == 7
  | none => false

#guard
  match solveVectorized !![(0 : ℚ), 2] !![3; 0] !![12] with
  | some x => x 1 0 == 2
  | none => false

#guard (solveVectorized !![(0 : ℚ)] !![0] !![0]).isSome
#guard (solveVectorized !![(0 : ℚ)] !![0] !![1]).isNone
#guard (solveVectorized (0 : Matrix (Fin 0) (Fin 0) ℚ) !![1] 0).isSome

#guard
  let a := !![(1 : ℕ), 2, 3; 2, 4, 5; 3, 5, 6]
  let v := packLower a
  let t := columnGaxpy (symmetricView (n := 3) v) ![1, 2, 3] #v[1, 1, 1] 3 le_rfl
  v == #v[1, 2, 3, 4, 5, 6] && t.eval FlopQuery.honest == #v[15, 26, 32] &&
    t.cost FlopQuery.honest (FlopQuery.weight 1 1 0) == 18

#guard (packLower (0 : Matrix (Fin 0) (Fin 0) ℕ)).size == 0

open Cslib.Query in
#guard
  let t := hermitianAction !![(2 : ℤ), 3; 4, 5] ![1, 2] ![2, 1]
  let y := t.eval ArithQuery.honest
  y 0 == (7, 14) && y 1 == (20, 10) && t.cost ArithQuery.honest (ArithQuery.weight 1 1) == 29

open Cslib.Query in
#guard (hermitianAction !![(3 : ℤ)] ![2] ![4]).eval ArithQuery.honest 0 == (6, 12)

open Cslib.Query in
#guard
  let t := hermitianAction (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0
  t.cost ArithQuery.honest (ArithQuery.weight 1 1) == 0

#guard
  let t := packedCongruence #v[2, 3, 5] !![(1 : ℕ), 0, 1; 0, 1, 2]
  t.eval FlopQuery.honest == #v[2, 3, 8, 5, 13, 34] &&
    t.cost FlopQuery.honest (FlopQuery.weight 0 1 0) == 24 &&
    t.cost FlopQuery.honest (FlopQuery.weight 1 0 0) == 24 &&
    t.cost FlopQuery.honest (FlopQuery.weight 0 0 1) == 0

#guard
  let t := packedCongruence #v[] (0 : Matrix (Fin 0) (Fin 2) ℕ)
  t.eval FlopQuery.honest == #v[0, 0, 0] && t.cost FlopQuery.honest (FlopQuery.weight 1 1 0) == 0

#guard
  let t := packedCongruence #v[2, 3, 5] (0 : Matrix (Fin 2) (Fin 0) ℕ)
  (t.eval FlopQuery.honest).size == 0 && t.cost FlopQuery.honest (FlopQuery.weight 1 1 0) == 0

-- In one-based notation the first column in P1.2.8 reads a(2), a(3), a(1).
#guard
  let a := #v[(2 : ℕ), 5, 7]
  let A := (Matrix.circulant a.get).submatrix id Fin.revPerm
  let t := columnGaxpy A ![1, 0, 0] #v[0, 0, 0] 3 le_rfl
  t.eval FlopQuery.honest == #v[5, 7, 2] &&
    t.cost FlopQuery.honest (FlopQuery.weight 0 1 0) == 9 &&
    t.cost FlopQuery.honest (FlopQuery.weight 1 0 0) == 9

#guard
  let t := columnGaxpy (symmetricToeplitz #v[(2 : ℕ), 5, 7]) ![1, 2, 3] #v[1, 2, 3] 3 le_rfl
  t.eval FlopQuery.honest == #v[34, 26, 26] &&
    t.cost FlopQuery.honest (FlopQuery.weight 0 1 0) == 9 &&
    t.cost FlopQuery.honest (FlopQuery.weight 1 0 0) == 9

#guard
  let a : Vector ℕ 0 := #v[]
  let A := (Matrix.circulant a.get).submatrix id Fin.revPerm
  (columnGaxpy A 0 a 0 le_rfl).cost FlopQuery.honest (FlopQuery.weight 0 1 0) == 0 &&
    (columnGaxpy (symmetricToeplitz a) 0 a 0 le_rfl).eval FlopQuery.honest == a

open Cslib.Query in
#guard
  let p := powerUpdate !![(1 : ℤ), 2; 3, 4] ![1, 0] ![0, 1] 2
  let (X, Y) := p.eval ArithQuery.honest
  X 0 0 == 1 && X 1 1 == 3 && Y 0 0 == 3 && Y 1 0 == 4 && Y 1 1 == 1 &&
    p.cost ArithQuery.honest (ArithQuery.weight 1 1) == 19

open Cslib.Query in
#guard
  let p := powerUpdate !![(1 : ℤ)] ![1] ![1] 0
  p.cost ArithQuery.honest (ArithQuery.weight 1 1) == 0

#guard
  let A := !![(1 : ℕ), 2, 0; 2, 3, 4; 0, 4, 5]
  let v := packSymmetricBand 1 A
  let t := symmetricBandGaxpy 1 v #v[1, 2, 3] #v[1, 1, 1]
  v == #v[#v[1, 2], #v[3, 4], #v[5, 0]] && t.eval ArithQuery.honest == #v[6, 21, 24] &&
    t.cost ArithQuery.honest (ArithQuery.weight 0 1) == 7 &&
    t.cost ArithQuery.honest (ArithQuery.weight 1 0) == 7

#guard
  let t := symmetricBandGaxpy 2 #v[#v[(3 : ℕ), 99, 99]] #v[2] #v[1]
  t.eval ArithQuery.honest == #v[7] && t.cost ArithQuery.honest (ArithQuery.weight 0 1) == 1 &&
    t.cost ArithQuery.honest (ArithQuery.weight 1 0) == 1

#guard
  let t := symmetricBandGaxpy 1 #v[] (#v[] : Vector ℕ 0) #v[]
  (t.eval ArithQuery.honest).size == 0 && t.cost ArithQuery.honest (ArithQuery.weight 1 1) == 0

open Cslib.Query in
#guard
  let p := packedRowSums !![(2 : ℤ), 3; 4, 5]
  let y := p.eval ArithQuery.honest
  y 0 == 5 && y 1 == 25 && p.cost ArithQuery.honest (ArithQuery.weight 1 1) == 3

open Cslib.Query in
#guard
  let p := packedRowSums (0 : Matrix (Fin 0) (Fin 0) ℤ)
  p.cost ArithQuery.honest (ArithQuery.weight 1 1) == 0

-- The second pivot swaps the two stored multipliers in the first column.
#guard
  let t := partialPivotLU !![(4 : ℚ), 0, 0; 1, 1, 0; 2, 3, 1]
  let P := t.eval FlopQuery.honest
  P.rows 0 == 0 && P.rows 1 == 2 && P.rows 2 == 1 &&
    P.packed 1 0 == 1 / 2 && P.packed 2 0 == 1 / 4 && P.packed 2 2 == -1 / 3 &&
    P.comparisons == 3 && t.cost FlopQuery.honest (FlopQuery.weight 0 1 0) == 5 &&
    t.cost FlopQuery.honest (FlopQuery.weight 1 0 0) == 5 &&
    t.cost FlopQuery.honest (FlopQuery.weight 0 0 1) == 3

#guard
  let t := partialPivotLU !![(0 : ℚ), 3; 0, 4]
  (t.eval FlopQuery.honest).rows 0 == 0 && (t.eval FlopQuery.honest).packed 1 1 == 4 &&
    (t.eval FlopQuery.honest).comparisons == 1 &&
    t.cost FlopQuery.honest (FlopQuery.weight 0 1 0) == 0 &&
    t.cost FlopQuery.honest (FlopQuery.weight 1 0 0) == 0 &&
    t.cost FlopQuery.honest (FlopQuery.weight 0 0 1) == 0

#guard
  let t := partialPivotLU (0 : Matrix (Fin 0) (Fin 0) ℚ)
  (t.eval FlopQuery.honest).comparisons == 0 &&
    t.cost FlopQuery.honest (FlopQuery.weight 0 0 1) == 0

-- Printed p. 129 with a right-hand side chosen for the solution (1, 2, 3).
#guard
  let A := !![(3 : ℚ), 17, 10; 2, 4, -2; 6, 18, -12]
  let P := (partialPivotLU A).eval FlopQuery.honest
  pivotVector P.rows == #v[2, 2] && P.packed 2 2 == 6 &&
    match solvePartialPivot A ![67, 4, 6] with
    | some x => x 0 == 1 && x 1 == 2 && x 2 == 3
    | none => false

#guard
  match solveCholesky !![(2 : ℚ), 0; 1, 3] ![8, 22] with
  | some x => x 0 == 1 && x 1 == 2
  | none => false

#guard (solveCholesky !![(2 : ℚ), 0; 1, 0] ![8, 4]).isNone
#guard (solveCholesky (0 : Matrix (Fin 0) (Fin 0) ℚ) 0).isSome
