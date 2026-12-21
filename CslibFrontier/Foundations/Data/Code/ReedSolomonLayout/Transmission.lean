/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedSolomonLayout.Concatenated
public import CslibFrontier.Foundations.Data.Code.SystematicReedSolomon

/-!
# Shortened Reed–Solomon transmission in descending order

The full word has a known zero prefix and a parity suffix. A layout drops the zeros
and possibly some trailing parity. Solving the consecutive power checks for the missing
parity has the same effect as running the systematic polynomial register.

The mathematical concatenated decoder uses the register for its membership test and
erasure-initialized Berlekamp–Massey for the outer step. Its executable counterpart
uses vectors. These original corollaries show agreement on every input by characterizing
acceptance in terms of distance from the same transmitted word.
-/

public section

namespace Cslib.Code.ReedSolomonLayout

open BerlekampMasseyBCHForney SystematicReedSolomon

variable {N k n : ℕ} (p : ReedSolomonLayout N k n) {F : Type*} [Field F] {α : F}

private theorem locators (hn : N ≤ orderOf α) :
    Function.Injective (fun i : Fin N => α ^ i.rev.val) ∧
      ∀ i : Fin N, α ^ i.rev.val ≠ 0 := by
  constructor
  · intro i j h
    exact Fin.rev_injective (Fin.ext (pow_injOn_Iio_orderOf (i.rev.isLt.trans_le hn)
      (j.rev.isLt.trans_le hn) h))
  · intro i
    apply pow_ne_zero
    rintro rfl
    rw [orderOf_zero] at hn
    exact (Nat.not_lt_zero _ (i.isLt.trans_le hn))

/-- Solving for parity at the descending powers gives the transmitted part of the
systematic register word, even when the locator period exceeds the full length. -/
theorem encodeVectorAt_eq_project_encode (hn : N ≤ orderOf α) (m : Fin k → F) :
    (p.encodeVectorAt (fun i : Fin N => α ^ i.rev.val) m).get =
      p.project (encode N α p.parity m) := by
  obtain ⟨hi, hne⟩ := locators hn
  exact p.encodeVectorAt_eq_of_syndromes hi hne m (syndromes_encode α m p.fits)
    (SystematicCyclic.encodeTransmission_zero _ m)
    (funext fun i => SystematicCyclic.encodeTransmission_systematic _ m p.fits i)

variable {B κ : Type*} [DecidableEq F] [Fintype κ] [DecidableEq B]

/-- Run the GMD threshold search and return just the systematic message. -/
noncomputable def decodeConcat (α : F) (inner : F → κ → B)
    (dec : (κ → B) → F) (d : ℕ) (y : Fin n × κ → B) : Option (Fin k → F) :=
  let data := fun x : Fin n → F => x ∘ Fin.castLE p.data_le
  let C := {x | p.project (encode N α p.parity (data x)) = x}
  let outer := fun E w => p.project (erasureBMDecode (fun i : Fin N => α ^ i.rev.val)
    1 p.parity (p.erasures E) (p.pad w))
  (gmdDecode inner dec C outer d (n - k + 1) y).map data

/-- The threshold decoder accepts exactly within the strict product bound.
Only the `n - k` retained checks contribute to the radius. -/
theorem decodeConcat_eq_some_iff (hn : N ≤ orderOf α)
    {inner : F → κ → B} {dec : (κ → B) → F} {d : ℕ}
    (hinner : ∀ a b, a ≠ b → d ≤ hammingDist (inner a) (inner b))
    (hd : BitString.IsNearestDecoder inner dec) (m : Fin k → F) (y : Fin n × κ → B) :
    p.decodeConcat α inner dec d y = some m ↔
      2 * hammingDist (concat inner (p.project (encode N α p.parity m))) y <
      d * (n - k + 1) := by
  let tx := fun a : Fin k → F => p.project (encode N α p.parity a)
  let data := fun x : Fin n → F => x ∘ Fin.castLE p.data_le
  let outer := fun E w => p.project (erasureBMDecode (fun i : Fin N => α ^ i.rev.val)
    1 p.parity (p.erasures E) (p.pad w))
  have hs : Function.LeftInverse data tx :=
    fun a => funext fun i => SystematicCyclic.encodeTransmission_systematic _ a p.fits i
  apply gmdDecode_map_eq_some_iff (outer := outer) hs hinner hd
  intro E w a hb
  obtain ⟨hi, hne⟩ := locators hn
  exact congrArg p.project (p.erasureBMDecode_project hne hi
    (syndromes_encode α a p.fits) (SystematicCyclic.encodeTransmission_zero _ a)
    (Nat.le_of_lt_succ hb))

/-- The vector implementation agrees with the mathematical decoder on every input,
including when both reject. -/
theorem decodeConcatVectorAt_eq_decodeConcat (hn : N ≤ orderOf α)
    {inner : F → κ → B} {dec : (κ → B) → F} {d : ℕ}
    (hinner : ∀ a b, a ≠ b → d ≤ hammingDist (inner a) (inner b))
    (hd : BitString.IsNearestDecoder inner dec) (y : Fin n × κ → B) :
    p.decodeConcatVectorAt (fun i : Fin N => α ^ i.rev.val) inner dec d y =
      p.decodeConcat α inner dec d y := by
  obtain ⟨hi, hne⟩ := locators hn
  apply Option.ext
  intro m
  rw [p.decodeConcatVectorAt_eq_some_iff hi hne hinner hd,
    p.decodeConcat_eq_some_iff hn hinner hd, p.encodeVectorAt_eq_project_encode hn]

end Cslib.Code.ReedSolomonLayout
